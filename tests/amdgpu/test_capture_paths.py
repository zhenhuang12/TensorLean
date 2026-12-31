"""Offline tests of the reference mathematics and the stored-capture checks."""

import json
import sys
import tempfile
import unittest
from importlib.util import find_spec
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))
import capture_paths

HAS_TORCH = find_spec("torch") is not None


@unittest.skipUnless(HAS_TORCH, "PyTorch is not installed")
class ReferenceTests(unittest.TestCase):
    def setUp(self):
        import torch

        self.torch = torch
        torch.manual_seed(1)
        self.q = torch.randn(5, 2, 8, dtype=torch.float64)
        self.k, self.v = torch.randn(2, 7, 2, 8, dtype=torch.float64)
        self.dout = torch.randn(5, 2, 8, dtype=torch.float64)

    def test_gradients_match_autograd_of_the_library_attention(self):
        torch = self.torch
        mask = capture_paths.attention_mask(5, 7, causal=True, window=(3, -1))
        inputs = [x.clone().requires_grad_() for x in (self.q, self.k, self.v)]
        heads_first = [x.transpose(0, 1) for x in inputs]
        library = torch.nn.functional.scaled_dot_product_attention(
            *heads_first, attn_mask=mask
        ).transpose(0, 1)
        library.backward(self.dout)
        out, _, *grads = capture_paths.attention_reference(
            self.q, self.k, self.v, mask, 8**-0.5, self.dout
        )
        torch.testing.assert_close(out, library.detach())
        for grad, x in zip(grads, inputs, strict=True):
            torch.testing.assert_close(grad, x.grad)

    def test_fully_masked_row(self):
        mask = capture_paths.attention_mask(5, 7)
        mask[2] = False
        out, lse = capture_paths.attention_reference(self.q, self.k, self.v, mask, 1.0)
        self.assertEqual(out[2].abs().max(), 0)
        self.assertTrue((lse[:, 2] == -self.torch.inf).all())

    def test_rows_without_a_visible_key_are_reported_apart(self):
        torch = self.torch
        lse = torch.tensor([[1.0, 0.0]])
        expected = [torch.ones(2, 1, 1), torch.tensor([[1.0, -torch.inf]])]
        results = capture_paths.forward_results(expected[0], lse, expected)
        self.assertEqual(results["LSE"][0].tolist(), [1.0])
        apart = results["LSE without a visible key"]
        self.assertEqual((apart[0].tolist(), apart[1]), ([0.0], None))

    def test_window_mask(self):
        mask = capture_paths.attention_mask(4, 6, window=(1, 0))
        rows = [[j for j in range(6) if mask[i, j]] for i in range(4)]
        self.assertEqual(rows, [[1, 2], [2, 3], [3, 4], [4, 5]])

    def test_comparison_rejects_wrong_results(self):
        torch = self.torch
        good = torch.tensor([1.0, 2.0, -torch.inf])
        self.assertEqual(capture_paths.compare(good, good, 0.0)["max_abs_error"], 0)
        for wrong in ([1.0, 2.1, -torch.inf], [1.0, 2.0, 0.0], [1.0, torch.nan, 0.0]):
            with self.assertRaises(ValueError):
                capture_paths.compare(torch.tensor(wrong), good, 1e-3)
        with self.assertRaises(ValueError):
            capture_paths.compare(good[:2], good, 1.0)


class StoredCaptureTests(unittest.TestCase):
    """Use the recorded gfx950 backward launch as a stored case."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="tensorlean-paths-", dir="/tmp")
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        archive = ROOT / "docs/amdgpu/evidence/fa2-delta-gfx950-git-head.zip"
        with ZipFile(archive) as source:
            source.extractall(self.directory)
        self.manifest = self.directory / "capture.json"
        self.data = json.loads(self.manifest.read_text())
        self.data.update(
            case="fa2-bwd",
            entry="interface_v2.bwd",
            status="passed",
            comparison={"dQ": {"relative_error": 0.001, "relative_bound": 0.02}},
        )

    def store(self):
        self.manifest.write_text(json.dumps(self.data))
        (self.directory / "SHA256SUMS").unlink(missing_ok=True)
        capture_paths.write_sums(self.directory)

    def check_fails(self, message):
        with self.assertRaisesRegex(ValueError, message):
            capture_paths.check_directory(self.directory)

    def test_stored_case(self):
        self.store()
        data = capture_paths.check_directory(self.directory)
        self.assertEqual(len(data["launches"]), 3)

    def test_changed_file(self):
        self.store()
        path = next(self.directory.rglob("kernel.ttir"))
        path.write_text(path.read_text() + "\n")
        self.check_fails("SHA256SUMS")

    def test_changed_code_with_new_sums(self):
        digest = self.data["launches"][0]["code_object_sha256"]
        path = self.directory / digest / "kernel.hsaco"
        path.write_bytes(path.read_bytes() + b"\0")
        self.store()
        self.check_fails("HSACO digest")

    def test_missing_launch(self):
        self.data["launches"].pop()
        self.store()
        self.check_fails("unexpected dispatch")

    def test_unverified_revision(self):
        self.data["revision_method"] = "source-match"
        self.store()
        self.check_fails("not verified")

    def test_failed_or_excessive_comparison(self):
        self.data["comparison"]["dQ"]["relative_error"] = 0.5
        self.store()
        self.check_fails("exceeds its bound")
        self.data["status"] = "failed"
        self.store()
        self.check_fails("comparison failed")

    def test_case_on_the_wrong_target(self):
        self.data.update(target="gfx942")
        self.store()
        self.check_fails("target mismatch")


if __name__ == "__main__":
    unittest.main()
