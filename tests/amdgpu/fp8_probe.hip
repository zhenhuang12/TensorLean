// Runs the FP8/BF8 conversion instructions of the current GPU on inputs from stdin.
// Independent hardware check of the number formats. Not a library kernel.
#include <hip/hip_runtime.h>

#include <cstdint>
#include <cstdio>
#include <vector>

__global__ void convert(const uint32_t* input, uint32_t* output, uint32_t count) {
  uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= count) return;
  uint32_t value = input[i];
  uint32_t fp8, bf8, to_fp8, to_bf8;
  asm volatile("v_cvt_f32_fp8 %0, %1" : "=v"(fp8) : "v"(value));
  asm volatile("v_cvt_f32_bf8 %0, %1" : "=v"(bf8) : "v"(value));
  asm volatile("v_cvt_pk_fp8_f32 %0, %1, %1" : "=v"(to_fp8) : "v"(value));
  asm volatile("v_cvt_pk_bf8_f32 %0, %1, %1" : "=v"(to_bf8) : "v"(value));
  output[4 * i] = fp8;
  output[4 * i + 1] = bf8;
  output[4 * i + 2] = to_fp8 & 0xff;
  output[4 * i + 3] = to_bf8 & 0xff;
}

int main() {
  std::vector<uint32_t> input;
  for (uint32_t bits; std::scanf("%x", &bits) == 1;) input.push_back(bits);
  uint32_t count = input.size();
  size_t bytes = count * sizeof(uint32_t);
  std::vector<uint32_t> output(4 * count);
  uint32_t *source, *result;
  if (hipMalloc(&source, bytes) || hipMalloc(&result, 4 * bytes) ||
      hipMemcpy(source, input.data(), bytes, hipMemcpyHostToDevice))
    return 1;
  convert<<<(count + 63) / 64, 64>>>(source, result, count);
  if (hipMemcpy(output.data(), result, 4 * bytes, hipMemcpyDeviceToHost)) return 1;
  hipDeviceProp_t device;
  if (hipGetDeviceProperties(&device, 0)) return 1;
  std::printf("%s\n", device.gcnArchName);
  for (uint32_t i = 0; i < count; ++i)
    std::printf("%08x %08x %08x %02x %02x\n", input[i], output[4 * i], output[4 * i + 1],
                output[4 * i + 2], output[4 * i + 3]);
}
