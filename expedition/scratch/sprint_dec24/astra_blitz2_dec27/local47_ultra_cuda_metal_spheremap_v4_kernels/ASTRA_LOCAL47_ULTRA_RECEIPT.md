# Kernel verification receipt

The full reproduce.sh run exited 0 with device visibility empty. No GPU code ran, no tensor runtime loaded and no weights were downloaded.

- GCC 16.2.1 compiled C++17. Both the strict optimized build and the combined ASan/UBSan build passed the same six test programs.

- Each run passed 1,028 projection cases (260 GEMV, 768 GEMM). Of these, 240 had measured kurtosis above 50.

- Each run compared 110,593 FP32 outputs with zero bit mismatches. Maximum per-case relative L2 error against FP64 was 6.50966215337e-7.

- Signed attention passed 300 cases and 211,878 outputs. Maximum absolute error was 2.97884e-8. All 3,038 early decisions matched full depth.

- Per build, 6,368 bit flips, 47 malformed packets, 15 invalid projection inputs and 9 invalid attention inputs were rejected.

- CPU replay matched 6,936 row kernel outputs and 8,240 ordered shader outputs bitwise. All 96 shader clock labels matched. Maximum attention error was 7.45058e-8.

- Read-only comparisons covered 32 original packets, 294,912 weights and 8,192 clock decisions. Maximum decoded FP64 difference was 1.98952e-13. Every label and step count matched.

- The 32-bank simulation counted zero conflicts in 11,136 XOR waves at strides 32 and 64 and 38,512 coprime waves at 24, 48, 96 and 144. The linear control cost 522,000 extra cycles.

- Lean 4.37.1, Init only. All 43 theorems reported zero axiom dependencies. Both `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Certified` exited 0. Four proof mutations failed as expected.

- CUDA compile-only checks passed with nvcc 13.4.92. Both SM 86 and SM 90 returned exit 0 for kernel cubins and benchmark objects. The host lacked clang++, Swift and Metal compilers.

- Seven malformed peer fixtures were rejected. Hardware parity and timing remain pending. Peer launchers require opt-in. Eight tests passed for 36 rational throughput estimates.

- All three public Markdown files passed the apros gate with duplicate checking and strict mode. Zero failures, zero warnings, zero matches in the separate case-insensitive leak scan.

- All 44 SHA256SUMS entries verified in the source tree and extracted archive. Modified content and an unlisted file were both rejected.

- Manifest SHA256 `cd31e3c05e917a5892dc7e079201798fe866abf79fea05be234d41dafb937cde`

- Archive SHA256 `e48816574368e07e29f6f37a10d7cc304e3e75d604003b5b52c7c16ec9cf6407`
