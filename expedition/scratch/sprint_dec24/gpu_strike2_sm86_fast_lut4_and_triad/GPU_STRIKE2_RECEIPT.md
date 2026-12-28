# RTX 3080 Laptop GPU strike 2
SM 86, PyTorch 2.15.0 cu132, nvcc 13.4. All launches used the host guard. WEIGHTS=0.
NVML laptop GPU board power excludes CPU and RAM. Stage energy includes setup and training where applicable.
| Stage | s | W | Wh | Peak MiB | Torch exit bytes | Exit MiB |
|---|---:|---:|---:|---:|---:|---:|
| initial/original | 23.395 | 41.196 | 0.267714 | 171 | 0 | 2 |
| original | 23.257 | 42.109 | 0.272038 | 171 | 0 | 2 |
| fast | 573.662 | 79.660 | 12.693786 | 659 | 0 | 2 |
| fidelity | 23.685 | 28.679 | 0.188682 | 2217 | 0 | 2 |
| triad | 24.381 | 28.530 | 0.193217 | 637 | 0 | 2 |
| parity | 0.788 | 13.861 | 0.003035 | 279 | 0 | 2 |
| boundary | 40.603 | 77.353 | 0.872435 | 655 | 0 | 2 |
## Original SM 86 kernels
16 projections matched CPU FP32 bitwise. Max absolute error versus FP64 accumulation was 9.29375771e-06.
* LUT-3 22.72 to 23.152 µs, 3.352 to 29.505 GB/s, 18.221 to 50.905 W, 0.12118 to 1.176 mJ/vector
* LUT-4 28.523 to 32.876 µs, 3.0722 to 29.862 GB/s, 42.636 to 52.63 W, 0.15513 to 1.5541 mJ/vector
* W80-3 88.592 to 109.56 µs, 0.6386 to 5.7855 GB/s, 38.581 to 47.569 W, 0.4311 to 5.1887 mJ/vector
* W80-4 116.45 to 117.17 µs, 0.66424 to 5.7334 GB/s, 38.316 to 41.667 W, 0.55985 to 4.8748 mJ/vector
* Attention 21.147 to 42.58 µs, 2.3237 to 4.933 GB/s, 45.476 to 49.054 W, 0.010028 to 0.021769 mJ/vector
Attention maxima were 1.1920929e-07 against rounded FP32 and 1.1725805e-07 against FP64.
## Packed versus both FP16 APIs. Universal 1.8× B1 and 1× B4 targets fail for full LUT-4 and W80.
Each line gives joint speed and energy wins out of 25, B1 and B4 speed ranges, then B* for 4096×4096, 4096×11008, 11008×4096, 4096×14336, 14336×4096.
* Scalar-4 hot 15/25, 2.722 to 3.574×, 1.395 to 1.729×, 7/6/7/6/7
  B1 ranges include 36.864 to 117.760 µs, 242.444 to 324.766 GB/s, 79.766 to 79.983 W, 2.944 to 9.968 mJ/vector.
* Scalar-4 flush 15/25, 2.550 to 3.316×, 1.437 to 1.964×, 8/6/8/6/8
* W80 hot 14/25, 1.585 to 2.250×, 0.997 to 1.427×, 6/5/5/4/5
  B1 ranges include 53.248 to 204.800 µs, 152.540 to 195.358 GB/s, 79.807 to 79.998 W, 4.627 to 15.488 mJ/vector.
* W80 flush 15/25, 1.824 to 2.258×, 1.036 to 1.415×, 6/6/6/5/6
* LUT-4 hot 11/25, 1.561 to 2.179×, 0.826 to 1.189×, 5/4/4/4/4
  B1 ranges include 59.392 to 207.888 µs, 150.274 to 190.593 GB/s, 79.764 to 80.024 W, 4.583 to 15.987 mJ/vector.
* LUT-4 flush 13/25, 1.780 to 2.336×, 0.853 to 1.198×, 6/4/5/4/5
Dense FP32 pointwise gate FALSIFIED, 70/150 passed. Worst pointwise 0.00308241, relative infinity 1.20934e-06, per-vector L2 1.04227e-06.
Ordered FP32 reference had 0 bit differences in 75 cases. Flush energy includes eviction. See BENCHMARK.md and results/fast.csv for every API and cell.
## Twelve full Qwen attention matrices, mean weight error / output error / cosine / vocabulary top-1
* Mixed-4 0.079077 / 0.060714 / 0.997754 / 1514/1536
* W80 0.119825 / 0.095013 / 0.994729 / 1506/1536
* LUT-4 0.079489 / 0.061075 / 0.997746 / 1516/1536
* v3 0.090408 / 0.070623 / 0.996988 / 1517/1536
* NF4 0.094897 / 0.071524 / 0.996978 / 1515/1536
* RTN-INT4 0.117902 / 0.090745 / 0.994995 / 1510/1536
## TRIAD-GAUGE on five seeds, K 32/64, depth 4/8
Structured tables use 16/32 write probes total. Each fit adds N pairs, 2N encoder calls and one FP64 SVD. Fit32 exceeds 32 combined probes.
* self answers 100.000%, joint 100.000%, cross joint 100.000%
* raw answers 1.875%, joint 0.000%, cross joint 0.000% PASS
* fit8 answers 3.027%, joint 0.000%, cross joint 0.000% FALSIFIED
* fit16 answers 4.189%, joint 0.449%, cross joint 0.430% FALSIFIED
* fit32 answers 100.000%, joint 100.000%, cross joint 100.000% PASS on accuracy, FALSIFIED at 32 combined probes
* shared answers 100.000%, joint 100.000%, cross joint 100.000% PASS
* shuffle answers 2.451%, joint 0.000%, cross joint 0.000%
* clock 0/71680 flips, 60.496% active steps saved PASS
* l2 0/71680 flips, 20.939% active steps saved
* halt 11472/71680 flips, 50.121% active steps saved
* residual 65992/71680 flips, 77.577% active steps saved
Masked steps are logical savings. No wall time gain inferred. Strict prose 0/0, isolated checks in three modes, all hashes verified.
Manifest SHA-256 `1b0b84dd3d0972734db91c5c674b3a0edbc71dec554e8ea56a6c2c6a5c4d76ae`
