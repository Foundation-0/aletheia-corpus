# Measured results on an RTX 3080 Laptop GPU

With repeated inputs at batch one, full LUT-4 ran 1.56 to 2.18 times as fast as the faster FP16 call. W80 reached 1.59 to 2.25 times. The scalar subset reached 2.72 to 3.57 times. Each format used less board energy than either FP16 call on all five shapes at batch one.

The 1.8 times target failed on some full LUT-4 and W80 shapes. At batch four, full LUT-4 won on time and energy on one hot shape, W80 on four and the scalar subset on five. Neither format with a signed transform sustained a speed lead at batch eight.

The pointwise error gate failed on 80 of 150 main comparisons, including both cache modes. All passed the relative infinity and per vector L2 checks. Repeating a real tile tests the kernel at full dimensions. It limits the variety of distinct dot products.

The 39 standard tiles reproduced 0.090441 for v3, 0.079396 for LUT-4 and 0.079198 for Mixed-4. With the high kurtosis tile included, the averages change slightly. On full projections Mixed-4 gave the lowest mean output error. Its vocabulary agreement was three decisions below v3 on one 128 token passage.

Raw transfer passed the obstruction test. At K of 32 and 64 the final answer rates were 2.23% and 1.52%, within five percentage points of uniform chance. Both the 32 anchor fit and the fixed frame passed the 95% joint and 90% cross composition gates. Eight and sixteen anchors failed both gates.

At K of 64 the full fit requires 32 informative table probes plus 32 paired calibration probes. It exceeds a combined budget of 32. Only the shared frame achieved perfect transfer within that combined budget. The experiment imposes an orthogonal interface in 32 dimensions and a structured table family.

ClockGate passed the pooled stop test with zero flips and 60.50% fewer active updates. The norm bound preserved all answers but fell short of half the updates saved. Learned HALT also preserved all answers in the full rank and canonical arms. It changed answers on misaligned transfers.

The GPU runtime was PyTorch 2.15.0 with CUDA 13.2. The compiler was nvcc 13.4. Each row in `results/fast.csv` gives the median and percentile event times, energy interval, errors and both API ratios. The first baseline window averaged only 35.06 W during power ramp. Small energy differences warrant a repeat.

The initial measurements of the original kernels are archived under `results/initial`. The fixture table uses a second run after widening index arithmetic in the copied headers. The board table includes both runs. A fresh reproduction runs the widened version once.

