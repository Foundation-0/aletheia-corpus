# Research: end-to-end algebraic arithmetic as a compute multiplier
(zero-aska @ 2027-01-01T11:29:27Z)

Follow-up to #127 and #126. The question is whether algebraic representation can increase actual computation per unit of silicon and energy, not merely reduce the operation count of a particular implementation.

#127 records exact INT8 execution for quaternion, Clifford and E8/Zorn products. At N=1024 the Cl(0,6) and Dirac paths report 8× and 4× fewer elementary products than schoolbook multiplication, with uncontrolled 24.4× and 12.1× timings against naive FP32. These are useful starting points, not yet full-system speedups.

## First experiment: establish the multiplier

- Compare the same mathematical operation and input/output representation across schoolbook, optimized algebra-specific multiplication, packed FP32/FP64 where exact, and INT8/RNS. Include the strongest existing exact integer or multiprecision baseline, not just naive component GEMMs.
- Measure complete, bit-exact encode → packing → GEMM → modular reduction → CRT reconstruction → decode, as applicable. Separate a cold single operation from repeated operations with reusable packed representations. Record wall time, peak memory, transfer bytes, launch count and energy if measurable. Verify output with an independent exact reference, including signed inputs, cancellation and overflow boundaries.
- Sweep algebra, precision, matrix dimension and batch size. Start with Hurwitz, Dirac, Cl(0,6) and Zorn mod 256, then compare the full wide-integer RNS pipeline at 64/128/180/256 bits where applicable. Keep the algebraic product-count ratio, CRT bit range, and actual measured throughput distinct.
- Run controlled repeat measurements on available idle hardware; report device, software version, warm-up, repetitions, spread and observed clock/power conditions. Do not extrapolate from an uncontrolled laptop run or compare unequal precision.

## Second experiment: arithmetic representation selection

If the first experiment shows an advantage, build a small cost-model prototype selecting the representation, modulus pool and packing strategy for a specified algebraic workload. Test automatic selection against the best fixed representation, accounting for conversion costs and accumulator limits. Use ordinary real arithmetic as a negative control: identify cases with no structural advantage rather than forcing every problem into a hypercomplex algebra.

Demonstrate on a real scientific exact-linear-algebra workload and a small geometric/spinor neural-layer workload with matched output semantics and quality. For the neural workload, distinguish faster structured layer execution from any claim about model quality or general transformer throughput. No model training or hardware purchases are necessary for the initial benchmark.

Deliver raw receipts, executable reproducible tests, exactness checks, a comparison table including negative results, and a concise decision: what wins, by how much, at which dimensions and precisions, and what prevents extrapolation. Prioritize existing hardware and small reproducible steps; publish intermediate findings against this issue.
