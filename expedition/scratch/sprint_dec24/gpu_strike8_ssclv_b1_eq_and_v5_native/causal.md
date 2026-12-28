## Four-bit quality

**Dense causal comparison PASS for KL and Top-1.** On 2,048 held-out targets v5 matched 1,804 first choices against 1,803 for v3 and 1,781 for NF4. It reduced KL in every window against both. One additional first choice over v3 gives weak evidence of an advantage on that measure.

The dense v5 run reached 22.023 tok/s and 0.30758 tok/J. NF4 reached 31.716 tok/s and 0.49101 tok/J. The higher teacher agreement came at a cost in throughput and energy efficiency relative to NF4.

**Hybrid matched-kernel comparison PASS.** At offset 98,304 v5 beat both baselines in KL and Top-1 in all eight windows. Its KL was 0.029401 and it matched 1,854 of 2,048 teacher choices. V4 matched 1,810 and NF4 matched 1,786.

The hybrid v5 run retained 99.666% of v4 speed and 99.528% of v4 efficiency. The efficiency result is only 0.028 percentage points above the floor. The fit adds no multiplication to the projection kernel. The measurement cannot resolve a small performance difference reliably.

Closer agreement with the teacher did not improve prediction of the actual words against v4. Raw PPL rose from 28.4251 to 28.8245. Fitted PPL rose from 27.4504 to 27.5743. The teacher's raw and fitted PPL on both backbones agreed with an independent double-precision check within 0.000011.
