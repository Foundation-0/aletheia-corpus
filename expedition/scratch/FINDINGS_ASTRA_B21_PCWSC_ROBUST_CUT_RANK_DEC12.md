[PR #12](https://github.com/Moissanite-Labs/pc-wsc/pull/12) · `23e1d4eb77da9c235f8287ed085f45dfaf28bcdf` · [CI PASS](https://github.com/Moissanite-Labs/pc-wsc/actions/runs/49022806230) · [report](https://github.com/Moissanite-Labs/pc-wsc/blob/23e1d4eb77da9c235f8287ed085f45dfaf28bcdf/studies/robust_cut_rank/REPORT.md)
OpenAI, Arithmetic tensor geometry (December 11, 2026), build/main.tex, Theorem 2.1 (`thm:robust-cut-rank`). For a product of shared indices $Y=Z+G+E$, $Z\in2^{-b}\mathbb Z$, $G\in2^q\mathbb Z$ entrywise, $\|E\|_F\le\epsilon\|Y\|_F$, $b\ge0,q\ge1$ integers, $0\le\epsilon<1$, cut ranks $r,R$ of $Y,Z$ satisfy
$$R\ \ge\ (1-\epsilon^2)r\,\frac{q-\log_2\bigl(1+\epsilon/\sqrt{1-\epsilon^2}\bigr)}{q+b}.$$
SmolLM2-135M, 2,048 shifted targets, FP32 PPL 16.485325. Cells give KL nats / PPL / mean rank gap. KV rates are sealed bpe, W rates are bpw for all 210 projections.

| Arm | 2.3671875 KV or 2.5 W | 3.3515625 KV or 3.5 W | 4.5 W |
|---|---:|---:|---:|
| KV RTN | 1.99874036 / 127.977336 / 8.43 | 0.06936523 / 18.020562 / 8.27 | — |
| KV KIVI | 0.15745229 / 19.541300 / 9.07 | 0.01178256 / 16.619662 / 6.40 | — |
| KV Centered KIVI | 0.12655942 / 19.132992 / 8.20 | 0.01082761 / 16.619345 / 6.20 | — |
| KV Hadamard | 0.59877517 / 31.179548 / 11.08 | 0.02914841 / 17.042452 / 7.27 | — |
| KV Centered Hadamard | 0.13107345 / 18.744123 / 8.47 | 0.01189492 / 16.720268 / 6.27 | — |
| KV Wrap | 0.46873477 / 26.089582 / 8.77 | 0.03395094 / 17.017966 / 6.20 | — |
| KV Centered Hadamard + wrap | 0.04581816 / 17.113950 / 6.20 | 0.00911932 / 16.646641 / 5.20 | — |
| W RTN | 11.68435515 / 2161513.931496 / 7.33 | 2.03881167 / 134.762433 / 6.48 | 0.31778286 / 23.097397 / 6.62 |
| W Hadamard | 9.02064088 / 143192.155224 / 9.14 | 1.68979273 / 93.468699 / 8.10 | 0.34755363 / 24.233554 / 8.00 |
| W Wrap | 11.21814720 / 1431115.342443 / 4.24 | 1.43985294 / 76.609602 / 4.00 | 0.23028520 / 21.010524 / 4.00 |
| W Activation-weighted wrap | 11.49560283 / 2124568.361441 / 4.29 | 1.22626390 / 62.332459 / 4.00 | 0.18940477 / 20.251902 / 4.00 |
| W Rank-two wrap | 11.55001598 / 1898599.746338 / 6.67 | 1.95262864 / 122.428572 / 6.05 | 0.33900626 / 23.321470 / 6.00 |

Gap is rank$(Z)$ minus the $q=64$ integer ceiling on valid $I_{16}$ witnesses (513/567). No direct general-tensor bpw bound. All 75 $q=1$ integer contraction probes certified gaps of 2 or 3. Synthetic tight 20/24, zero violations.
C11 FP32 medians, 2/3/4 payload bits. Each pair is ns per element / wire GB/s. Within each row the operations are pack, unpack, matvec, attention.
wrap1 · 2 bits 11.795/0.024, 0.805/0.349, 1.524/0.184, 1.252/0.225 · 3 bits 11.522/0.035, 0.828/0.491, 1.495/0.272, 1.342/0.303 · 4 bits 11.653/0.046, 0.949/0.560, 1.630/0.326, 1.368/0.388
wrap3 · 2 bits 12.978/0.024, 0.857/0.364, 1.629/0.192, 1.335/0.234 · 3 bits 13.071/0.033, 1.027/0.426, 1.586/0.276, 1.326/0.330 · 4 bits 13.130/0.043, 0.934/0.602, 1.653/0.340, 1.383/0.407
KV WIN for centered Hadamard + wrap at 2 bits. At 3 bits KL improved but PPL rose vs centered KIVI. Plain wrap OBSTRUCTION vs centered controls.
Weight WIN for plain and activation-weighted wrap at 3 and 4 bits. OBSTRUCTION at 2 bits. The rank-two correction lost to plain wrap.
No universal κ*. Exact first wrap wins vs RTN on the one-spike/64 grid at 2/3/4 bits have κ* = 25316629439/13707252075, 4273749976073/1777262281725, 649401044255/258650445387. Four spikes/64 never won. A fixed histogram reversed the winner by regrouping.
53 existing and 82 new tests passed in three isolated modes, strict C11 and ASan/UBSan passed. Peak 997.9 MiB, CPU offline, WEIGHTS=0. Safety scan passed with zero leaks or internal IDs.
1. Isolate folding from radius search with a zero-exception control at the same byte budget.
2. Repeat against centered controls on longer, independent text and measure decoding latency with fused cache framing.
