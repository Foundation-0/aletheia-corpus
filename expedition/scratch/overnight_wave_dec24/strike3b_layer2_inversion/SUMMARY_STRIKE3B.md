# Strike 3B Summary (Layer-2 Discrete Super-Symbol Inversion, RTX 3080 Laptop)

Registered verdict: **FALSIFIED**. Both preregistered kill gates fail on both corpora.

CPU re-verification: `smoke_cpu.py` exits 0 in all 3 R4 modes (`-I -B`, `-I -O -B`,
`-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) with byte-identical stdout SHA-256
`946c93cd6ade9c4558105efa4e4ed082015099cd95a3af247f3728878dc949e8`, SMOKE PASS 8 groups.

## Test BPB, paired 5-seed means (seeds 17, 29, 43, 71, 101; 171,136 params per arm)

| arm | grammar | cpython |
|---|---|---|
| L1_baseline | 0.988298 | 2.732526 |
| L2_mi_pool | 0.991487 | 2.686665 |
| L2_entropy_spike | 0.988161 | 2.683766 |
| L2_entropy_spike_null | 0.991487 | 2.677331 |
| L2_factored_supersymbol | 0.987050 | 2.755289 |
| L2_supersymbol_misaligned_null | 0.987790 | 2.759659 |

## Gate scorecard (preregistered margins)
- Gate 1 (entropy-spike routing): needs (mi_pool - entropy) >= 0.01 and
  (null - entropy) >= 0.01 on one corpus. Grammar: +0.003326 / +0.003326. CPython:
  +0.002899 / -0.006435. FAIL on both.
- Gate 2 (factored super-symbol): needs (L1 - factored) >= 0.02 and
  (misaligned_null - factored) >= 0.01 on one corpus. Grammar: +0.001248 / +0.000740.
  CPython: -0.022763 / +0.004370. FAIL on both.
- Honest reading: entropy-spike routing ties L1 on grammar and beats it by 0.049 BPB
  on CPython, but the reversed null beats it too on CPython, so the routing rule is
  not the active ingredient. Factored super-symbols help on grammar (-0.0012 BPB,
  far under margin) and hurt on CPython (+0.0228 BPB).

## Lossless codec audits (per corpus, per factored arm)
- Byte round-trip decode(Z)==original on train and test: PASS. Canonical re-encode
  idempotence: PASS. Online-boundary stability at 103 cut points: PASS.
- Grammar L2 test compression 0.6489 (3.082 bytes/Z-token); CPython Z/L1 0.9259
  (1.743 bytes/Z-token). Softmax row-sum error <= 1e-9; reproduction delta vs
  prior L1/L2 runs <= 3.6e-9 BPB.

## NVML telemetry (139.15 s wall, 19,200 steps, 120,729,600 tokens)
- 69.99 W average (2,643 samples, ~50 ms), 9,739.8 J = 2.7055 Wh per run,
  80.7 uJ/token (12,395 tokens/J). Sampled device peak 813.19 MiB, torch peak
  allocated 217.80 MiB, exit `memory_allocated()==0` (0 bytes).

## Smoke-test caveat
On grammar the entropy routing rule degenerates (left-cut fraction 0.031, 0%
agreement with the MI rule on deterministic triples), matching the preregistered
headroom caveat; grammar alone cannot discriminate the routing arms.
