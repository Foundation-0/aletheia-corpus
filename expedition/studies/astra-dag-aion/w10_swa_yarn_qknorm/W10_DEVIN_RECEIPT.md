# W10 Devin Pass-3 Receipt

Date: 2026-12-05  
Status: **PASS**  
Scope: `w10_swa_yarn_qknorm/` only. All paths in this receipt are relative to that directory.

## 1. Lean proof repair

`SWAYaRNQKNormCert.lean` now builds cleanly after the two intended one-line proof fixes:

- `simplex_head_algebra`: parenthesized the RHS as `((x-p)*vv+A) + (x*(xh-vv)+B)`, matching the use site in `simplex_dot_decomposition`.
- `simplex_attention_output_bound`: changed the mass rewrite to `rw [hnatmass] at hold2 hweak2`, making both sides of `Nat.le_trans hold2 hweak2` agree.

No other proof or statement text was intentionally changed.

## 2. Theorem and axiom coverage

- Public theorem/lemma declarations in `SWAYaRNQKNormCert.lean`: **180**
- Duplicate declaration names: **0**
- Private theorem/lemma declarations: **0**
- `VerifyAxioms.lean`: regenerated as `import SWAYaRNQKNormCert` plus exactly **180** `#print axioms W10.<name>` commands
- Driver order: exact certificate source order
- `axioms.log`: exactly **180** unique lines, in the same source order, one per public theorem/lemma

Axiom breakdown over all 180 entries:

| Axiom set | Theorems |
|---|---:|
| no axioms | 132 |
| `[propext]` only | 15 |
| `[Quot.sound]` only | 1 |
| `[propext, Quot.sound]` | 32 |
| **total** | **180** |

Across the 48 axiom-dependent entries, `propext` appears in 47 entries and `Quot.sound` appears in 33 entries. Every dependency is within `{propext, Quot.sound}`.

Disallowed axiom counts in `axioms.log`:

| Token | Occurrences |
|---|---:|
| `Classical.choice` | 0 |
| `sorryAx` | 0 |
| `Lean.ofReduceBool` | 0 |
| `Lean.trustCompiler` | 0 |

Canonical artifact SHA-256 values recorded by the oracle audit:

| Artifact | SHA-256 |
|---|---|
| `SWAYaRNQKNormCert.lean` | `eea95c1675363f094418e78099ad002b15b497d84b7ea98921cb31ea4c1fc0ba` |
| `VerifyAxioms.lean` | `7b88a9677d9f4d2156afcec7abd0106e9db17dc2d10d7b52efd8306ef538063c` |
| `axioms.log` | `a8c564e6d2a9f64b40c05b8b666db7cf70f76cc983b7324d99c12acee9b43bb5` |

## 3. Lean verification gates

| Command | RC | stderr | Result |
|---|---:|---:|---|
| `lake build` | 0 | 0 B | 0 warnings, 0 errors |
| `lake env lean VerifyAxioms.lean > axioms.log` | 0 | 0 B | 180 lines / 10,066 B written |
| `lake env leanchecker --fresh SWAYaRNQKNormCert` | 0 | 0 B | stdout also 0 B |
| `lake env leanchecker --fresh VerifyAxioms` | 0 | 0 B | stdout also 0 B |

The `lake build` stdout consisted of successful build/status output plus the expected `#print axioms` information lines from compiling `VerifyAxioms`; compiler warning and error line counts were both zero.

## 4. Python oracle and regression gates

Canonical JSON:

- `w10_results.json` SHA-256: `8e95a3c68ab2e7fef3fda7184f4bbfdef88e0fe29f714e426f31674293482038`
- Size: **253,367 bytes**

| Command | RC | stderr | stdout result |
|---|---:|---:|---|
| `python3 -I -B verify_w10_swa_yarn.py --write` | 0 | 0 B | canonical JSON written |
| `python3 -I -B verify_w10_swa_yarn.py --check` | 0 | 0 B | same SHA-256 and byte count |
| `python3 -I -O -B verify_w10_swa_yarn.py --check` | 0 | 0 B | same SHA-256 and byte count |
| `python3 -I -B -W error verify_w10_swa_yarn.py --check` | 0 | 0 B | same SHA-256 and byte count |
| `python3 -I -B test_w10_swa_yarn.py` | 0 | 0 B | 8/8 tests passed |

Thus the three isolated check modes (`-I -B`, `-I -O -B`, and `-I -B -W error`) are byte-identical and warning-clean.

Oracle control totals:

- Exact vector trials: **72**
- R5 rejected controls: **7/7**
  - `cauchy_schwarz`
  - `normalized_ceiling`
  - `layers`
  - `memory_saving`
  - `sym_crossover`
  - `visibility`
  - `output_bound`
- Certificate audit mutation tests, exact witnesses, window-edge tests, quantization tests, and result-population tests: all passed in the 8-test unittest suite.

## 5. Experiment context

The numerical proxy uses 8 seeds, 28 layer positions, 7 YaRN/global layers `[2, 3, 4, 9, 13, 15, 16]`, 21 SWA layers, `d_head=16`, and `WINDOW=16`. It consists of independent last-query probes for each layer mask; it is not a trained-weight stack and has no rotary-phase model.

Architecture accounting in the canonical JSON:

- Parameters: **2,288,831,488**
- Embedding parameters: **409,659,392**
- Per-layer block parameters: **67,113,216**
- Hidden / intermediate / head dimension: **2048 / 8192 / 128**
- Query heads / KV heads: **24 / 8**

## 6. Experiment A key numbers

Experiment A measures quantization error under radial key outliers. At `L=128`, every reported cell has **224 queries** and **9,856 visible logits**. The table below is the strongest outlier case (`M=200`) in joint K/V-plus-weight quantization mode, comparing raw keys with unit-RMS-normalized keys.

| Bits | Raw logit MAE | Raw max err. | Raw KL | Raw SQNR dB | RMS logit MAE | RMS max err. | RMS KL | RMS SQNR dB |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 81.39295820 | 909.53310165 | 152.27138675 | -2.63680450 | 0.58833714 | 3.24646399 | 0.24538626 | 1.39045942 |
| 3 | 30.26509223 | 407.75600271 | 27.37196115 | 0.09769068 | 0.26445219 | 1.30932387 | 0.05186868 | 8.22050170 |
| 4 | 13.38013946 | 149.64244488 | 6.96994190 | 3.56009267 | 0.12264907 | 0.73276291 | 0.01128854 | 15.02102750 |

The RMS control is therefore doing the intended work in this probe: at 4 bits and `M=200`, maximum logit error falls from **149.64244488** to **0.73276291**, mean KL falls from **6.96994190** to **0.01128854** nats, and output SQNR rises from **3.56009267 dB** to **15.02102750 dB**.

For the same `L=128, M=200, RMS, 4-bit` slice, the mode split is:

| Mode | Logit MAE | Max logit err. | KL nats | Output SQNR dB |
|---|---:|---:|---:|---:|
| KV quantization only | 0.07964096 | 0.41318494 | 0.00454602 | 17.01276556 |
| Weight quantization only | 0.09222109 | 0.48826775 | 0.00636215 | 19.88895435 |
| Joint quantization | 0.12264907 | 0.73276291 | 0.01128854 | 15.02102750 |

## 7. Experiment B key numbers

Experiment B is a paired last-query retrieval probe. At `L=128`, the FP64 mask controls behave as designed:

- Prefix target, SWA layers: FP64 top-1 = **0.0** because the prefix target is outside the sliding window.
- Local target, SWA layers: FP64 top-1 = **1.0**.
- Prefix target, all-layer aggregate: FP64 top-1 = **0.25**, exactly the 7/28 global-layer fraction.
- Local target, all-layer aggregate: FP64 top-1 = **1.0**.

Selected nonzero-error cells at `L=128`:

| Task / layer group / policy | Top-1 | TV | KL nats | Output SQNR dB | Max logit err. |
|---|---:|---:|---:|---:|---:|
| prefix / global / uniform33 | 0.67857143 | 0.17805588 | 0.11436689 | 7.26388658 | 3.21539292 |
| prefix / global / mixed42_22 | 0.91071429 | 0.09128810 | 0.03124207 | 11.58325967 | 1.37604169 |
| local / global / uniform33 | 0.69642857 | 0.21330460 | 0.19462608 | 6.49887691 | 3.08373702 |
| local / global / mixed42_22 | 0.89285714 | 0.09666228 | 0.03344780 | 11.61342286 | 1.54200750 |
| local / SWA / uniform33 | 0.77976190 | 0.17159870 | 0.13332844 | 7.71147224 | 3.29343591 |
| local / SWA / mixed42_22 | 0.75000000 | 0.24020817 | 0.41948890 | 3.60076634 | 8.10855043 |

The global-layer rows show the benefit of the asymmetric 4-bit-K/2-bit-V allocation under this probe. The SWA local rows are also serialized as `exp_c.local_L128` in the canonical JSON.

## 8. Experiment C key numbers

Memory-slot ratios at `W=2048` are exact rationals:

| Context L | Hybrid/full slot ratio | Saving |
|---:|---:|---:|
| 1024 | 1 | 0 |
| 2048 | 1 | 0 |
| 4096 | 5/8 | 3/8 |
| 6144 | 1/2 | 1/2 |
| 16384 | 11/32 | 21/32 |
| 32768 | 19/64 | 45/64 |
| 262144 | 131/512 | 381/512 |

Other exact Experiment C values:

- `short_saving`: **0**
- `symmetric_16W_relative_premium`: **13/57**
- `cost_per_W_at_16W`:
  - `inverted22_44`: **616**
  - `mixed32_22`: **644**
  - `uniform32`: **665**
  - `mixed42_22`: **756**
  - `uniform33`: **798**
  - `mixed44_22`: **980**

These cost numbers are the canonical JSON's per-KV-channel accounting units; payload-byte conversions for the checkpointed contexts are present in `w10_results.json`.

## 9. Final assessment

Pass-3 polish is complete: the certificate builds warning-free, all 180 public theorems/lemmas are covered exactly once in source order, fresh kernel checking passes for both Lean libraries, every theorem dependency is limited to `propext` and/or `Quot.sound`, the Python oracle is reproducible across all three isolated interpreter modes, and the regression suite passes with zero stderr output.
