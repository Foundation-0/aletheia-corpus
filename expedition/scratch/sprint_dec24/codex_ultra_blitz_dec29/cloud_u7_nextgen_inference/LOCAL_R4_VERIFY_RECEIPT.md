# LOCAL R4 3/3 VERIFICATION RECEIPT — CLOUD-U7

**Verifier role:** Non-frontier local extraction & R4 re-verification (independent of the cloud run).
**Input report:** `CLOUD_U7_REPORT.md` (Sections 9–12).
**Working dir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u7_nextgen_inference/`
**Verdict: EXACT MATCH — local reproduction is byte-identical to the cloud receipt on every checked axis.**

## 1. Extracted files and SHA-256 (vs. Section 11.3)

Files extracted verbatim from the Section 9 / Section 10 fenced code blocks (UTF-8, LF, final newline preserved):

| File | Local SHA-256 | Section 11.3 SHA-256 | Match |
|---|---|---|---|
| `tri_arch_deconv_graph_csp1.py` | `47ffd685621169d171b5d7271a64552f4f01b7606cc984b6b45afa8bc3400355` | `47ffd685…0355` | YES |
| `verify_cloud_u7.py` | `60fcdefbc6a9969c2dbf7c8b306624299eaace9ada7f2becd2db209d3c9c4d8c` | `60fcdefb…d8c` | YES |
| Captured cloud stdout (Section 11.2 block) | `e1c16b4c852a27c056e0dff506637be08b70853a93124bd960043303988d3f84` | `e1c16b4c…f84` | YES |

**Bare `assert` audit: 0 found.** Confirmed two ways: (a) `grep -nE '^\s*assert\b'` over both files returns no matches; (b) the verifier's own AST walk (`ast.parse` + `ast.walk`, checking for `ast.Assert` nodes over both modules) passed inside every run, printing `asserts=0`.

## 2. Environment

- Interpreter: CPython **3.12.14**, NumPy **2.3.5** — exact match to the cloud run (Section 11.1/11.2), installed via `uv` into local venv `.venv-r4` (system `python3` is 3.14.8 without NumPy and was not used).
- CPU only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, plus `OPENBLAS_NUM_THREADS=1` and `OMP_NUM_THREADS=1` per Section 11.1.
- Note on `-I`: isolated mode removes the script's directory from `sys.path`, so the sibling import `import tri_arch_deconv_graph_csp1` fails unless the engine module is importable elsewhere. A byte-identical copy of `tri_arch_deconv_graph_csp1.py` was placed in `.venv-r4/lib/python3.12/site-packages/` (local, reversible) so the exact commanded invocations could run unmodified. No source file was altered.

## 3. R4 3/3 mode results

| Mode | Command | Exit code | stderr | stdout SHA-256 |
|---|---|---:|---|---|
| 1 (normal) | `python3 -I -B verify_cloud_u7.py` | **0** | empty | `e1c16b4c852a27c056e0dff506637be08b70853a93124bd960043303988d3f84` |
| 2 (optimized) | `python3 -I -O -B verify_cloud_u7.py` | **0** | empty | `e1c16b4c852a27c056e0dff506637be08b70853a93124bd960043303988d3f84` |
| 3 (warnings-as-errors) | `python3 -I -B -W error verify_cloud_u7.py` | **0** | empty | `e1c16b4c852a27c056e0dff506637be08b70853a93124bd960043303988d3f84` |
| Cloud (Section 11.2) | — | — | — | `e1c16b4c852a27c056e0dff506637be08b70853a93124bd960043303988d3f84` |

**R4 3/3 exit codes: 0/0/0. Stdout parity: all three local modes byte-identical to each other (`cmp` clean) AND byte-identical to the cloud stdout (`cmp`/`diff` clean, zero differing bytes).** Final stdout line in all modes: `R4 3/3 PASS`.

## 4. Metric-by-metric comparison vs. Section 12 (programmatic, all PASS)

- **12.1 Exact computation:** S5 prefixes 1536/1536, directed reachability 1536/1536, shortest distance 1536/1536, weak connectivity 1536/1536, dynamic min-plus updates 1536/1536 (512/512 × seeds 17/29/43 each). Reachable queries total 99+84+98 = **281**, matching the report.
- **12.2 Numerics/growth:** scan discrepancies 7.994e-14 / 9.237e-14 / 9.948e-14; observer discrepancies 5.174e-14 / 5.584e-14 / 7.061e-14; birth loss change **0.0** on all three seeds; gradients −2.524267e-03/−1.010808e-02/−3.784431e-02 (head) and −8.535414e-04/−7.262098e-04/−1.243335e-03 (graph read); uncancelled birth shock 0.351140/0.312099/0.370244; first gradient step down on all seeds. All exact matches.
- **12.3 Signal recovery:** observer MSE 0.059222/0.049589/0.053408; predicted risk 0.054106/0.053390/0.053337; output SNR 9.706/10.852/10.604 dB; gains over raw +11.270/+11.950/+11.586, EMA +3.594/+4.298/+4.134 (mean 4.009 dB), positional softmax +0.225/+0.511/+0.284 (mean 0.340 dB), dot-product softmax +8.353/+9.026/+8.601; analytical gains 4.172/4.230/4.237 and 0.474/0.650/0.250. All exact matches.
- **12.4 Matched nulls:** reversed-order S5 hits 8/14/12; misaligned reach 361/371/355; misaligned distances 340/355/323; SNR gains over wrong order +9.877/+10.845/+10.792, misaligned slots +5.780/+6.888/+7.402, reversed reliability +7.904/+8.807/+8.727. All exact matches.
- **12.5 Fault injection (re-executed locally, 6/6 detected):** each fault was re-introduced as a one-line mutation in an isolated copy (`fault_injection/f1…f6/`) and the optimized verifier re-run. Results reproduce Section 12.5 exactly:

| # | Injected fault (reconstructed) | Exit | Observed failure | Section 12.5 |
|---|---|---:|---|---|
| 1 | Reverse normal permutation composition | 1 | `RuntimeError: exact tasks` | match |
| 2 | Add one to every relaxed edge cost | 1 | `RuntimeError: exact tasks` | match |
| 3 | Remove persistence (RHO) from lifted transition | 1 | `RuntimeError: observer` | match |
| 4 | Reverse min-plus tree operands | 1 | `RuntimeError: dynamic min-plus` | match |
| 5 | Replace binary generate AND with OR | 1 | `RuntimeError: carry` | match |
| 6 | Add the paired birth branches | 1 | `RuntimeError: birth` | match |

Caveat: the report does not publish the author's exact mutation diffs; the six mutations above are faithful reconstructions of the described faults and trigger the identical check failures, but they are not claimed to be character-identical to the original injections. Fault-injection runs used `-B -O` without `-I` (run from each mutation's own directory so the sibling import resolves).

## 5. Verdict

**MATCH.** Extracted sources hash identically to Section 11.3; zero bare `assert` statements; R4 modes 3/3 exit 0 with empty stderr; local stdout is byte-for-byte identical across all three modes and identical to the cloud stdout (SHA-256 `e1c16b4c…88d3f84` in all four cases); every Section 12 metric (1536/1536 exact-computation totals, 281 reachable queries, 0.0 birth loss change, all SNR gains, all matched nulls, all six fault-injection detections) reproduces exactly on local CPU.

## Artifacts

- `tri_arch_deconv_graph_csp1.py`, `verify_cloud_u7.py` — extracted sources (hashes above)
- `cloud_stdout_expected.txt` — Section 11.2 stdout block
- `r4_mode{1,2,3}.stdout` / `.stderr` — local run captures
- `fault_injection/f1…f6/` — mutated copies, outputs, exit codes
- `.venv-r4/` — local CPython 3.12.14 + NumPy 2.3.5 environment
