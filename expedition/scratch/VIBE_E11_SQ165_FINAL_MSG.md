All verification is complete. Every recomputed percentage matches the study's claims exactly, fixture counts check out (27 raise + 27 flip = 54), and the file has zero bare asserts.

# Independent Adversarial Audit Report

## 1. Verdict: **PASS_WITH_NITS**

## 2. Summary Table

| # | Objective | Status |
|---|---|---|
| 1 | Exact Mathematical & Numerical Fidelity | PASS — all recomputed values match |
| 2 | Honest Disclosure of Caveats & Unrun Stages | PASS |
| 3 | Verifier, Mutation Suite & Packaging Rigor | PASS_WITH_NITS |
| 4 | Security & Static-Analysis Audit | PASS |

## 3. Numerical Verification Table

| Metric | Claimed | Recomputed from primary source | Citation |
|---|---|---|---|
| 4b KLD Δ `wt_safe_1` | `-3.21%` | `(0.45929-0.47453)/0.47453 = -3.21%` | hf_job_stdout.log:116 |
| 4b KLD Δ `wt_safe_2` | `-2.85%` | `-2.85%` | hf_job_stdout.log:118 |
| 3b KLD Δ `wt_aggr` | `-34.90%` | `(2.33749-3.59069)/3.59069 = -34.90%` | hf_job_stdout.log:119 |
| 3b PPL ratio | `3.39x` | `467.2556/137.7744 = 3.3915` | hf_job_stdout.log:115,119 |
| BF16 vs `null_unif_frob` | `-42.41%` | `(0.04752-0.08252)/0.08252 = -42.41%` | hf_job_stdout.log:122,108 |
| BF16 vs `null_rand_spd` | `-68.93%` | `-68.93%` | hf_job_stdout.log:125,108 |
| 4b null deltas `+4.15/+12.33/+102.45/+283.75%` | as stated | all exact | hf_job_stdout.log:122–132 |
| 3b null deltas `-10.18/-10.39/-6.97/+16.61%` | as stated | all exact | hf_job_stdout.log:122–132 |
| Gibbs max | `<= 1.4219` vs `2.2969` | max grid = 1.4219; Part-1 2.296875; `+0.55%` / `+62.43%` | log:110–119; verifier:63 |
| AM–GM cap | `0.8173 <= 1.001` | max `amgm_max_r` over 10 configs = 0.8173 | log:110–119 |
| `a*` shift 4b→3b | `5.0x` | `5e-2/1e-2 = 5.0` (vs `4^{-3}/4^{-4}=4`) | log:117,119 |
| Cost | `$0.3724`/`$0.3733` | `1676*0.8/3600=0.372444`; `1680*0.8/3600=0.373333` | hf_job_execution_metadata.json:4–8,15–19 |
| NVML energy | `3.50368 Wh`, `0.084951 J/tok`, `11.771527 tok/J` | all exact; `P·t` vs `E` rel err `4.5e-6` | stage_p0_baseline.json nvml block |
| WT operator / AM–GM bound | `≤ (1-γ)²a/4` | algebraically sound: eigenvalues of `a(H+aI)⁻¹H(H+aI)⁻¹` ≤ `1/(4a)`; boundary γ=1 gives identity | preregistration.json:99; STUDY.md:73 |
| Selection rules | safe_1/safe_2/aggr | independent re-derivation matches log exactly (`5/10` safe) | log:120; verifier select fn |
| `wt_aggr` 3b vs Part-1 `1.6794` | trails | `2.33749 > 1.6794`, honestly reported | STUDY.md:110; verifier:63 |

## 4. Findings

**BLOCKER:** none.

**NIT:**
- `python/verify_sleep_part2_receipts.py:1157,1240` — internal docstring/`require` state ">= 48" AST mutants while `STUDY.md:124` and CI claim exactly `96`. My independent hand-count of single-op `Compare` + `BoolOp` sites in the 5 target functions yields ≈96–98, so the claim is consistent, but the code's own acceptance threshold (48) is looser than the advertised 96. (Exact count not executable under the read-only constraint.)
- `STUDY.md:57` — "roughly 6x faster than full `eigh`" is not derivable from any receipt (no full-eigh timing recorded); unverifiable but clearly flagged as approximate.

**NOTE:**
- GPU runner script (`script_sha256 6b9b6300…`) is **not** included in the workspace; `STUDY.md:36–38` discloses this provenance split accurately. Only its hash is verifiable locally.
- Adverse findings are disclosed without spin: `null_unif_aggr` BF16 win (`0.69412` vs `0.94594`, STUDY.md:93), `6/16 -> 5/16` 4-bit prompt drop (STUDY.md:51), `wt_aggr` trailing Part-1 at 3-bit (STUDY.md:110), and `P1c/P2a/P2b/P3` all strictly `UNRUN` with `weights_sha256_after: null` — no fabricated or extrapolated numbers found.
- Verifier: 0 bare `assert` statements (confirmed by AST scan); 54 tamper mutants (F01–F27 + FL01–FL27) counted exactly; mutation fixtures coherently re-sync log+JSON hashes, so they test real tamper vectors. `SHA256SUMS` covers all 8 payload files; no secrets, no `[REDACTED_SECRET:unix_home_path]` or `[REDACTED_SECRET:macos_users_path]` paths, no model weights; the verifier's own forbidden-token list guards this.
- CI (`.github/workflows/...yml`): `permissions: contents: read`, SHA-pinned actions, `persist-credentials: false`, path-scoped triggers, `timeout-minutes: 10` — least-privilege and clean. `check.sh` uses `mktemp -d` with trap cleanup and safe quoting throughout.