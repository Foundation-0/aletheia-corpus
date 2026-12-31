# Independent Blinded Delta Re-Audit — Sparse Matching-Cayley GPU Study (5 P1 + 5 P2 Closure)

## Role & Rules
You are an independent adversarial mathematical, kernel, and ML empirical auditor conducting a **delta re-audit** of a revised study bundle.
- Read-only snapshot directory (DO NOT modify any file inside):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_delta_audit`
- Prior audit report (`PASS_WITH_FIXES | P0: 0 | P1: 5 | P2: 5`, read-only):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_delta_prior_verdict.md`
- Author's item-by-item repair summary (read-only):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_delta_repair_summary.md`
- Write your complete verdict ONLY to:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_delta_audit_verdict.md`
- Any scratch replay or adversarial mutation scripts MUST be placed in `/tmp` and deleted before finishing.
- Pure CPU only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).

## Mandatory Audit Checklist
1. **Snapshot Integrity, Data Custody & Independent R4 Replay:**
   - Verify `sha256sum -c SHA256SUMS.txt` (15/15 OK) BEFORE and AFTER your tests.
   - Confirm `GROUP_OOD_GPU.json`, `LM_RACE_GPU.json`, `TRITON_GPU_BENCH.json`, and `curves.svg` match their prior SHA-256 digests (`9ebe1557e1ac...`, `fd0f5600c4fa...`, `da9c6a3f59ba...`, `a02582687f9f...`) byte-identically!
   - Replay `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2` inside the read-only snapshot (confirm exit 0, `183,728` checks, `49/49` killed mutants, `0` survivors, `0` misattributed, `0` exception-only, 3 interpreter modes byte-identical, `PYCACHE=0`).
2. **Audit ALL 5 Prior P1 Items (`P1-1`..`P1-5`) + ALL 5 Prior P2 Items (`P2-1`..`P2-5`):**
   - **P1-1..P1-5:** Independently reproduce ALL 5 prior surviving mutations (`range(2,17)->range(2,16)`, `[5,6]->[5]`, `range(-8,9)->range(-8,8)`, `bracket(e,f)->bracket(f,e)`, `>n-2 -> >n-3`) on a `/tmp` copy of `verify_matching_cayley.py` AND confirm every single one now FAILS inside `verify_matching_cayley.py` itself! Also test at least 3 fresh boundary mutations on the newly added checks.
   - **P2-1:** Verify honest explicit `N0`/`N1_prov` novelty tags (and zero `N2_prov` / unrefereed disclaimer) in `MANUSCRIPT.md` and `STUDY_GPU_REPORT.md`.
   - **P2-2:** Inspect `bench_triton_cayley.py` (`_factor`) and verify `m=2` is either mathematically fixed (verify exact `(I-B)` solve for `m=2` on CPU in `/tmp`!) or cleanly guarded, with note that GPU benchmarks ran `m >= 16`.
   - **P2-3:** Inspect `triton_matching_cayley.py` (`Matching.forward` / schedule validation) and confirm invalid non-matching schedules are cleanly rejected while valid `schedule()` outputs pass.
   - **P2-4:** Inspect `run_r4.py` clean-room text & AST hygiene scan and verify via a `/tmp` copy that synthetic host-path / tracking-ID / tool-name leaks in `MANUSCRIPT.md` and `STUDY_GPU_REPORT.md` are genuinely caught.
   - **P2-5:** Inspect `MANUSCRIPT.md` provenance wording and confirm environment/harness figures are clearly distinguished from fields stored in the 3 GPU JSON files.
3. **Regression & Clean-Room Check:**
   - Verify no new errors, bare `assert`s, path leaks, internal tracking IDs, or model/vendor/CLI names were introduced.

## Verdict Format
First two lines of `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_delta_audit_verdict.md` MUST be:
```
VERDICT: PASS | PASS_WITH_FIXES | FAIL
P0: <int> | P1: <int> | P2: <int>
```
Followed by an itemized closure table for `P1-1..P1-5` and `P2-1..P2-5`, independent `/tmp` mutation & `m=2`/clean-room gate test results, and custody/SHA confirmation.
