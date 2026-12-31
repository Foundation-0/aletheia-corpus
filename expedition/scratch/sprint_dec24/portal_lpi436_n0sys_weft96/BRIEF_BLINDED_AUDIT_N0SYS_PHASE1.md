# Blinded Independent Technical Audit — Verification Bundle

Audit snapshot directory (read-only): `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/n0sys_phase1_audit`
Output verdict file (exact path): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/AUDIT_N0SYS_PHASE1_VERDICT.md`

## Rules
- Treat the snapshot directory as strictly read-only. Do not write inside it; use `TMPDIR=/dev/shm` for any temporary files or test scripts.
- Verify everything directly by reading the files and executing independent checks in isolated Python (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B`).

## Audit Checklist (Verify Every Item Independently)
1. **Manifest, Replay & Mode Parity:**
   - Run `sha256sum -c SHA256SUMS.txt` inside the snapshot.
   - Run `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B n0sys/run_r4.py --check --jobs 2` from the read-only snapshot. Confirm exit 0 and zero residual bytecode.
   - Verify whether all 5 verification/mutation scripts (`verify_phase0.py`, `mutate_phase0.py`, `verify_phase1.py`, `mutate_phase1.py`, `independent_checks.py`) produce byte-identical output across `-I -B`, `-I -O -B`, and `-I -B -W error`, with zero bare `assert` statements and zero float usage in exact rational paths.
2. **Mathematical & Adjudication Soundness (`F5`, `F6`, `F7` + Phase 0 Non-Regression):**
   - Inspect `fixtures/F5_singleton_vs_contested_72.json`, `fixtures/F6_pairwise_impossibility_G1_G2.json`, `fixtures/F7_threshold_impossibility_quarter_half_threequarters.json`, `n0sys/adjudicate.py`, `n0sys/graph.py`, `n0sys/verify_phase1.py`, `n0sys/independent_checks.py`, and `PHASE1_REPORT.md`.
   - Write and run at least one small independent scratch script in `/dev/shm` (zero shared imports from the snapshot!) that independently re-derives the key numerical/combinatorial claims of `F5`, `F6`, and `F7` (e.g., exact rational thresholds, graph/impossibility witnesses, contested vs singleton separation) and tries to falsify or find edge-case holes in the adjudication logic.
   - Check whether `independent_checks.py` truly shares zero helper code with `n0sys/adjudicate.py` / `verify_phase1.py`, and whether `mutate_phase1.py` tests real semantic/logic mutations (not just trivial string/schema tweaks).
3. **Prose, Scope & Public-Release Hygiene:**
   - Check every claim in `README.md`, `PHASE1_REPORT.md`, and `INTERFACE_CONTRACT.md` against the actual computed outputs and fixtures — flag any overclaim, missing hypothesis, or scope mismatch.
   - Check all 27 files for local path leaks (`/home/`, `/Users/`), Unicode em/en dashes, stray internal tags, or self-leaking wordlists.

## Required Verdict Format (`AUDIT_N0SYS_PHASE1_VERDICT.md`, `<= 45` lines)
- Line 1 MUST be exactly:
  `VERDICT: PASS | P0:0 | P1:0 | P2:0`
  OR `VERDICT: PASS_WITH_FIXES | P0:<n> | P1:<n> | P2:<n>`
  OR `VERDICT: FAIL | P0:<n> | P1:<n> | P2:<n>`
- Classify findings strictly:
  - `P0`: mathematical error, false theorem/claim, broken replay, or non-trivial mutant survival / vacuous verifier.
  - `P1`: missing hypothesis, prior-art/scope overclaim, RO-replay failure, or significant code/test gap.
  - `P2`: minor prose precision, formatting, or hygiene polish.
- List exact file:line citations for every finding (if any) and summarize your independent scratch check outputs.
