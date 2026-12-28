You are performing an independent blinded 7-gate verification audit and `SOP-27` Why-Peel for `OPUS56_V31` (`Delta3Lifting` — exact `Δ = 3` unrestricted mod-`p²` tensor lifting classification + Strassen adjugate commutator obstruction) in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction`

### Strict CPU-Only Independent Verification Rules
- Run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`).
- Read `OPUS56_V31_REPORT.md` and inspect `deliverable/` completely.

### 7-Gate Verification Checklist
1. **Gate 1 — Clean-Room Lean Build:** Copy `deliverable/lean` (no `.lake/`) to `/tmp/audit_v31_lean`. Verify `lean-toolchain` = `leanprover/lean4:v4.37.1`, `lake-manifest.json` has `packages = []`, and run `lake build --wfail` (confirm exit 0, zero warnings!).
2. **Gate 2 — Lean Source Hygiene:** Grep all `*.lean` in `deliverable/lean` for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `Mathlib` -> MUST be zero hits.
3. **Gate 3 — Axiom Footprint:** Run `lake env lean PrintAxioms.lean` in `/tmp/audit_v31_lean`; programmatically parse EVERY declared theorem in `Delta3Lifting` and verify EVERY axiom set is a subset of `{propext, Classical.choice, Quot.sound}` (or `[]`), zero custom axioms, zero omissions.
4. **Gate 4 — Independent Kernel Replay:** Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v Delta3Lifting` in `/tmp/audit_v31_lean` -> MUST exit 0! Delete `/tmp/audit_v31_lean` afterward.
5. **Gate 5 — Independent Zero-Shared-Code Python Verification + 3-Mode Parity:**
   - AST-check `deliverable/src/verify_delta3.py` for ZERO bare `assert` statements.
   - Run `deliverable/src/verify_delta3.py` under `-I -B`, `-I -O -B`, `-I -B -W error` -> confirm exit 0 and byte-identical stdout!
   - Write & run a small **auditor-owned zero-shared-code script** in `/tmp/audit_v31_indep.py` (delete afterward!) that independently checks:
     - `ALG = e000 + e101 + e011 + e202 + e022` IS reachable via a concrete `Δ=3` mod-4 and mod-9 lift AND is NOT in `σ_3` or `Tan + σ_1` over `F_2`!
     - `STR` (`I, E_01, E_10`) has flattening rank `(3,3,3)` AND nonzero Strassen commutator `K(STR) = E_00 - E_11` over `F_2` and `F_3`!
6. **Gate 6 — Deliverable Hygiene, Privacy, `apros` & `SHA256SUMS`:**
   - Scan ALL files in `deliverable/` for `.lake/`, `__pycache__/`, binaries, internal IDs (`OPUS56`, `V31`, `V29`, `V28`, `V26`, `LPI-`, `SOP-`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`), `/home/<user>` paths, secrets, and agent/vendor names.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` -> confirm `0/0`!
   - Run `(cd deliverable && sha256sum -c SHA256SUMS)` -> confirm 100% OK, zero untracked files.
7. **Gate 7 — `SOP-27` Recursive Why-Peel + T1–T4 False-Bedrock Sieve (`SOP27_WHY_PEEL_OPUS56_V31.md`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/SOP27_WHY_PEEL_OPUS56_V31.md` with explicit `T1`, `T2`, `T3`, `T4` sieve verdicts peeling:
     1. Why `ALG = F[x,y]/(x,y)^2` escapes `σ_3 ∪ (Tan + σ_1)` yet lands cleanly in `C_3` (degree-1 border rank 3 vs tensor rank 5!),
     2. Why Strassen's adjugate commutator `K(E)` annihilates all five families of `L_3(p)` yet catches `STR` (`μ=(3,3,3)`) and misses the `57,456` `2×3×3` small-field exclusions,
     3. The exact Witt-vector carry vs `F_p[ε]/(ε^2)` border-rank boundary (`Δ = 1, 2, 3` vs `Δ >= 4`)!

### Required Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/AUDIT_FLASH_OPUS56_V31_VERDICT.md` (7-gate table, PR #107 readiness checklist, and `VERDICT: PASS` or exact blocker).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/SOP27_WHY_PEEL_OPUS56_V31.md`.
