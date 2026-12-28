# Independent Blinded 7-Gate Audit + SOP-27 Why-Peel of `WittCarryBorderRank` (`OPUS56_V32`)

Audit the deliverable at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/deliverable` strictly read-only (do NOT modify files inside `deliverable/`).

**Required outputs:**
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/AUDIT_FLASH_OPUS56_V32_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/SOP27_WHY_PEEL_OPUS56_V32.md`

Run strictly CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).

## 7 Gates
1. **Clean-room Lean 4.37.1 build:** Copy `deliverable/lean/` (without any `.lake/`) to `/tmp/audit_v32_lean`. Verify `lean-toolchain` = `leanprover/lean4:v4.37.1`, zero external deps (`packages = []`), and run `lake build --wfail` (exit 0, zero warnings).
2. **Lean source hygiene:** Word-boundary grep over all `.lean` files for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Mathlib` -> 0 tactic/import hits.
3. **Complete axiom footprint:** Enumerate EVERY declared theorem across all `.lean` files in `deliverable/lean/`, generate an auditor-owned `#print axioms` file in `/tmp/audit_v32_lean`, run `lake env lean`, verify 100% of theorems depend only on `{propext, Classical.choice, Quot.sound}` (0 missing, 0 custom axioms).
4. **Independent kernel replay:** Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v WittCarryBorderRank` in `/tmp/audit_v32_lean` -> exit 0. Delete `/tmp/audit_v32_lean` afterward.
5. **Zero-shared-code Python + 3-mode parity:**
   - AST-check all `.py` files under `deliverable/` -> 0 bare `assert`s.
   - Run `deliverable/src/verify.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`: verify all exit 0 and stdout is byte-identical across all 3 modes (report sha256).
   - Write and run a small auditor-owned zero-shared-code script `/tmp/audit_v32_indep.py` (delete afterward) verifying:
     (a) `witt_carry_coset_well_defined` on concrete `p=2, 3` lifts,
     (b) explicit `2×2×2` `p=2` `Δ=2` locus equality `|L_2(2)| = |B_2(2)| = 244`,
     (c) at least 50 independent cancelling `2×2×2` `Δ=4` tuples over `F_2` all satisfy `κ(U) ∈ T(U)`.
6. **Hygiene, privacy, `apros`, `SHA256SUMS`:**
   - Check `deliverable/` has study-local `.gitignore`, NO `.lake/`, NO `__pycache__/`, NO `*.pyc`, NO binaries.
   - Grep `deliverable/` for internal IDs (`OPUS56`, `V32`, `V31`, `V29`, `V28`, `V26`, `LPI-`, `SOP-`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`), `/home/` paths, secrets, agent/vendor names -> 0 hits (flag any hit as blocker!).
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` -> 0/0 PASS.
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` -> 100% OK covering every file except `SHA256SUMS` itself.
7. **SOP-27 Recursive Why-Peel + T1–T4 False-Bedrock Sieve (`SOP27_WHY_PEEL_OPUS56_V32.md`):**
   - Peel WHY `κ(U) ∈ T(U)` held for every single cancelling tuple across nearly a million multisets up to `3×3×3 Δ=6` (`p=2`), `2×2×2 Δ=6` (`p=3`), and `2×2×2 Δ=4` (`p=5`):
     - T1: Is `κ(U) = 0` literally (as a tensor)? (FALSE — `carry_nonzero_example` shows `κ = 1 ≠ 0` while `[κ] = 0`!)
     - T2: Does the `3×3×3 Δ≤6` census prove universal `L_Δ(p) = B_Δ^{(1)}(p)` for all `Δ` and dimensions? (FALSE — codimension collapse at `3×3×3` for `Δ≥4`, since each term imposes `7` constraints on a `27`-dim space; high-codimension regimes like `4×4×4` or order-4 `2×2×2×2` remain untested!)
     - T3: Does order-2 (matrices) universally have `[κ(U)] = 0`? (TRUE — proved by lifting row-span basis vectors with zero complementary coordinates, placing the entire integer carry in `R ⊗ F_p^{n_2} ⊆ T(U)`!)
     - T4: Certified bedrock boundary — Lean rigorously certifies `witt_carry_coset_well_defined`, `reach_iff_coset`, `border_iff_fiber`, `reach_iff_border_of_carry_trivial`, and `L_1(p) = B_1(p)` for all primes/shapes; higher `Δ ≥ 2` Lean proofs and `4×4×4` / order-4 dual quadratic-form obstruction checks remain explicitly OPEN.

Write concise `AUDIT_FLASH_OPUS56_V32_VERDICT.md` (`<= 60` lines) with the 7-gate table, any observations/blockers, and final `VERDICT: PASS` or `VERDICT: FAIL`.
