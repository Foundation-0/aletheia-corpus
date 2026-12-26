# Brief: Pure-Init Lean 4 Formalization PR to Foundation-0/math0 (LoopedWSP + GroupMamba Exact Theorems)

STRICT CONSTRAINTS:
- Strict H4 compliance: ZERO Claude references anywhere. No local CUDA (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
- Do NOT run `git push` or `gh pr create` yet — prepare the verified worktree, Lean proofs, `lake build` + `leanchecker --fresh` RC=0 receipts, and `apros`-gated `PR_BODY.md` locally for coordinator review and push.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting `PR_BODY.md`.

CONTEXT & SOURCE THEOREMS:
- Read:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/LOOPED_WSP_WHY_PEEL.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/FINDINGS.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/author_graph/FINDINGS.md`
- Base repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`
- First fetch `origin/main` cleanly and create an isolated git worktree:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_looped_wsp_lean` on branch `feat/looped-wsp-and-cross-scan-exact-theorems`.

THEOREMS TO FORMALIZE (Pure `Init` Lean 4, ZERO `sorry`, ZERO `axiom`, standard axioms ONLY via `#print axioms`):
Inspect the existing `math0` directory structure and Lean toolchain (`lean-toolchain`, `lakefile.*`, recent pure-`Init` Lean modules) and place the new module cleanly following repo conventions (e.g., `LoopedCircuitExact.lean` or appropriate folder + root import / lakefile target).

Prove all 6 non-vacuous, exact, mathematically faithful theorems (with explicit witness/counterexample theorems where relevant so nothing is vacuously true!):
1. `bipartite_mod3_min_modulus`: On a 2-state bipartite parity/alternation with tie-breaking, modulus 2 collapses parity-plus-separator states (explicit counterexample/obstruction) while modulus 3 is the exact minimal period separating states without collision.
2. `tau_gate_quarter_margin`: For exact 2-weight threshold gate (`|W1| = 2`, step separation 1/2 scaled to exact integers/rationals), the exact safe perturbation deadband is `|δ| ≤ 1/4` (proved both as sufficient condition inside `[-1/4, 1/4]` AND sharp failure witness outside `1/4`, e.g. `1/4 + ε` / exact integer form `4*|δ| ≤ 1` vs `4*|δ| > 1`).
3. `maze_monotone_absorbing_2D`: Monotone Bellman/BFS relaxation operator on a finite 2D grid with absorbing target is order-preserving, keeps target fixed, and stabilizes at the exact finite step bound (proved in pure `Init`, non-vacuous witness).
4. `parabolic_binary24_ulp_collapse`: Exact IEEE-754 binary24 (`p = 24` significand bits) ULP-spacing theorem on parabolic lifting `f(r, c) = r^2 + c^2`: formalize the exact binary24 rounding/ULP grid (`ulp(x) = 2^(⌊log2 x⌋ - 23)`) and prove the exact integer collapse thresholds:
   - at `s = 1388`, `2*s^2 = 3853088` has `ulp = 1/4` (first exact tie threshold where distinct nearby parabolic values lose spacing / collide under `s`-scale rounding — verify the exact formula from `LOOPED_WSP_WHY_PEEL.md` & `EXCAVATION_REPORT.md`!),
   - at `s = 1648`, `s^2 + c^2` ULP reaches exact collision threshold for 4-way neighbors,
   - at `s = 2049`, `2*s^2 = 8396802 > 2^23 = 8388608` enters `ulp = 1` (and `2*2049^2 + 1` or `(2049, 2049)` neighbor delta rounds to wrong sign / flips ordering in binary24 round-to-nearest-even!).
   Verify every exact threshold directly against the actual `maze.npz` formula in `EXCAVATION_REPORT.md` before formalizing so the Lean theorem matches the real numerical mechanism 100%!
5. `prefix_avg_blelloch_equiv`: When query/key projections vanish (`W_q = W_k = 0`), uniform causal prefix sums/averages over associative monoid `(sum, count)` equal the parallel Blelloch associative tree-scan output (`O(log T)` depth), proved for all nonempty lists/arrays!
6. `cross_scan_transpose_adjoint`: Exact finite-index bijection/adjoint theorem for 2D grid transpose-scan (`idx : Fin H × Fin W → Fin (W * H)`): the true transpose-scan adjoint (backward reshape) uses `(W, H)` indexing (exact two-sided inverse `backward_WH (forward x) = x`), whereas reshaping as `(H, W)` (`backward_HW`) fails to invert `forward` for every non-square grid `H ≠ W` with `H ≥ 2, W ≥ 2` (explicit witness and general proof for all `H ≠ W`, `H ≥ 2, W ≥ 2`, while agreeing when `H = W`)!

VERIFICATION GATE (ALL REQUIRED):
1. `lake build` on the new target(s) exits 0 with zero warnings (`sorry`, unused vars, deprecation).
2. `$HOME/.local/bin/leanchecker --fresh <Module>` exits 0!
3. `#print axioms` on every main theorem shows ONLY standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice` or empty `[]` — prefer empty `[]` where constructive!).
4. Check `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes PR_BODY.md` exits 0 (plain language, zero em-dashes, zero internal IDs, zero `/home/` paths, ending with `> Automated posting by agentic team with human oversight.`).
5. Commit cleanly on `feat/looped-wsp-and-cross-scan-exact-theorems` (do NOT push) and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_looped_wsp_lean/FINDINGS.md` (`<=30L`) with commit SHA, theorem list, `#print axioms` receipt, `lake build` + `leanchecker --fresh` RC=0 receipts, and file SHA-256 hashes.
