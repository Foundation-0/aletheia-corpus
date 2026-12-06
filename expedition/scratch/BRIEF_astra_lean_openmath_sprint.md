# Brief: `astra-lean-openmath-sprint` — Clean-Room Pure-`Init` Lean `4.36.0` Proof Sprint via Devin `fusion` (`GPT-6.2 Astra` + `SWE-2.1`) + Unlimited `swe-2-1-xhigh`

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/Projects/expedition/scratch/DEVIN_MISTRAL_WIRING_RECEIPT.md` (`sha256:e3fc53e4...`) FIRST to use the exact verified `devin -p` invocation (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` for theorem/proof architecture, unlimited `swe-2-1-xhigh`/`swe-2-1-high` for heavy Lean proof iteration, and free `swe-2-flash-medium` for quick syntax/helper checks).

## Objective (Burn Weekly `fusion` Quota Hard Before ~02:03 CST Reset — `$0.00` API Spend!)
Execute a disciplined **Clean-Room Pure-`Init` Lean `4.36.0` + `leanchecker --fresh` Formal Proof Sprint** (`0` Mathlib bloat, `#print axioms` strictly `[]` [Pure-`Init`, not even `Classical.choice` or `propext` if achievable; document exact axiom list if any `propext`/`Quot.sound` is used, NEVER `sorry`/`Lean.ofReduceBool`/`Lean.trustCompiler`!]), applying `daVinci-Prover` (`arXiv:2611.16433v1`) **AST signature-locking** (write exact non-trivial target theorem signatures FIRST, lock them, and never weaken or tautologize a statement!).

## Absolute Constraints
- **`$0.00` live Meta/Mistral/Modal/WC spend.** Use ONLY local Lean `4.36.0` + `leanchecker --fresh` and Devin CLI (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`, `swe-2-1-xhigh`, `swe-2-1-high`, `swe-2-flash-medium`). NEVER invoke any `claude*` model (`H4`) or `gpt-*-luna`.
- **Host Guard (`K-06`):** Run `lake build` / `lean` single-threaded (`-j 1` or `<= 2`) so RAM stays gentle alongside sibling workers. `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`.
- **Anti-Vacuity & Exactness (`Laws 3, 4, 5`):**
  - ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `unsafe`, ZERO tautologies (`x = x`, `x - x = 0`, vacuous `False -> P`, trivial `True`).
  - Verify EVERY theorem with BOTH live `lake build` (`0` warnings) AND `leanchecker --fresh` (`RC=0`) AND explicit `#print axioms` check script!
  - Clean-room ONLY: do NOT copy-paste copyrighted code; independently formalize mathematical statements from scratch in Pure-`Init` Lean `4.36.0` and credit original mathematical sources (`Law 4` honest novelty tags `N0`/`N1`).

## Three Concrete Formal Proof Targets (`$HOME/Projects/expedition/studies/astra_lean_sprint_dec05/`)

### Target L1 — `ProbFormer` `Eq.(33)` Shift-Invariance Obstruction & Exact Repair Certificate (`ProbFormerShift.lean`)
- Read concise slice (`<=100L`) of `$HOME/Projects/expedition/scratch/NANOCAST_PROBFORMER_REPORT.md`.
- Formalize in Pure-`Init` Lean `4.36.0` (exact integer/rational scaling model of softmax/attention log-sum-exp & second-moment attention variance):
  1. **Obstruction Theorem:** Prove an explicit counterexample theorem + general algebraic obstruction showing that the un-centered / un-shifted `Eq.(33)` expression is **NOT** invariant under constant logit shift `z_i -> z_i + c` (for `c != 0` with non-trivial weights), quantifying the exact distortion factor!
  2. **Exact Repair Theorem:** Prove that the centered/shift-invariant repaired operator IS strictly invariant under arbitrary uniform logit shifts `z_i -> z_i + c` for ALL vectors `z` and ALL shifts `c`, AND preserves non-negativity (`variance >= 0`) and exact zero-variance iff constant values!

### Target L2 — High-Value Clean-Room Pure-`Init` Lifts from `open-math-results` (`P497`, `OpenMathLifts.lean`)
- Read concise slice (`<=120L`) of `$HOME/Projects/expedition/scratch/OPEN_MATH_RESULTS_EXCAVATION.md`.
- Select **3–4 genuinely non-trivial algebraic / combinatorial / number-theoretic / discrete-inequality theorems** from `P497` (that are self-contained and cleanly expressible over `Nat`/`Int`/exact rationals without Mathlib!).
- Use `devin` `fusion` (`GPT-6.2 Astra` + `SWE-2.1`) to architect clean Pure-`Init` proof strategies, and `swe-2-1-xhigh` (unlimited!) to complete & polish every tactic/term proof to `0` warnings and `[]` axioms!

### Target L3 — Weight-Space Intertwiner & Constructive Bottleneck Holonomy Extensions (`WeightSpaceHolonomy.lean`)
- Read concise slice (`<=100L`) of `$HOME/Projects/hbri-platos-key/lean/HBRIIntertwiner.lean` (or `README.md`) and `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md` (`<=80L`).
- Use `devin` `fusion` (`GPT-6.2 Astra` — the weight-space programming specialist!) to formulate & prove **4+ new Pure-`Init` Lean `4.36.0` theorems** on exact discrete/rational **weight-space compilation, subspace orthogonal non-interference (`Delta W * U_allow = 0`), and low-bit quantized intertwiner commutation** (e.g., exact conditions under which a low-bit quantized weight matrix preserves a linear/affine intertwiner & zero cross-subspace interference under rank-`r` LoRA updates!).

## Verification & Deliverables
1. Standalone Lean `4.36.0` Lake project under `$HOME/Projects/expedition/studies/astra_lean_sprint_dec05/` with `lakefile.toml` (matching `hbri-platos-key` / `sili-vertical` Pure-`Init` style), `lean-toolchain` (`v4.36.0`), `ProbFormerShift.lean`, `OpenMathLifts.lean`, `WeightSpaceHolonomy.lean`, and `VerifyAxioms.lean`.
2. Run `lake build` (`0` errors, `0` warnings), `leanchecker --fresh` (`RC=0` across all modules), explicit `#print axioms` verification (`[]` / exact whitelist, `0` `sorry`/`Lean.ofReduceBool`/`Lean.trustCompiler`), and `audit-check --safety-scan` (`PASS`).
3. Write comprehensive receipt `$HOME/Projects/expedition/scratch/ASTRA_LEAN_SPRINT_RECEIPT.md` listing EVERY proved theorem name, exact axiom set, `leanchecker --fresh` RC, Devin call breakdown (`fusion` vs `swe-2-1` vs `swe-2-flash`), and SHA-256s.
4. Update `verification/AUDIT_LOG.md` with honest Law-4 tags (`N0`/`N1`, exact `Lean 4.36.0 + leanchecker --fresh` oracle).
5. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` with exact theorem counts, axiom counts, `leanchecker --fresh` RC, receipt path + SHA-256, and call `swarm_wait`.
