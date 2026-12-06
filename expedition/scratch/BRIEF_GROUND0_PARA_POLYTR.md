# Strike U-3: Clean-Room Pure-Init Lean 4.36.0 Formalization of `Para(Optic)` × `PolyTr_U` × Sequential Weight-Space Compilation

## Strict Rules & Clean-Room Hygiene
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- **STRICT AGPL QUARANTINE (`P521`):** NEVER read, clone, inspect, or reference `TensorType/open-games-RLib` (AGPL-3.0). Formalize ONLY from first principles / mathematical definitions summarized in `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC06_W3.md` (`sha256:9cdbd5aefbaf0b17c758b49ab8b61abc10323d5ce0ccf5ca3569a3e2788c8ee3`).
- **CANONICAL LEAN DESTINATION:** All theorems will be promoted to **`Foundation-0/ground0`** after blinded audit (`SOP-11`). Write clean, publication-grade, zero-Mathlib, **Pure-`Init` Lean `4.36.0`** (`[]` axioms only — zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `axiom`, zero `native_decide`!).
- **Own-Terms-First (Law 5):** No label smuggling or cosmetic renaming. Every algebraic structure must carry concrete executable/decidable witnesses, exact composition laws, and explicit counterexample obstructions!

## Workspace & Deliverables (`$HOME/Projects/expedition/studies/ground0-para-polytr/`)
Create a standalone Lake project (`lean-toolchain` pinned to `leanprover/lean4:v4.36.0`, `lakefile.toml`, zero external dependencies) containing three tightly integrated, non-vacuous modules (target `>= 180` genuine Pure-`Init` theorems, zero tautology bloat):

1. **`Ground0ParaOptic.lean` (`P521` Clean-Room):**
   - Parameterized lenses/optics `ParaLens P A B` (`fwd : P -> A -> B`, `bwd : P -> A -> B -> P × A` or exact integer/rational `ParaOptic` over `Int` / `RatPair`).
   - Exact associative composition & identity laws (up to canonical parameter-product reassociation), `gd_a` exact-step gradient-descent lens (over exact integer/rational coordinates), and multi-agent `Nash` equilibrium operator `S_M ⊠` (best-response fixed-point predicate + concrete 2-player exact-$\mathbb{Z}$ witness & non-existence counterexample!).
   - Bridge theorem: show that a single layer of `PC-WSC` (`W_eff = W_0 + P_null(M_g ⊙ ΔW)`) is an exact morphism in `ParaLens` whose benign-subspace invariance `G_benign · P_null(ΔW) = 0` is a **preserved backward/forward invariant** of the lens!

2. **`Ground0PolyTr.lean` (`P522` Clean-Room):**
   - Concrete finite polynomial functors `Poly` (`positions : Type` / `Fin n`, `directions : Fin n -> Nat`), polynomial morphisms (dependent lenses `(onPos, onDir)`), composition, identity, and exact traced polynomial / dynamical-system transition structure (`PolyTr` / `OrgTr` over finite state spaces & exact discrete traces).
   - **Exact Obstruction Theorem (`P522` Remark 7.20 — Non-Existence of Finite Products in `PolyTr_U`):** Prove constructively via an explicit minimal finite counterexample that the natural trace-preserving product fails universality (concrete universal-property obstruction witness — NOT a vacuous hypothesis!).
   - **Closure / Composition Theorem (`P522` Thm 8.21 finite-state exact analog):** Prove closure of finite traced dynamical coalitions (`OrgTr`) under sequential/feedback composition with exact invariant preservation.

3. **`Ground0PCWSCFunctor.lean` (Exact-Operator Braid `P521 × P522 × PC-WSC-Seq`):**
   - Model an $L$-layer sequential weight-space compiler as an iterated `ParaLens` / `OrgTr` chain with per-layer exact-$\mathbb{Q}$ residual drift `e_l` and Lipschitz gain `K_l`.
   - Prove the exact functorial drift-propagation inequality (matching `PC-WSC-Seq` in Pure-`Init` Lean `4.36.0`) AND the **Obstruction Duality Theorem**: prove constructively that when calibration rank $N_{\text{cal}} < K$, a non-trivial nullspace vector orthogonal to all calibration samples exists and can carry arbitrary eval drift while remaining invisible to `cal`-only projection (formalizing the exact `W8`/`PC-WSC-Seq` `OVERFIT_OBSTRUCTION` in Pure-`Init`!).

4. **Independent Zero-Shared-Code Exact-$\mathbb{Q}$ Python Verifier (`verify_para_polytr.py`):**
   - Independently checks all finite witnesses (`ParaLens` composition, `gd_a` lens step, Nash `S_M ⊠`, `PolyTr` finite-product counterexample, `L`-layer drift bound, and `N_cal < K` rank-deficiency obstruction) using `fractions.Fraction` & `int` only, plus R5 negative controls (`test_para_polytr.py`, zero bare `assert`s).

## Required Verification Gates
- `lake build` (`0` errors, `0` warnings).
- Live `#print axioms` check confirming `100%` of theorems use `[]` axioms (Pure-`Init`), zero `sorry`/`axiom`/`native_decide`.
- Run `$HOME/.local/bin/leanchecker --fresh` on every module (`RC=0`).
- `3x` `python3 -I -B` bit-exactness parity on `verify_para_polytr.py` + `test_para_polytr.py`.
- `PYCACHE=0`, `0` `/home/<user>` literals, `SHA256SUMS` passing `sha256sum -c`, `$HOME/.local/bin/aletheia audit-check` `PASS`.
- Write receipt to `$HOME/Projects/expedition/scratch/GROUND0_PARA_POLYTR_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, theorem count, `leanchecker --fresh`, receipt path + SHA-256) AND `swarm_wait` in the same response.
