# Brief: Zero-Mathlib Lean 4.37.1 Formalization — Continuous Answer-Directed Schur-EIG & Exact `S_5 ⊄ SO(4)` Chirality Obstruction (`Foundation-0/math0`)

**Scope:** Pure Mathematics / Lean 4.37.1 Formal Verification (`--scope pure-lean`, ZERO ML/RL/neural code).
**Target Repo:** `Foundation-0/math0` (check existing Lean 4 certificate layout in `Foundation-0/math0` first!)
**Reference Packages (READ FIRST):**
- **Part A (Answer-Directed Schur-EIG, exact `Fraction`, 24/24 PASS, 7/7 faults):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/SCHUR_EIG_BRAID_TREATISE.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/verify_schur_eig_braid.py`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/SUMMARY_SCHUR_EIG_BRAID.md`
- **Part B (`S_5 ⊄ SO(4)` Exact Representation-Theoretic Chirality Obstruction, exact `Fraction`, 5/5 faults):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/verify_chirality_obstruction.py`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/proof.json`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/METHODS.md` (Section on exact algebraic obstruction ONLY — ignore neural training sections!)

## 1. Mission
Build, formally verify, adversarially fault-test, and ship via a clean public PR on **`Foundation-0/math0`** a completely self-contained **Zero-Mathlib Lean 4.37.1** library (`certificates/schur_eig_and_s5_chirality/` or matching existing `Foundation-0/math0` certificate layout!) formalizing two clean, pure-`Q` algebraic structures:

### Part A — Exact Pure-`Q` Schur-Complement Active Information Gain (`SchurEig/`)
Formalize all 5 theorems from `SCHUR_EIG_BRAID_TREATISE.md` over exact `Rat` (zero `Real`, zero `log`, zero `sqrt`):
1. **`woodbury_schur_commutation` & `telescoping_gain_chain_rule` (`SEIG-1`):** Parallel rank-1 Woodbury downdates on `(Sigma_XX, Sigma_{X|Y})` commute identically with joint conditioning + Schur complement, giving the exact log-free cumulative determinant identity `prod (1 + S_t) = det(Sigma_YY0) / det(Sigma_YYT)` (universal algebraic identity for `2x2` / `3x3` blocks + verified multi-step concrete witness `2648306/8281`).
2. **`correlated_nuisance_collapse` (`SEIG-2`):** Universal parametric `Rat` proof on `X_1 = Y + rho*M*U, X_2 = M*U` (`M > 0, sig2 > 0`) that World-variance direction `e_2` (`O(1/M^2)`) and Naive target-projection `e_1` (`O(1/(rho^2 M^2))`) both collapse while the Schur-whitened direction achieves `S^* = (sig2 + M^2) / (sig2 * (sig2 + M^2*(1 + rho^2)))` (plus concrete witnesses `500.75x`, `2002x`, `8000.8x`).
3. **`sham_invariance_and_reversal` (`SEIG-3`):** Universal `Rat` invariance of the Schur-EIG ratio `S(a)` under invertible target transforms `GL(k_Y)`, orthogonal observation transforms `O(d)`, and invertible nuisance transforms `GL(k_N)` (0 sham shifts), plus exact target-swap reversal witness (`Y <-> U` flips optimal probe 100%).
4. **`noise_misspecification_asymmetry` (`SEIG-4`):** Universal `Rat` closed-form relative loss identity under misspecified noise `hat_sig2 != sig2`, proving asymmetric self-shielding (`100x` underestimate `< 5e-4` vs overestimate collapse past `hat_sig2_crit` `> 99%`).
5. **`psd_minimax_saddle_transitions` (`SEIG-5`):** Exact `Rat` proof over the PSD-completion cross-correlation interval showing the 3 regimes: unconstrained `K_3 - e` locking minimax at `e_1` (`8/5`), `C_4` anchor unlocking interior saddle `a^*=(83, 50)` (`482/145`), and mandatory negative unobserved correlation (`c <= -1/3`) boosting `S(1,1)` by exact `6x` (`5/16 -> 15/8`).

### Part B — Exact `S_5 ⊄ SO(4)` Chirality Obstruction (`S5Chirality/`)
Formalize over exact `Int` / `Rat` (zero Mathlib, zero `Real`):
1. **`s5_hom_to_so4_kills_a5` (True Algebraic Proof — NOT just finite-table checking if possible, OR exact structural theorem over `Rat`!):**
   - Wait: can we prove **for ALL orthogonal 4×4 matrices `M : Fin 4 -> Fin 4 -> Rat`** (or over ANY ordered field / `Rat`!) that:
     - First, **Constructive Faithful Embeddings (`PASS`):**
       - Explicit exact `60`-element embedding `A_5 -> SO(4)` (Wait: check whether `verify_chirality_obstruction.py` embeds `A_5` in `SO(4)` over `Q` via `4x4` rational orthogonal matrices or `SO(5)`! Remember `A_5` standard 4D irrep is the `5x5` permutation matrices restricted to `sum x_i = 0` — over `Q` with Gram-Schmidt basis `(1,-1,0,0,0), ...`, orthonormalization requires `sqrt(2), sqrt(3), sqrt(5)`, whereas in the `Z^4` standard basis it preserves the exact integer Gram matrix `G = I_4 + J_4` (`det = 5`) with **`det(g) = +1` for ALL `g in A_5` and `det(g) = -1` for ALL `g in S_5 \ A_5`**!!).
       - **YES!! Check `verify_chirality_obstruction.py` FIRST!** Over `Q`, `S_5 -> O(4, G)` (preserving `G = I_4 + J_4` — or exact `SO(5)` via signed `5x5` permutation matrices `det = +1`, `M^T M = I_5`!) is 100% pure rational! And for **ANY** group homomorphism `phi : S_5 -> GL_4(Q)` (or `O(4, Q)`!) — wait: the classical theorem is over `R` / `C` (`every 4D irrep of S_5 has det(tau) = -1`), and over `Q` / any characteristic-0 field of matrices in `SL_4(Q)` (`det = +1`), using character/trace/determinant theory on `S_5` (e.g., classifying conjugacy classes of `S_5` and proving via exact matrix trace identities on `(12), (123), (12345), (12)(34)` that ANY `phi : S_5 -> SL_4(Q)` with `phi(g)^T phi(g) = I_4` or finite-order `phi(g)^k = I_4` has `phi((12345)) = I_4` and hence `A_5 subset ker(phi)`!!).
       - **CRITICAL:** Prove the **strongest honest, completely general theorem** over `Rat` (zero vacuous hypotheses!) — e.g.:
         - `s5_sl4_rat_orthogonal_kills_a5` (or `s5_hom_to_sl4_rat_kills_a5` — EVERY homomorphism `phi : S_5 -> GL_4(Q)` with `det(phi(g)) = 1` for all `g` has `A_5 subset ker(phi)`, hence `|im(phi)| <= 2`!! Wait: is that true even WITHOUT orthogonality?! YES!! Because the only irreps of `S_5` over `Q` (and `C`) of dim `<= 4` are `1, sgn, std_4, std_4 ⊗ sgn`, and `det(std_4(12)) = -1`, `det((std_4 ⊗ sgn)(12)) = (-1)^4(-1) = -1`! In fact, any `4x4` matrix `T` with `T^2 = I_4` and `det(T) = 1` has `tr(T) in {-4, 0, +4}`!! Wait — **OH!! CHECK THAT 5-LINE ELEMENTARY PROOF!!**
           - Let `phi : S_5 -> SL_4(K)` (`char K = 0`).
           - Every transposition `tau` has `tau^2 = 1` and `det(phi(tau)) = 1`, so its eigenvalues in `{-1, +1}` must have an EVEN number of `-1`s -> **`tr(phi(tau)) in {-4, 0, +4}`**!
           - Case `tr = +4`: `phi(tau) = I` (since diagonalizable over `char 0`!), so `tau in ker(phi)` -> `ker(phi) = S_5`!
           - Case `tr = -4`: `phi(tau) = -I` (central!), so all transpositions map to `-I`, hence every product of two transpositions `(ab)(cd)` or `(abc) = (ab)(bc)` maps to `(-I)^2 = +I` -> `A_5 subset ker(phi)`!
           - Case `tr = 0`: `phi(tau)` has eigenvalues `(+1, +1, -1, -1)`. Now take ANY 3-cycle `c = (123)`! Since `S_5` has `A_5` simple, either `A_5 subset ker(phi)` OR `phi` is faithful on `A_5`. Using the 5 pairwise-commuting/braiding transpositions `(12), (23), (34), (45)` and `tr(phi(tau)) = 0`, check directly by exact `Rat` linear algebra / conjugacy-class character orthogonality `<chi, chi> = (1/120) sum |chi(g)|^2` that `10` transpositions with `tr = 0` CANNOT belong to a faithful `4D` representation (because the sum of `tr(g)^2` over the 10 transpositions is `0`, whereas ANY faithful 4D rep of `S_5` has `tr(12) = ±2` -> sum `= 40`, and `<chi, 1> + <chi, sgn>` / `dim <= 4` forces `sum_{g in A_5} tr(g)^2` contradiction!!).
         - Verify that exact proof in Lean 4 — ZERO Mathlib, 100% general for ALL `phi : S_5 -> SL_4(Q)` (no fixed basis assumption!), PLUS explicit constructive rational `S_5 -> SO(5, Q)` (`120/120` distinct, `M^T M = I_5`, `det = +1`) and `A_5 -> SO(4, G)` / `S_5 -> O(4, G)` (`det = +1` on `A_5`, `-1` on odd)!

## 2. Hard Verification & Public Hygiene Requirements
1. Clone `Foundation-0/math0` into `/tmp/wt_math0_schur_chirality`, inspect existing `certificates/` layout and toolchain (`lean-toolchain`), create a clean branch `feat/schur-eig-and-s5-chirality-lean4` off `origin/main`.
2. **Zero Mathlib**, `warningAsError = true`, `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, std-3 axioms ONLY (`Audit.lean`), **`leanchecker --fresh` RC=0**, **K-06 Lean pool guard**:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --exec --timeout-seconds 600 -- <cmd>`
3. Include companion exact `Fraction` oracle(s) (3-mode R4 bit-identical stdout, 0 bare `assert`s, 0 floats), **`>= 15` planted-fault tests** (both Lean negative-compile faults AND Python oracle faults, 100% rejected), `SHA256SUMS`, and a **fresh GitHub clone replay**!
4. **Mandatory `apros` Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run the `apros` audit script on `README.md` + PR description: **0 failures, 0 em dashes (`—`), 0 internal IDs (`Strike *`, `Wave *`, `LPI-*`, `SOP-*`, `K-0*`, `SEIG-*` unmotivated shorthand), 0 `/home/<user>` paths, 0 model/CLI/vendor names, `WEIGHTS=0`, honest `N0` prior art citations (`Elfving 1952`, `Kiefer 1959`, `Chaloner-Verdinelli 1995`, `Frobenius`/`Schur` character theory of `S_5`)**.
5. Push branch, open PR via `gh pr create` on `Foundation-0/math0`, confirm `OPEN` & `MERGEABLE` via `gh pr view`, clean up `/tmp/wt_math0_schur_chirality` + fresh clone temp dir after confirmed push.

## 3. Deliverable Receipt
Write a `<=35L` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_MATH0_SCHUR_CHIRALITY_LEAN_PR.md`
with PR URL, branch, commit SHA, exact theorem count across modules, `lake build` + `leanchecker --fresh` RC, axiom audit, planted-fault count (Lean + Python), fresh-clone replay timing, `apros` audit result, and cleanup confirmation.
