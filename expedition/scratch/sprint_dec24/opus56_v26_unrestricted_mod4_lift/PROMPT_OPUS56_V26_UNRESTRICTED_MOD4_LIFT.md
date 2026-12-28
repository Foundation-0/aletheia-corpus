You are a pure-mathematics and formal-verification researcher working strictly on 100% pure algebra (bilinear complexity / tensor rank over Z, Z/4Z, and F_2) and Lean 4.37.1 (`Init`-only) verification.

Working directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift
Create this directory and keep ALL outputs, code, proofs, data, and `deliverable/` inside it.

### Single Focused Pure-Math Frontier Goal
Our previous pure-math study (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm`, inspect its `OPUS56_V24_REPORT.md`, `lean/V24/LiftingCore.lean`, and `trackB/`) proved in Lean that if `D = sum_{r=1}^R u_r (x) v_r (x) w_r ≡ T (mod 2)` with parity defect `b(D) = (D-T)/2 mod 2` and tangent map `J_D`, then any mod-4 lift adding `Delta'` *even-factor* extra rank-1 terms (`x_s = 2 e_s`) must satisfy `Delta' >= max_i mu_i(D)`, where `mu_i(D) = min_X rk_{F2} flatten_i(b + J_D X)`. Exhaustive F_2 linear algebra proved `mu_i >= 2` in ALL three modes for ALL 7 binary fast-matrix-multiplication (FMM) schemes (`f444`, `path47`, `optf444`, `atgl`, `c3` of rank 47 for `4x4`, and `f445`, `optf445` of rank 60 for `4x4x5`), while leaving TWO major mathematical frontiers open:

1. **Frontier 1 — Unrestricted Local Mod-4 Lift Obstruction Theorem (`Delta = 1` AND `Delta = 2`, Formalized in `Init`-only Lean 4.37.1!):**
   - Drop the "even-factor" restriction! Consider an **UNRESTRICTED** local mod-4 lift of `D` of rank `R + Delta`:
     `L = sum_{r=1}^R (u_r + 2 du_r) (x) (v_r + 2 dv_r) (x) (w_r + 2 dw_r) + sum_{s=1}^Delta x_s ≡ T (mod 4)`
     where each extra rank-1 term `x_s = a_s (x) b_s (x) c_s` is an **arbitrary** integer (or `Z/4Z`) rank-1 tensor (NOT assumed divisible by 2!).
   - **Check & Prove `Delta = 1`:** Since `D ≡ T (mod 2)`, `L ≡ T (mod 2)` forces `x_1 ≡ 0 (mod 2)`. For a rank-1 tensor over `Z` (or `Z/4Z`), `a_1 (x) b_1 (x) c_1 ≡ 0 (mod 2)` iff at least one factor vector is `0 (mod 2)`! Hence `x_1 = 2 e_1` with `e_1` rank-1 mod 2 is **FORCED AUTOMATICALLY**! Therefore `mu_i(D) >= 2` rules out **ALL unrestricted local rank-(R+1) mod-4 lifts** (so NO local rank-48 mod-4 lift exists for ANY of the five binary `4x4` rank-47 schemes, and NO local rank-61 mod-4 lift for `f445`/`optf445`!).
   - **Check & Prove `Delta = 2` (Strassen's `47 -> 49` Barrier!):** Now `x_1 + x_2 ≡ 0 (mod 2)`. Prove carefully over `F_2` that the sum of two rank-1 tensors vanishes iff EITHER:
     (a) Both `x_1 ≡ 0 (mod 2)` and `x_2 ≡ 0 (mod 2)` (so `x_1 + x_2 = 2(e_1 + e_2)` has flattening rank `<= 2` in every mode), OR
     (b) Neither is `0 (mod 2)`, in which case `x_1 ≡ x_2 (mod 2)` as nonzero rank-1 tensors over `F_2`, so their factor vectors agree mod 2: `a_2 = a_1 + 2 da`, `b_2 = b_1 + 2 db`, `c_2 = c_1 + 2 dc` (WAIT: carefully check signs/scaling over `F_2`! In `F_2`, the only nonzero scalar is `1`, so two nonzero rank-1 tensors `u (x) v (x) w` and `u' (x) v' (x) w'` over `F_2` are equal IFF `u = u'`, `v = v'`, `w = w'` — prove this uniqueness lemma cleanly in Lean!). Then expanding `x_1 + x_2` mod 4 gives:
     `x_1 + x_2 ≡ 2 (a_1(x)b_1(x)c_1 + da(x)b_1(x)c_1 + a_1(x)db(x)c_1 + a_1(x)b_1(x)dc) (mod 4)`!
     Notice that in mode 1 this is `a_1 (x) (b_1(x)c_1 + db(x)c_1 + b_1(x)dc) + da (x) (b_1(x)c_1)`, which has **mode-1 flattening rank `<= 2`**! And symmetrically **mode-2 flattening rank `<= 2`** and **mode-3 flattening rank `<= 2`**!
     **WAIT — CHECK ONE SUBTLETY!** What if in case (b), we also test `x_1 - x_2`? Over `Z/4Z`, `-a_2 = 3 a_2 ≡ a_2 (mod 2)`, so the sign is absorbed into `da`! Check EVERY edge case over `Z/4Z` (and `Z`) carefully!
     **CONSEQUENCE:** `Delta = 2` (unrestricted local rank-`R+2` mod-4 lift, i.e., `47 -> 49`!) STILL forces `rk_{F2} flatten_i(b + J_D X) <= 2` in ALL three modes! So **`max_i mu_i(D) >= 3` rules out ALL unrestricted local rank-(R+2) mod-4 lifts**, AND what about **`Delta = 3`**? Check carefully: can 3 nonzero rank-1 tensors sum to `0 mod 2`? YES! E.g. `(u_1 + u_2)(x)v(x)w + u_1(x)v(x)w + u_2(x)v(x)w = 0 (mod 2)`! Compute the exact flattening-rank upper bound for `Delta = 3` (is it `<= 3` or could it be `<= 4` in some mode? PROVE the sharp bound for `Delta = 3` and general `Delta`!).

2. **Frontier 2 — Exact Determination of `mu_i in {2, 3}` AND Unrestricted `R+2` Mod-4 Lift Existence / Impossibility Across ALL 7 FMM Schemes (`f444, path47, optf444, atgl, c3, f445, optf445`)!**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/trackB/` (reusing its clean binary tensor fixtures and `mu.cpp`/`mu2.cpp` ideas — never modifying `opus56_v24`!).
   - Notice in V24: `mu_1(f444)` printed `FEASIBLE dim-2 subspace p1=16 p2=2184`, and `c3` mode 2 & `optf445` mode 1 hit `mu = 2`!
   - **TASK 2A:** Verify that exact `f444` mode-1 `dim-2` witness (`p1=16, p2=2184`) explicitly! Reconstruct the exact `E in b + im J_D` with `rk flatten_1(E) = 2` and verify `D + 2 J_D(d) + 2 E ≡ T (mod 4)` independently!
   - **TASK 2B:** For ALL 7 binary schemes (`f444, path47, optf444, atgl, c3, f445, optf445`) and ALL 3 modes (`21` `(scheme, mode)` pairs total!), resolve as many `[2, 3]` intervals as possible to EXACT integers (`2` vs `>= 3`) using smart, fast C++17 (`-O3 -Wall -Wextra -Werror`, zero `cpp/int-overflow` hazards — all index math in `std::size_t`!):
     - Exploit the **exact structure of `mu_i = 2`**: `b in im J_D + span(p_1 (x) Q_1 + p_2 (x) Q_2)`. Instead of brute-forcing `C(65535, 2) ~ 2.1e9` pairs blindly, use **left-kernel projection (`K = ker J_D^T`) + syndrome structure / dual-annihilator rank** OR structured search (weight-1/2/3/4 vectors `p_1, p_2`, orbit-symmetry reduction under `GL_4` / transpose / cyclic symmetries of the scheme, plus random/guided rank-2 coset search in `b + im J_D` via alternating projection / greedy rank minimization)!
     - Also check **DIRECT `R+2` (`Delta = 2`) UNRESTRICTED LIFTABILITY**: even when `mu_1 = mu_2 = mu_3 = 2`, a `Delta = 2` lift requires the *SAME* tensor `E in b + im J_D` to have `tensor_rank_{F2}(E) <= 2` (for even-factor `2e_1 + 2e_2`) OR the paired-odd tangent form `a(x)b(x)c + da(x)b(x)c + a(x)db(x)c + a(x)b(x)dc`!
       **WHOA!!** Test whether `b + im J_D` contains ANY **rank-2 tensor** (`e_1 + e_2`) OR ANY **paired-odd tangent tensor**! (Note: a rank-2 tensor `e_1 + e_2` has `flatten_1` rank `<= 2`, `flatten_2` rank `<= 2`, `flatten_3` rank `<= 2` SIMULTANEOUSLY! And a paired-odd tangent tensor has `a_1 (x) b_1 (x) c_1` plus its 3 first-order perturbations — check its exact flattening rank AND whether `c3` or `f444` or `optf445` can actually lift to **rank 49 (or 62) mod 4** via `Delta = 2`, OR prove an even sharper obstruction ruling out `Delta = 2` lifts even when `mu_i = 2`!)
   - **TASK 2C:** Independently verify the `f444` dual-certificate stream (fast C++ or chunked Python verifier, `< 30s`) so the `mu_i >= 2` lower bound has an **independent zero-shared-code dual-certificate replay** in addition to primal elimination!

3. **Formalize in Lean 4.37.1 (`Init`-only, ZERO `sorry`, ZERO custom `axiom`, ZERO Mathlib):**
   - Put Lean project in `lean/` (name the package cleanly e.g. `Mod4Lifting` — avoid internal IDs like `V26` in deliverable code/docs!).
   - Formalize and verify with `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`:
     - Rank-1 uniqueness over `F_2` (`a ⊗ b ⊗ c = a' ⊗ b' ⊗ c' ≠ 0 => a=a' ∧ b=b' ∧ c=c'`),
     - Rank-1 divisibility by 2 over `Z` (`a ⊗ b ⊗ c ≡ 0 mod 2 => 2|a ∨ 2|b ∨ 2|c`),
     - **Unrestricted `Delta = 1` Local Mod-4 Lift Obstruction Theorem** (`mu_i(D) >= 2 => NO unrestricted local rank-(R+1) mod-4 lift`),
     - **Unrestricted `Delta = 2` Local Mod-4 Lift Obstruction Theorem** (`max_i mu_i(D) >= 3 => NO unrestricted local rank-(R+2) mod-4 lift`, handling BOTH even-factor `x_1, x_2 ≡ 0 mod 2` AND paired-odd `x_1 ≡ x_2 ≠ 0 mod 2`!),
     - Sharp `Delta = 3` (or general `Delta`) flattening-rank bound (and paired-odd vs rank-2 exact structure lemma if proved!).
     - Print `#print axioms` on EVERY headline theorem (must be at most `[propext, Classical.choice, Quot.sound]`, ideally empty!).

4. **Deliverable Hygiene, `apros` Gate & Final Report:**
   - Python R4 hygiene: ZERO bare `assert`s; verify under `-I -B`, `-I -O -B`, `-I -B -W error`.
   - C++ CodeQL hygiene: `-O3 -Wall -Wextra -Werror`, ALL index/size arithmetic in `std::size_t` / `uint64_t` (ZERO `cpp/int-overflow` hazards!).
   - Clean self-contained `deliverable/` (`README.md`, `lean/`, `src/`, `results/`, `reproduce.sh`, `SHA256SUMS`) with ZERO `/home/` paths, ZERO secrets, ZERO model/vendor/CLI names, ZERO internal IDs (`V24`/`V26`/`OPUS56`/`LOCAL*`/`LPI-*`/`SOP-*`/`Track S*`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0 failures, 0 warnings`)!
   - Write comprehensive report at:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/OPUS56_V26_UNRESTRICTED_MOD4_LIFT_REPORT.md`
     with exact theorem statements, full `21`-cell `(scheme, mode)` table, independent witness & dual-certificate checks, T1-T4 false-bedrock peel, honest Law-4 `N0`/`N1`/`N2` tags, Lean fresh replay receipt, and `SHA256SUMS` hash!

Resource constraints:
- `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`.
- Cap every heavy search subprocess cleanly (`<= 120s` per run) so you finish well inside the 1800s budget with zero orphaned processes!
