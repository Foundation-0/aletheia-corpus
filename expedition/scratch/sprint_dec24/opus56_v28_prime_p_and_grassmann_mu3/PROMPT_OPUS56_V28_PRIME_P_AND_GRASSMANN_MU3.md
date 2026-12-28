You are a pure-mathematics and formal-verification researcher working strictly on 100% pure algebra (bilinear complexity / tensor rank / mod-p^2 lifting obstructions over Z, Z/p^2 Z, and F_p) and Lean 4.37.1 (`Init`-only) verification.

Working directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3
Create this directory and keep ALL code, proofs, data, `deliverable/`, and `OPUS56_V28_REPORT.md` inside it.

### Single Focused Pure-Math Frontier Goal (Directly Extending `opus56_v26_unrestricted_mod4_lift`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/OPUS56_V26_UNRESTRICTED_MOD4_LIFT_REPORT.md` and its `deliverable/lean/Mod4Lifting/` first (read-only — never modify `opus56_v26`!).

`opus56_v26` proved in `Init`-only Lean 4.37.1 that for ANY `Delta >= 0`, any unrestricted local mod-4 lift of a binary scheme `D ≡ T (mod 2)` with `Delta` arbitrary integer rank-1 extra terms satisfies `Delta >= max_i mu_i(D)` (via `even_sum_halves_rank_le`), and resolved 12 of the 21 `(scheme, mode)` cells to `mu = 2`, leaving **FOUR critical `4x4` cells** open in `[2, 3]` where ALL `16 × 65535` weight-1 subspaces `span(e_i, q)` were ALREADY exhausted with ZERO hits:
- **`f444` mode 3** (`[2, 3]*`),
- **`path47` mode 2** (`[2, 3]*`),
- **`atgl` mode 3** (`[2, 3]*`),
- **`c3` mode 1** (`[2, 3]*`).

If EVEN ONE of these four cells has **`mu_i(D) >= 3`**, then by `no_unrestricted_lift_R_plus_2` it **PROVES UNCONDITIONALLY that NO unrestricted local rank-49 mod-4 lift exists for that rank-47 binary `4x4` scheme** (i.e., it CANNOT even locally lift to Strassen's 49 over `Z/4Z`, let alone `Z`!)! Conversely, if any of those four cells has `mu_i = 2` via a non-weight-1 2-subspace `span(p_1, p_2)`, discovering that exact witness closes the cell completely!

### Two Tightly Coupled Pure-Algebra Objectives (Single Track — Finish Cleanly in One Shot!)

#### Objective 1 — Crack the Four Open `4x4` Cells (`f444 m3`, `path47 m2`, `atgl m3`, `c3 m1`) via Grassmannian Dual-Cover & Symmetry/Guided `mu = 2` Search!
1. **Grassmannian Dual-Cover Attack (Breaking the `7.15 × 10^8` `Gr(2, 16)` Wall!):**
   - For a mode-`i` 2-subspace `P ∈ Gr(2, 16)`, `b ∉ im J_D + P ⊗ F_2^{256}` IFF there exists `λ ∈ ker J_D^T` with `⟨λ, b⟩ = 1` such that `P ⊆ K_λ := ker(flatten_i(λ)^T)`.
   - Notice: a SINGLE dual annihilator `λ` whose flattening `flatten_i(λ)` (`16 × 256` over `F_2`) has rank `r` gives a subspace `K_λ ⊆ F_2^{16}` of codimension `r` (`dim = 16 - r`), which simultaneously kills **ALL `|Gr(2, 16-r)|` 2-subspaces contained in `K_λ`** (`25%` of all `Gr(2,16)` if `r=1`, `6.25%` if `r=2`, `1.56%` if `r=3`!)!
   - **Step 1A (Exact Dual-Flattening Spectrum Probe):** For EACH of the 4 open cells (`f444 m3`, `path47 m2`, `atgl m3`, `c3 m1`), probe the affine dual space `A_dual = {λ ∈ ker J_D^T : ⟨λ, b⟩ = 1}` (`dim = 1978`!):
     - Test FIRST whether `A_dual` contains ANY rank-1, rank-2, rank-3, or rank-4 flattening `λ`! (Notice: `rk flatten_i(λ) <= 1` means `λ = u ⊗ Q` in `ker J_D^T` with `⟨λ, b⟩ = 1`; for fixed `u`, check `λ ∈ ker J_D^T ∩ (u ⊗ F_2^{256})`! For `r = 2`, check if low-rank vectors in `A_dual` exist via randomized/structured RREF + alternating low-rank minimization in `A_dual`!).
     - Even better: check the **exact symmetry group** (permutation/transpose/sign-free automorphisms of `D` and `T`) of `f444`, `path47`, `atgl`, `c3`! How much does symmetry reduce `Gr(2, 16)`?
     - If a small finite family `{λ_1, ..., λ_M} ⊆ A_dual` covers `Gr(2, 16)` (or a symmetry-reduced set of orbit representatives!), verify the Grassmannian cover **EXACTLY** (and with a zero-shared-code verifier!), proving **`mu_i(D) >= 3`** and thus **IMPOSSIBILITY OF UNRESTRICTED LOCAL RANK-49 MOD-4 LIFTS!!**
   - **Step 1B (Adversarial Counter-Probe — Non-Weight-1 `mu = 2` Search!):** Simultaneously (Law 2 + Law 3!), don't assume `mu_i >= 3`! Search for a **weight-2 / weight-3 / general `span(p_1, p_2)`** `mu = 2` witness in all 4 open cells (`f444 m3`, `path47 m2`, `atgl m3`, `c3 m1`) using fast C++17 (`-O3 -Wall -Wextra -Werror`, all index math in `std::size_t`, capped `<= 120s` per run!):
     - Scan all `p_1` of Hamming weight `2` (`C(16,2) = 120` vectors, quotienting by `V(p_1)` + Gray-code `p_2` with fast 320-bit projection filter + exact retest, just like `opus56_v26` — `120` vectors is tiny if fast!).
     - Also run guided low-rank coset search directly in `b + im J_D` (e.g., sparse/low-rank basis elements or coordinate-descent minimizing `rk flatten_i(b + J_D X)`!).
     - **Either outcome is a decisive scientific win:**
       - Finding `mu = 2` witnesses closes open cells in the 21-cell table (and check if ALL 15 `4x4` cells collapse to `mu = 2`, proving `mu` CANNOT exclude `47 -> 49` for ANY of the five rank-47 schemes — a major false-bedrock theorem!).
       - Proving `mu >= 3` for even ONE cell via an exact Grassmannian cover / exhaustive proof rules out ALL unrestricted local `47 -> 49` mod-4 lifts for that scheme unconditionally!

#### Objective 2 — General Prime-`p` Unrestricted Local Mod-`p^2` Lift Theorem + Grassmannian Cover Theorem in `Init`-Only Lean 4.37.1!
Formalize cleanly in `lean/PrimeModP2Lifting/` (clean package name, ZERO internal IDs like `V28`/`OPUS56`, `Init`-only, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO Mathlib!):
1. **`prime_divisible_sum_rank_le` (General Prime `p` Shear-and-Peel Theorem!):**
   - For ANY prime `p` (`p >= 2` with prime divisibility property `p ∣ a * b -> p ∣ a ∨ p ∣ b`, or `Nat.Prime` defined cleanly in `Init`!) and ANY `n` integer rank-1 matrices `A_s W_s^T` whose sum equals `p * N` over `Z`, prove that **`N mod p` is a sum of at most `n` rank-1 matrices over `Z / p Z`**!
   - Proof sketch (pure elementary integer induction — ZERO rationals needed!):
     - If every entry of `A_n` is divisible by `p`, write `A_n = p A'` and peel off `A' W_n^T`.
     - Otherwise pick `i_0` with `¬ (p ∣ A_n(i_0))`. By Bézout's identity for prime `p`, there exist integers `u, v` with `u * A_n(i_0) + v * p = 1`. Shear `A_s <- A_s - u * A_s(i_0) * A_n` for `s < n`. Then at row `i_0`, `A_n(i_0) * (W_n + sum_{s<n} u * A_s(i_0) * W_s) ≡ 0 (mod p)`, so by primality of `p`, `W_n + sum u * A_s(i_0) * W_s = p W'`, and we peel off `A_n W'^T` and apply the induction hypothesis to `n - 1`!!
2. **`unrestricted_mod_p2_lift_bound` (General Prime-`p` Unrestricted Mod-`p^2` Tensor Lift Bound):**
   - Deduce cleanly that for ANY prime `p`, ANY base scheme `D ≡ T (mod p)` with parity/mod-`p` defect `b_p(D) = (D - T)/p (mod p)` and tangent map `J_D`, ANY unrestricted local mod-`p^2` lift `L = sum (u+p du)⊗(v+p dv)⊗(w+p dw) + sum_{s<=Delta} x_s ≡ T (mod p^2)` with `Delta` arbitrary integer rank-1 extra terms satisfies **`Delta >= max_i mu_{i,p}(D)`**!
   - Specialize cleanly to `p = 2` (recovering `opus56_v26` as a one-line corollary!) AND `p = 3` (mod-3 -> mod-9 ternary FMM lifting bound!).
3. **`grassmann_dual_cover_implies_mu_ge` (Exact Grassmannian Dual-Cover Soundness Theorem):**
   - Formalize cleanly that if a finite family `{λ_k}` in `ker J_D^T` satisfies `⟨λ_k, b⟩ ≠ 0 (mod p)` and every `(k-1)`-dimensional subspace `P ⊆ F_p^{d_i}` is contained in `ker(flatten_i(λ_j)^T)` for some `j`, then **`mu_{i,p}(D) >= k`** (hence NO unrestricted local rank-`(R + k - 1)` mod-`p^2` lift exists!)!
4. Verify EVERY Lean module with `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` (`RC=0`, `0` sorry, `#print axioms` at most `[propext, Classical.choice, Quot.sound]`).

### Deliverable Hygiene, `apros` Gate & Final Report
- Python R4 hygiene: ZERO bare `assert`s; verify all `.py` scripts pass under `-I -B`, `-I -O -B`, and `-I -B -W error` (zero ResourceWarnings!).
- C++ CodeQL hygiene: `-std=c++17 -O3 -Wall -Wextra -Werror`, ALL index/dimension/bit-position multiplications widened to `std::size_t` / `uint64_t` (ZERO `cpp/int-overflow` hazards!).
- Clean self-contained `deliverable/` (`README.md`, `lean/`, `src/`, `results/`, `reproduce.sh`, `SHA256SUMS`) with ZERO `/home/` paths, ZERO secrets, ZERO model/vendor/CLI names, ZERO internal IDs (`V24`/`V26`/`V28`/`OPUS56`/`LOCAL*`/`LPI-*`/`SOP-*`/`Track S*`).
- Pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0`!).
- Write comprehensive final report at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/OPUS56_V28_REPORT.md`
  with exact results on all 4 open `4x4` cells, dual-flattening spectrum & Grassmannian cover findings, General Prime-`p` Lean proof receipt, T1-T4 false-bedrock peel, honest Law-4 novelty tags (`N0`/`N1`/`N2`), and `SHA256SUMS` hash!

Resource constraints:
- `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`.
- Cap every heavy C++ search cleanly (`<= 120s`) so you finish well inside 1800s with zero orphaned processes!
