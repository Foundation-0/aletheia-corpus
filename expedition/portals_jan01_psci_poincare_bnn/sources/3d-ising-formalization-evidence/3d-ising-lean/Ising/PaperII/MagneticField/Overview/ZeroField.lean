import Ising.PaperII.Moments.Heights.Main
import Ising.PaperII.Moments.Recovery.Main
import Ising.PaperII.Moments.Thermodynamics.Main

/-!
# Stage ExAQ (capstone): the three zero-field theorems, one statement each

`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"), section 3.3 (tex 515-686). Each of the three theorems of
that section is stated here ONCE, with all its clauses, in the order of the paper:

* `exAQ_ons_height`: the polynomial-height statement ons:height (tex 563-573, inventory J36);
  its clauses (a), (b) are proved in stage ExAE and (c), (d), (e) in stage ExAF;
* `exAQ_ons_integral_theorem`: the generalized Onsager-type integral representation
  ons:integral-theorem (tex 592-614, inventory J39), proved in stage ExAG;
* `exAQ_ons_global_theorem`: the uniform arithmetic reconstruction ons:global-theorem
  (tex 619-635, inventory J41), proved in stage ExAG.

Dictionary (all objects are those of the earlier stages; nothing is defined here):

* `K` is the coupling `J/(k_B T)`, `y = e^{-4K} = exAE_y K`, `d(K) = (1 - y)/4 = exAE_d K`
  (ons:temperature);
* `ψ₃(K) = isoPressure K`, the pressure of the library (limit over free-boundary boxes; it is
  the cube limit `p₃(K, K, K)` of (bulk:physical-pressure), see `exAQ_consistency`);
* `q_m = exAE_q m`, `C_n = exAE_C n`, `B_n = exAE_B n` in `ℤ[y]`; that `exAE_q m` is the
  polynomial obtained by stabilisation on tori and by the rooted ball formula is
  `exAH_main_J33`, `exAH_main_J34`;
* `b_{n,k} = exAF_b n k`, `bal_m(r) = exAA_bal m r`, `A_iso = exAF_Aiso`,
  `𝒦(K, u) = exAG_kernel K u`;
* `M_n(K) = exAE_M n K`, the moments of the thermodynamic measure `ν_K = exAG_nu K` (the weak
  limit of the folded zero measures of the tori, `exAH_main_J43`);
* `m_+(K) = spontaneousMagnetization K`, the right derivative of the pressure in the field at
  zero field.

The identifications with the constructions of the paper are collected in `exAQ_objects`.
Indices `n ≥ 1` of series are written `n + 1`, and `0 ≤ k ≤ 2n` is `Finset.range (2 * n + 1)`.
Nothing is evaluated at a numeral; every statement is universally quantified.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- **The polynomial-height statement ons:height** (tex 563-573, inventory J36), all clauses.
For every `n ≥ 1`:

* **(a)** "`(1 - y)^n` divides `C_n(y)` in `ℤ[y]`";
* **(b)** (ons:Bn-def) "`B_n(y) = C_n(y)/(1 - y)^n ∈ ℤ[y]`, `deg B_n ≤ 2n`":
  `C_n = (1 - y)^n B_n` with the integer polynomial `B_n = exAE_B n`;
* **(c)** (ons:height-bound) `|[y^k] B_n| < 2^{8n} ≤ 2^{9n-1}` (the paper: `0 ≤ k ≤ 2n`; it
  holds for every `k`, the coefficients beyond the degree being zero);
* **(d)** "`B_n` is recovered exactly by (ons:residues)-(ons:recovery)": with the residues
  `b_{n,k} = [y^k] B_n mod 2^{9n}`, the balanced residue `bal_{2^{9n}}(r)` of ANY integer
  representative `r` of `b_{n,k}` is `[y^k] B_n`, and
  `B_n(y) = Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`;
* **(e)** "the residues can be computed directly modulo `2^{9n}` by the rooted recursion
  (ons:local-moment)": for every finite set `V` of sites containing the graph-distance ball of
  radius `n - 1` about the origin, the explicit scheme of stage ExAF (the rooted quotient
  `-[t^m] Q_{V,o}/Q_V` over `ℤ/2^{9n}`, then (ons:moment-poly), then the truncated
  `(1 - y)^{-n}`; `exAF_schemeQ`, `exAF_schemeC`, `exAF_schemeB`, unfolded in
  `exAF_main_J104`) outputs `q_m mod 2^{9n}` for `1 ≤ m ≤ n`, `C_n mod 2^{9n}`, every residue
  `b_{n,k}`, `0 ≤ k ≤ 2n`, and hence, after the balanced-residue operation, `[y^k] B_n`.

Clauses (a), (b) are `exAE_main_J36`; clauses (c), (d), (e) are `exAF_main_J36`,
`exAF_main_J104`. -/
theorem exAQ_ons_height (n : ℕ) (hn : 1 ≤ n) :
    (1 - X : ℤ[X]) ^ n ∣ exAE_C n ∧
    (exAE_C n = (1 - X) ^ n * exAE_B n ∧ (exAE_B n).natDegree ≤ 2 * n) ∧
    (∀ k : ℕ, |(exAE_B n).coeff k| < 2 ^ (8 * n) ∧ (2 : ℤ) ^ (8 * n) ≤ 2 ^ (9 * n - 1)) ∧
    ((∀ k : ℕ, exAF_b n k = (((exAE_B n).coeff k : ℤ) : ZMod (2 ^ (9 * n)))) ∧
      (∀ (k : ℕ) (r : ℤ), (r : ZMod (2 ^ (9 * n))) = exAF_b n k →
        exAA_bal (2 ^ (9 * n)) r = (exAE_B n).coeff k) ∧
      exAE_B n = ∑ k ∈ Finset.range (2 * n + 1),
        C (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ)) * X ^ k) ∧
    ∀ V : Finset Site, exAH_ball 0 (n - 1) ⊆ V →
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        exAF_schemeQ n V m = (exAE_q m).map (Int.castRingHom (ZMod (2 ^ (9 * n))))) ∧
      exAF_schemeC n V = (exAE_C n).map (Int.castRingHom (ZMod (2 ^ (9 * n)))) ∧
      (∀ k : ℕ, k ≤ 2 * n → exAF_schemeB n V k = exAF_b n k) ∧
      ∀ k : ℕ, k ≤ 2 * n →
        exAA_bal (2 ^ (9 * n)) ((exAF_schemeB n V k).val : ℤ) = (exAE_B n).coeff k := by
  obtain ⟨ha, hb⟩ := exAE_main_J36 n hn
  obtain ⟨hc, hd, he⟩ := exAF_main_J36 n hn
  refine ⟨ha, hb, hc, ⟨fun k ↦ rfl, hd.1, hd.2⟩, fun V hV ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := he V hV
  exact ⟨h1, h2, h3, (exAF_main_J104 n hn V hV).1.2.2.2.2⟩

/-- **The generalized Onsager-type integral representation ons:integral-theorem** (tex
592-614, inventory J39), all clauses. For every `K ≥ 0`, with `y = e^{-4K}`,
`d(K) = (1 - y)/4`, `ψ₃(K) = isoPressure K`:

* **(0)** the objects of the statement: for `0 ≤ x < 1` the series (ons:arithmetic-kernel)
  converges at `(y, d(K) x)`, with sum `A_iso(y, d(K) x)`; and `𝒦(K, u)` is given by
  (ons:regularized-kernel), `𝒦(K, u) = (2u/(1 - u²)) A_iso(y, d(K)(1 - u²))`;
* **(a)** (ons:integral)
  `ψ₃(K) = 3K + log 2 - ∫_0^1 A_iso(e^{-4K}, (1 - e^{-4K}) x/4) dx/x`: the integrand is
  integrable on `(0, 1)`, and the integral is also the improper integral `lim_{b ↑ 1} ∫_0^b`
  (tex 680: "the integral at `x = 1` is understood as an improper integral");
* **(b)** (ons:regularized) `ψ₃(K) = 3K + log 2 - ∫_0^1 𝒦(K, u) du`, with `𝒦(K, ·)`
  integrable on `(0, 1)`;
* **(c)** "the kernel extends continuously to the two endpoints for each fixed `K`": a
  function continuous on `[0, 1]` agrees with `𝒦(K, ·)` on `(0, 1)`; its value at `0` is
  `m_+(K)` and its value at `1` is `M_1(K)` (tex 685);
* **(d)** (ons:kernel-bound) `0 ≤ 𝒦(K, u) ≤ 1/(1 + u) ≤ 1` for `0 < u < 1`;
* **(e)** (ons:magnetization) "`𝒦(K, 0) = m_+(K)`", the spontaneous magnetization per spin:
  `𝒦(K, u) → m_+(K)` as `u ↓ 0` (and the value at `0` of the continuous extension, clause (c)).

The values `exAG_kernel K 0`, `exAG_kernel K 1` of the formula themselves are not used (at
`u = 1` the formula divides by zero). Proved in stage ExAG: `exAG_integral_theorem`,
`exAG_resolvent`. -/
theorem exAQ_ons_integral_theorem (K : ℝ) (hK : 0 ≤ K) :
    ((∀ x : ℝ, 0 ≤ x → x < 1 →
        HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
          (exAF_Aiso (exAE_y K) (exAE_d K * x))) ∧
      ∀ u : ℝ, exAG_kernel K u =
        2 * u / (1 - u ^ 2) * exAF_Aiso (exAE_y K) (exAE_d K * (1 - u ^ 2))) ∧
    (IntegrableOn (fun x ↦ exAF_Aiso (exAE_y K) (exAE_d K * x) / x) (Set.Ioo 0 1) ∧
      isoPressure K = 3 * K + Real.log 2 -
        ∫ x in Set.Ioo 0 1, exAF_Aiso (exAE_y K) (exAE_d K * x) / x ∧
      Tendsto (fun b ↦ ∫ x in (0 : ℝ)..b, exAF_Aiso (exAE_y K) (exAE_d K * x) / x)
        (𝓝[<] 1) (𝓝 (3 * K + Real.log 2 - isoPressure K))) ∧
    (IntegrableOn (exAG_kernel K) (Set.Ioo 0 1) ∧
      isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u) ∧
    (∃ Kc : ℝ → ℝ, ContinuousOn Kc (Set.Icc 0 1) ∧
      Set.EqOn Kc (exAG_kernel K) (Set.Ioo 0 1) ∧
      Kc 0 = spontaneousMagnetization K ∧ Kc 1 = exAE_M 1 K) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ exAG_kernel K u ∧ exAG_kernel K u ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1) ∧
    Tendsto (exAG_kernel K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := exAG_integral_theorem K hK
  exact ⟨⟨fun x hx0 hx1 ↦ (exAG_resolvent K hK x hx0 hx1).1, fun _ ↦ rfl⟩, ⟨h1, h2, h3⟩,
    ⟨h4, h5⟩, h7, h6, h8⟩

/-- **The uniform arithmetic reconstruction ons:global-theorem** (tex 619-635, inventory
J41), all clauses.

* **(a)** "the generalized Onsager-type integral is equivalent to (ons:series)": for every
  `K ≥ 0`, `ψ₃(K) = 3K + log 2 - Σ_{n ≥ 1} (d(K)^n/n) Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`
  as a convergent series, and the integral of (ons:integral) equals the sum of this series;
* **(b)** (ons:moment-bound) the moments `M_n(K) = ∫ λ^n dν_K(λ) = 2 d(K)^n B_n(y)` of the
  thermodynamic measure satisfy `0 ≤ M_n(K) ≤ min(1, √(π/n))` for `n ≥ 1`, `K ≥ 0`;
* **(c)** (ons:tail) for every `N ≥ 1`, `sup_{K ≥ 0} |ψ_{3,N}(K) - ψ₃(K)| ≤ √(π/N)`, where
  `ψ_{3,N}` is (ons:series) truncated at `n = N`: the bound holds for every `K ≥ 0`.

Proved in stage ExAG: `exAG_global_theorem`, `exAG_nu_moment`, `exAG_M_eq`. -/
theorem exAQ_ons_global_theorem :
    (∀ K : ℝ, 0 ≤ K → HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
        (3 * K + Real.log 2 - isoPressure K)) ∧
    (∀ K : ℝ, 0 ≤ K → ∫ x in Set.Ioo 0 1, exAF_Aiso (exAE_y K) (exAE_d K * x) / x =
        ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
      ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K ∧
      exAE_M n K = 2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n) ∧
      0 ≤ exAE_M n K ∧ exAE_M n K ≤ min 1 (Real.sqrt (Real.pi / n))) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ K : ℝ, 0 ≤ K →
      |(3 * K + Real.log 2 - ∑ n ∈ Finset.range N, exAE_d K ^ (n + 1) / (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) -
        isoPressure K| ≤ Real.sqrt (Real.pi / N)) := by
  obtain ⟨h1, h2, h3, h4⟩ := exAG_global_theorem
  exact ⟨h1, h2, fun K hK n hn ↦ ⟨exAG_nu_moment K hK n, exAG_M_eq K n hn, h3 K hK n hn⟩, h4⟩

end Ising3D
