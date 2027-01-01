import Ising.Shared.Theta.Growth.MonomialIndependence
import Ising.Shared.Theta.Growth.TransportCoefficients
import Ising.Shared.Theta.CharacteristicTwo.Bridge
import Ising.Shared.Theta.CharacteristicTwo.BridgeProof

/-!
# Stage C5 of Theorem 6.4: superquadratic growth and transport

The growth theorem (Theorem 6.4 of the article) in the coordinate `y`
(`artIndep_superquadratic_U`) and the transport `U → f → 𝔍 → Ḡ` of weighted spans
(`artIndep_weight_transport`). `artTower_WeightSpan` is a copy of the skeleton definition
`artIndepWeightSpan` (`ArtIndepDefs.lean`); with it, these two statements give the growth
statement `artIndep_growthStatement` of the conditional Theorem 1.3 (`ArtTowerGrowth.lean`).

* Weighted spans: monotone in the weight, weights add under products (`artTowerC5_mul_mem`), and
  finite dimensional when `a_0(f) = 1` (`artTowerC5_finiteDimensional`; otherwise `finrank` would
  be the junk value `0`). `S_j = [y(1+y)]^j a_j(U) ∈ 𝒲_U(3j)` (`artTowerC5_S_mem`).
* Growth: for `N = 2ⁿ = 8d` let `Z = S_j` with `deg N(Z) > (4d+3) j N` (`artIndep_high_pole`),
  `Q` its minimal polynomial over `F₂[y]` (`Z` is integral, `artIndep_S_integral`), `e = deg Q`,
  `h = deg Q(0)`; then `h > e (4d+3) j` (`artTowerC5_norm_degree`). For `D = 2^{n+h} ≥ h` pick
  `≥ D/e` of the `S_k`, `k < D`, independent over `F₂(y, Z)` (`artTowerC5_select`); with
  `A = ⌊D/(3j)⌋ + 1`, the `h A D/e` products `yⁱ Zᵃ S_k`, `i < h`, `a < A`, are independent over
  `F₂` (`artTowerC5_product_indep`) and lie in `𝒲_U(5D)`. So
  `dim 𝒲_U(5D) ≥ D² (4d+3)/3 > C (5D+1)²` once `d > 27 C`.
* Transport: `x ↦ (1+y)^N Φ(x)` maps `𝒲_U(N)` injectively into `𝒲_𝔍(4N)`, as
  `Φ(a_j(U)) ∈ 𝒲_𝔍(3j)` (`artTowerC5_PhiL_jet_mem`, via `artTowerC5_PhiL_coeff`), and Frobenius
  `x ↦ x⁴` maps `𝒲_𝔍(4N)` injectively into `𝒲_{𝔍⁴}(16N)` (`a_j(𝔍)⁴ = a_{4j}(𝔍⁴)`), where
  `Ḡ = 𝔍⁴` (`modTwo_bridge_z`).
-/

open PowerSeries

namespace Ising3D

/-- The weighted polynomial span `𝒲_f(N) ⊆ F₂⸨z⸩`: the `F₂`-span of the monomials
`z^k Π_j a_j(f)^{e_j}` of weight `k + Σ_j j e_j ≤ N`, `a_j(f) = ∂^{[j]} f / f` (Section 6;
copy of the skeleton definition `artIndepWeightSpan`). -/
noncomputable def artTower_WeightSpan (f : (ZMod 2)⟦X⟧) (N : ℕ) :
    Submodule (ZMod 2) (LaurentSeries (ZMod 2)) :=
  Submodule.span (ZMod 2) {w | ∃ (k : ℕ) (e : ℕ →₀ ℕ), k + e.sum (fun j m ↦ j * m) ≤ N ∧
    w = ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k * e.prod (fun j m ↦ modTwoJet f j ^ m)}

/-! ## The weighted spans: generators, monotonicity, products -/

/-- The monomials of weight at most `N` lie in `𝒲_f(N)`. -/
theorem artTowerC5_gen_mem (f : (ZMod 2)⟦X⟧) {N k : ℕ} (e : ℕ →₀ ℕ)
    (h : k + e.sum (fun j m ↦ j * m) ≤ N) :
    ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k * e.prod (fun j m ↦ modTwoJet f j ^ m) ∈
      artTower_WeightSpan f N :=
  Submodule.subset_span ⟨k, e, h, rfl⟩

/-- `𝒲_f(M) ⊆ 𝒲_f(N)` for `M ≤ N`. -/
theorem artTowerC5_mono (f : (ZMod 2)⟦X⟧) {M N : ℕ} (h : M ≤ N) :
    artTower_WeightSpan f M ≤ artTower_WeightSpan f N :=
  Submodule.span_mono fun _ ⟨k, e, hk, hw⟩ ↦ ⟨k, e, hk.trans h, hw⟩

/-- Weights add under multiplication: `𝒲_f(M) 𝒲_f(N) ⊆ 𝒲_f(M + N)`. -/
theorem artTowerC5_mul_mem (f : (ZMod 2)⟦X⟧) {M N : ℕ} {x x' : LaurentSeries (ZMod 2)}
    (hx : x ∈ artTower_WeightSpan f M) (hx' : x' ∈ artTower_WeightSpan f N) :
    x * x' ∈ artTower_WeightSpan f (M + N) := by
  have hgen : ∀ w, (∃ (k : ℕ) (e : ℕ →₀ ℕ), k + e.sum (fun j m ↦ j * m) ≤ M ∧
      w = ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k *
        e.prod (fun j m ↦ modTwoJet f j ^ m)) → ∀ w', (∃ (k : ℕ) (e : ℕ →₀ ℕ),
          k + e.sum (fun j m ↦ j * m) ≤ N ∧ w' = ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k *
            e.prod (fun j m ↦ modTwoJet f j ^ m)) → w * w' ∈ artTower_WeightSpan f (M + N) := by
    rintro _ ⟨k, e, hk, rfl⟩ _ ⟨k', e', hk', rfl⟩
    refine Submodule.subset_span ⟨k + k', e + e', ?_, ?_⟩
    · rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
      omega
    · rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), pow_add]
      ring
  have h2 : ∀ w, (∃ (k : ℕ) (e : ℕ →₀ ℕ), k + e.sum (fun j m ↦ j * m) ≤ M ∧
      w = ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k *
        e.prod (fun j m ↦ modTwoJet f j ^ m)) →
          w * x' ∈ artTower_WeightSpan f (M + N) := by
    intro w hw
    induction hx' using Submodule.span_induction with
    | mem y hy => exact hgen w hw y hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  induction hx using Submodule.span_induction with
  | mem y hy => exact h2 y hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- `1 ∈ 𝒲_f(0)`. -/
theorem artTowerC5_one_mem (f : (ZMod 2)⟦X⟧) : (1 : LaurentSeries (ZMod 2)) ∈
    artTower_WeightSpan f 0 := by
  have h := artTowerC5_gen_mem f (N := 0) (k := 0) 0 (by simp)
  rwa [pow_zero, Finsupp.prod_zero_index, mul_one] at h

/-- `z ∈ 𝒲_f(1)`. -/
theorem artTowerC5_X_mem (f : (ZMod 2)⟦X⟧) : ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∈
    artTower_WeightSpan f 1 := by
  have h := artTowerC5_gen_mem f (N := 1) (k := 1) 0 (by simp)
  rwa [pow_one, Finsupp.prod_zero_index, mul_one] at h

/-- `a_j(f) ∈ 𝒲_f(j)`. -/
theorem artTowerC5_jet_mem (f : (ZMod 2)⟦X⟧) (j : ℕ) : modTwoJet f j ∈ artTower_WeightSpan f j := by
  have h := artTowerC5_gen_mem f (N := j) (k := 0) (Finsupp.single j 1)
    (by rw [Finsupp.sum_single_index (by simp)]; simp)
  rwa [pow_zero, one_mul, Finsupp.prod_single_index (by simp), pow_one] at h

/-- `1 + z ∈ 𝒲_f(1)`. -/
theorem artTowerC5_one_add_X_mem (f : (ZMod 2)⟦X⟧) :
    1 + ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∈ artTower_WeightSpan f 1 :=
  add_mem (artTowerC5_mono f zero_le_one (artTowerC5_one_mem f)) (artTowerC5_X_mem f)

/-- Powers: `x ∈ 𝒲_f(M)` gives `x^k ∈ 𝒲_f(kM)`. -/
theorem artTowerC5_pow_mem (f : (ZMod 2)⟦X⟧) {M : ℕ} {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ artTower_WeightSpan f M) (k : ℕ) : x ^ k ∈ artTower_WeightSpan f (k * M) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact artTowerC5_one_mem f
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact artTowerC5_mul_mem f ih hx

/-- Finite products: `x_i ∈ 𝒲_f(w_i)` gives `Π x_i ∈ 𝒲_f(Σ w_i)`. -/
theorem artTowerC5_prod_mem (f : (ZMod 2)⟦X⟧) {ι : Type*} (s : Finset ι)
    (x : ι → LaurentSeries (ZMod 2)) (w : ι → ℕ)
    (hx : ∀ i ∈ s, x i ∈ artTower_WeightSpan f (w i)) :
    ∏ i ∈ s, x i ∈ artTower_WeightSpan f (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact artTowerC5_one_mem f
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact artTowerC5_mul_mem f (hx i (Finset.mem_insert_self i s))
      (ih fun i' hi' ↦ hx i' (Finset.mem_insert_of_mem hi'))

/-- `j e_j ≤ Σ_i i e_i` for a single index. -/
theorem artTowerC5_le_sum (e : ℕ →₀ ℕ) (j : ℕ) : j * e j ≤ e.sum (fun i m ↦ i * m) := by
  by_cases hj : j ∈ e.support
  · exact Finset.single_le_sum (f := fun i ↦ i * e i) (fun _ _ ↦ Nat.zero_le _) hj
  · rw [Finsupp.notMem_support_iff.mp hj, mul_zero]
    exact Nat.zero_le _

/-- **Finite dimensionality.** If `a_0(f) = 1` (e.g. `f` a unit), `𝒲_f(N)` is spanned by the
finitely many monomials `z^k Π_{1 ≤ j ≤ N} a_j(f)^{e_j}`, `k, e_j ≤ N`. -/
theorem artTowerC5_finiteDimensional (f : (ZMod 2)⟦X⟧) (hf : modTwoJet f 0 = 1) (N : ℕ) :
    FiniteDimensional (ZMod 2) (artTower_WeightSpan f N) := by
  let F : Fin (N + 1) × (Fin (N + 1) → Fin (N + 1)) → LaurentSeries (ZMod 2) :=
    fun p ↦ ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ (p.1 : ℕ) *
      ∏ j : Fin (N + 1), modTwoJet f j ^ (p.2 j : ℕ)
  have hsub : {w | ∃ (k : ℕ) (e : ℕ →₀ ℕ), k + e.sum (fun j m ↦ j * m) ≤ N ∧
      w = ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k *
        e.prod (fun j m ↦ modTwoJet f j ^ m)} ⊆ Set.range F := by
    rintro _ ⟨k, e, hk, rfl⟩
    have hej : ∀ j, j ≠ 0 → e j ≤ N := fun j hj ↦
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj))
        ((artTowerC5_le_sum e j).trans (le_trans (Nat.le_add_left _ _) hk))
    have hsupp : e.support ⊆ Finset.range (N + 1) := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hjN
      have h1 := artTowerC5_le_sum e j
      have h2 : 1 ≤ e j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      have : j ≤ j * e j := Nat.le_mul_of_pos_right _ h2
      omega
    refine ⟨(⟨k, by omega⟩, fun j ↦ ⟨if (j : ℕ) = 0 then 0 else e j, by
      split_ifs with h0
      · omega
      · exact Nat.lt_succ_of_le (hej j h0)⟩), ?_⟩
    simp only [F]
    congr 1
    rw [Finsupp.prod_of_support_subset e hsupp _ (fun _ _ ↦ pow_zero _),
      ← Fin.prod_univ_eq_prod_range (fun j ↦ modTwoJet f j ^ e j) (N + 1)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with h0
    · rw [h0, hf, one_pow, one_pow]
    · rfl
  exact FiniteDimensional.span_of_finite (ZMod 2) ((Set.finite_range F).subset hsub)

/-- `a_0(f) = 1` for a unit `f`. -/
theorem artTowerC5_jet_zero {f : (ZMod 2)⟦X⟧} (hf : constantCoeff f ≠ 0) : modTwoJet f 0 = 1 := by
  rw [modTwoJet, hasseObsDeriv_zero]
  exact div_self (modTwoGauge_coe_ne_zero hf)

/-- `U(0) = 1`. -/
theorem artTowerC5_Uy_constantCoeff : constantCoeff artTower_Uy = 1 := by
  rw [artTower_Uy, modTwoGauge_comp_constantCoeff _ _ artTower_Phi_constantCoeff, map_pow,
    modTwoGauge_Jz_constantCoeff, one_pow]

/-- `S_j = [z(1+z)]^j a_j(U) ∈ 𝒲_U(3j)`. -/
theorem artTowerC5_S_mem (j : ℕ) : artTower_S j ∈ artTower_WeightSpan artTower_Uy (3 * j) := by
  have hc : ((X * (1 + X) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) =
      ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) *
        (1 + ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2))) := by
    rw [map_mul, map_add, map_one]
  have h1 := artTowerC5_pow_mem artTower_Uy (artTowerC5_mul_mem artTower_Uy
    (artTowerC5_X_mem artTower_Uy) (artTowerC5_one_add_X_mem artTower_Uy)) j
  have h2 := artTowerC5_mul_mem artTower_Uy h1 (artTowerC5_jet_mem artTower_Uy j)
  rw [artTower_S, hc]
  exact artTowerC5_mono artTower_Uy (by omega) h2

/-! ## Theorem 6.4 in `y` -/

/-- The arithmetic of the count: with `h > e (4d + 3) j`, `D ≤ e c`, `D < 3 j A` and
`4d + 3 > 108 C`, `C (5D + 1)² < h A c`. -/
theorem artTowerC5_arith {C d j e h D A c : ℕ} (hd : 27 * C < d) (hkey : e * ((4 * d + 3) * j) < h)
    (hcard : D ≤ e * c) (hA : D < 3 * j * A) (hD : 1 ≤ D) : C * (5 * D + 1) ^ 2 < h * A * c := by
  have h1 : e * ((4 * d + 3) * j) * A * c ≤ h * A * c :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkey.le)
  have h2 : D * ((4 * d + 3) * (j * A)) ≤ e * ((4 * d + 3) * j) * A * c := by
    calc D * ((4 * d + 3) * (j * A)) ≤ (e * c) * ((4 * d + 3) * (j * A)) :=
          Nat.mul_le_mul_right _ hcard
      _ = e * ((4 * d + 3) * j) * A * c := by ring
  have h3 : D * (4 * d + 3) * (D + 1) ≤ 3 * (D * ((4 * d + 3) * (j * A))) := by
    have : D + 1 ≤ 3 * (j * A) := by rw [← mul_assoc]; exact hA
    calc D * (4 * d + 3) * (D + 1) ≤ D * (4 * d + 3) * (3 * (j * A)) :=
          Nat.mul_le_mul_left _ this
      _ = 3 * (D * ((4 * d + 3) * (j * A))) := by ring
  have h4 : 3 * (C * (5 * D + 1) ^ 2) < D * (4 * d + 3) * (D + 1) := by
    have h5 : (5 * D + 1) ^ 2 ≤ 36 * (D * (D + 1)) := by nlinarith
    have h6 : 108 * C + 7 ≤ 4 * d + 3 := by omega
    have h7 : 0 < D * (D + 1) := by positivity
    calc 3 * (C * (5 * D + 1) ^ 2) ≤ 3 * (C * (36 * (D * (D + 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
      _ < (108 * C + 7) * (D * (D + 1)) := by nlinarith
      _ ≤ (4 * d + 3) * (D * (D + 1)) := Nat.mul_le_mul_right _ h6
      _ = D * (4 * d + 3) * (D + 1) := by ring
  omega

/-- **Stage C5 (Theorem 6.4 in `y`).** `dim_{F₂} 𝒲_U(N) / N²` is unbounded. -/
theorem artIndep_superquadratic_U :
    ∀ C : ℕ, ∃ N : ℕ,
      C * (N + 1) ^ 2 < Module.finrank (ZMod 2) (artTower_WeightSpan artTower_Uy N) := by
  intro C
  -- the level `N = 2ⁿ = 8d` and the high-pole jet `Z = S_j`
  obtain ⟨n, hn⟩ : ∃ n, n = 27 * C + 5 := ⟨_, rfl⟩
  obtain ⟨j, hj1, hjn, hP⟩ := artIndep_high_pole n (by omega)
  have hS : artTower_S j ∈ artTower_Ly n := (artIndep_S_basis n).2.1 j hjn
  have hP' := hP hS
  obtain ⟨Q₀, hQ₀m, hQ₀⟩ := artIndep_S_integral j
  have hint : IsIntegral (Polynomial (ZMod 2)) (artTower_S j) :=
    ⟨Q₀, hQ₀m, by rwa [← IsScalarTower.algebraMap_eq] at hQ₀⟩
  have hSj : artTower_S j ≠ 0 := by
    have h := (artIndep_S_basis n).2.2.ne_zero ⟨j, hjn⟩
    exact h
  have hx0 : (⟨artTower_S j, hS⟩ : artTower_Ly n) ≠ 0 := by
    intro h0
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero] at h0
    exact hSj h0
  obtain ⟨hc0, hdeg⟩ := artTowerC5_norm_degree n ⟨artTower_S j, hS⟩ hint hx0
  set Q := minpoly (Polynomial (ZMod 2)) (artTower_S j) with hQ
  -- `h = deg Q(0) > e (4d + 3) j`
  have hkey : Q.natDegree * ((4 * 2 ^ (n - 3) + 3) * j) < (Q.coeff 0).natDegree := by
    have he : (0 : ℤ) < Q.natDegree := by exact_mod_cast minpoly.natDegree_pos hint
    have h1 := mul_lt_mul_of_pos_left hP' he
    change (Q.natDegree : ℤ) * _ < (Q.natDegree : ℤ) *
      (Algebra.norm (RatFunc (ZMod 2)) (⟨artTower_S j, hS⟩ : artTower_Ly n)).intDegree at h1
    rw [hdeg] at h1
    have h2 : Q.natDegree * ((4 * 2 ^ (n - 3) + 3) * j) * 2 ^ n <
        (Q.coeff 0).natDegree * 2 ^ n := by
      have : ((Q.natDegree * ((4 * 2 ^ (n - 3) + 3) * j) * 2 ^ n : ℕ) : ℤ) <
          (((Q.coeff 0).natDegree * 2 ^ n : ℕ) : ℤ) := by
        push_cast at h1 ⊢
        linarith
      exact_mod_cast this
    exact Nat.lt_of_mul_lt_mul_right h2
  -- the dyadic level `D = 2^m ≥ max(2ⁿ, h)` and a relative basis
  set h := (Q.coeff 0).natDegree with hh
  set m := n + h with hm
  set D := 2 ^ m with hD
  obtain ⟨κ, hκ, a, hli, hcard⟩ := artTowerC5_select hint m
  have hhD : h ≤ D := by
    have := Nat.lt_two_pow_self (n := h)
    have : 2 ^ h ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
    omega
  set A := D / (3 * j) + 1 with hA
  have hind := artTowerC5_product_indep hint hc0 A (fun l ↦ artTower_S (a l)) hli
  refine ⟨5 * D, ?_⟩
  -- the products lie in `𝒲_U(5D)`
  have hmem : ∀ p : (Fin h × Fin A) × κ, ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^
      (p.1.1 : ℕ) * artTower_S j ^ (p.1.2 : ℕ) * artTower_S (a p.2) ∈
        artTower_WeightSpan artTower_Uy (5 * D) := by
    rintro ⟨⟨i, b⟩, l⟩
    have h1 := artTowerC5_mul_mem artTower_Uy (artTowerC5_mul_mem artTower_Uy
      (artTowerC5_pow_mem artTower_Uy (artTowerC5_X_mem artTower_Uy) i)
      (artTowerC5_pow_mem artTower_Uy (artTowerC5_S_mem j) b)) (artTowerC5_S_mem (a l))
    refine artTowerC5_mono artTower_Uy ?_ h1
    have hi : (i : ℕ) < h := i.2
    have hb : (b : ℕ) * (3 * j) ≤ D := by
      have : (b : ℕ) ≤ D / (3 * j) := Nat.lt_succ_iff.mp b.2
      exact (Nat.mul_le_mul_right _ this).trans (Nat.div_mul_le_self _ _)
    have hl : ((a l : Fin (2 ^ m)) : ℕ) < D := (a l).2
    omega
  have hfd := artTowerC5_finiteDimensional artTower_Uy
    (artTowerC5_jet_zero (by rw [artTowerC5_Uy_constantCoeff]; exact one_ne_zero)) (5 * D)
  have hle := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem))
  rw [finrank_span_eq_card hind, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hle
  refine lt_of_lt_of_le ?_ hle
  have hd : 27 * C < 2 ^ (n - 3) := by
    have := Nat.lt_two_pow_self (n := n - 3)
    omega
  refine artTowerC5_arith hd hkey hcard ?_ Nat.one_le_two_pow
  rw [hA]
  exact Nat.lt_mul_div_succ D (by omega)

/-! ## The transport `U → 𝔍 → Ḡ` -/

/-- Graded series: if `[tⁱ]F, [tⁱ]G ∈ 𝒲_f(i)` for all `i`, then `[tⁿ](F G) ∈ 𝒲_f(n)`. -/
theorem artTowerC5_coeff_mul_mem (f : (ZMod 2)⟦X⟧) {F G : PowerSeries (LaurentSeries (ZMod 2))}
    (hF : ∀ i, coeff i F ∈ artTower_WeightSpan f i)
    (hG : ∀ i, coeff i G ∈ artTower_WeightSpan f i) (n : ℕ) :
    coeff n (F * G) ∈ artTower_WeightSpan f n := by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  exact artTowerC5_mul_mem f (hF p.1) (hG p.2)

/-- Graded series are closed under powers. -/
theorem artTowerC5_coeff_pow_mem (f : (ZMod 2)⟦X⟧) {F : PowerSeries (LaurentSeries (ZMod 2))}
    (hF : ∀ i, coeff i F ∈ artTower_WeightSpan f i) (k n : ℕ) :
    coeff n (F ^ k) ∈ artTower_WeightSpan f n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs with h
    · subst h
      exact artTowerC5_one_mem f
    · exact zero_mem _
  | succ k ih =>
    rw [pow_succ]
    exact artTowerC5_coeff_mul_mem f ih hF n

/-- `a_k(𝔍⁷) ∈ 𝒲_𝔍(k)` (Leibniz: `ν(𝔍⁷) = ν(𝔍)⁷`). -/
theorem artTowerC5_jet7_mem (k : ℕ) :
    modTwoJet (modTwoJz ^ 7) k ∈ artTower_WeightSpan modTwoJz k := by
  have hν7 : modTwoNormTaylor (modTwoJz ^ 7) = modTwoNormTaylor modTwoJz ^ 7 :=
    modTwoGauge_normTaylor_pow _ (by rw [modTwoGauge_Jz_constantCoeff]; exact one_ne_zero) 7
  have h := artTowerC5_coeff_pow_mem modTwoJz (F := modTwoNormTaylor modTwoJz)
    (fun i ↦ by rw [modTwoNormTaylor, coeff_mk]; exact artTowerC5_jet_mem _ i) 7 k
  rwa [← hν7, modTwoNormTaylor, coeff_mk] at h

/-- `1 + y ∈ 𝒲_f(1)`, with `y = single 1 1`. -/
theorem artTowerC5_one_add_single_mem (f : (ZMod 2)⟦X⟧) :
    1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) ∈ artTower_WeightSpan f 1 := by
  rw [← HahnSeries.ofPowerSeries_X]
  exact artTowerC5_one_add_X_mem f

/-- **Transport of jets**: `Φ(a_j(U)) = Σ_{k ≤ j} c_{jk} (1 + y)^{j+k} a_k(𝔍⁷) ∈ 𝒲_𝔍(3j)`. -/
theorem artTowerC5_PhiL_jet_mem (j : ℕ) :
    artTower_PhiL (modTwoJet artTower_Uy j) ∈ artTower_WeightSpan modTwoJz (3 * j) := by
  have h := artTower_jet_comp (modTwoJz ^ 7) j
  change modTwoJet artTower_Uy j = _ at h
  rw [h, map_sum]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨c, hc⟩ := artTowerC5_PhiL_coeff j k
  rw [map_mul, hc, artTower_PhiL_invol, mul_assoc, ← nsmul_eq_mul]
  have h1 := artTowerC5_mul_mem modTwoJz
    (artTowerC5_pow_mem modTwoJz (artTowerC5_one_add_single_mem modTwoJz) (j + k))
    (artTowerC5_jet7_mem k)
  exact Submodule.smul_of_tower_mem _ c (artTowerC5_mono modTwoJz (by omega) h1)

/-- `(1 + y)^{k+r} (y/(1+y))^k = y^k (1 + y)^r`. -/
theorem artTowerC5_factor (k r : ℕ) :
    (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ (k + r) *
        (HahnSeries.single (1 : ℤ) (1 : ZMod 2) *
          (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ k =
      HahnSeries.single (1 : ℤ) (1 : ZMod 2) ^ k *
        (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ r := by
  rw [pow_add, mul_pow]
  calc _ = HahnSeries.single (1 : ℤ) (1 : ZMod 2) ^ k *
        (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ r *
          ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) *
            (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ k := by rw [mul_pow]; ring
    _ = _ := by rw [mul_inv_cancel₀ modTwoJets_one_add_ne_zero, one_pow, mul_one]

/-- `Σ_{j ∈ supp e} e_j (c j) = c Σ_j j e_j`. -/
theorem artTowerC5_sum_support (e : ℕ →₀ ℕ) (c : ℕ) :
    ∑ j ∈ e.support, e j * (c * j) = c * e.sum (fun j m ↦ j * m) := by
  rw [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Step `U → 𝔍`**: for a monomial `w` of weight `≤ N` in the jets of `U`,
`(1 + y)^N Φ(w) ∈ 𝒲_𝔍(4N)`. -/
theorem artTowerC5_PhiL_gen_mem (N k : ℕ) (e : ℕ →₀ ℕ) (hk : k + e.sum (fun j m ↦ j * m) ≤ N) :
    (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ N *
        artTower_PhiL (((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k *
          e.prod (fun j m ↦ modTwoJet artTower_Uy j ^ m)) ∈
      artTower_WeightSpan modTwoJz (4 * N) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = k + r := ⟨N - k, by omega⟩
  rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X, artTowerC5_PhiL_single, Finsupp.prod,
    map_prod, ← mul_assoc, artTowerC5_factor]
  simp only [map_pow]
  have hy : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ∈ artTower_WeightSpan modTwoJz 1 := by
    rw [← HahnSeries.ofPowerSeries_X]
    exact artTowerC5_X_mem modTwoJz
  have h1 := artTowerC5_mul_mem modTwoJz (artTowerC5_pow_mem modTwoJz hy k)
    (artTowerC5_pow_mem modTwoJz (artTowerC5_one_add_single_mem modTwoJz) r)
  have h2 := artTowerC5_prod_mem modTwoJz e.support
    (fun j ↦ artTower_PhiL (modTwoJet artTower_Uy j) ^ e j) (fun j ↦ e j * (3 * j))
    (fun j _ ↦ artTowerC5_pow_mem modTwoJz (artTowerC5_PhiL_jet_mem j) (e j))
  have h3 := artTowerC5_mul_mem modTwoJz h1 h2
  rw [artTowerC5_sum_support] at h3
  exact artTowerC5_mono modTwoJz (by omega) h3

/-- **Step `𝔍 → Ḡ = 𝔍⁴`** (Frobenius): a monomial `w` of weight `≤ M` in the jets of `𝔍` has
`w⁴ ∈ 𝒲_{𝔍⁴}(4M)`, since `a_j(𝔍)⁴ = a_{4j}(𝔍⁴)`. -/
theorem artTowerC5_frob_gen_mem (M k : ℕ) (e : ℕ →₀ ℕ) (hk : k + e.sum (fun j m ↦ j * m) ≤ M) :
    (((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k *
        e.prod (fun j m ↦ modTwoJet modTwoJz j ^ m)) ^ 4 ∈
      artTower_WeightSpan (modTwoJz ^ 4) (4 * M) := by
  rw [mul_pow, ← pow_mul, Finsupp.prod, ← Finset.prod_pow]
  have h1 := artTowerC5_pow_mem (modTwoJz ^ 4) (artTowerC5_X_mem (modTwoJz ^ 4)) (k * 4)
  have h2 := artTowerC5_prod_mem (modTwoJz ^ 4) e.support
    (fun j ↦ (modTwoJet modTwoJz j ^ e j) ^ 4) (fun j ↦ e j * (4 * j))
    (fun j _ ↦ by
      rw [← pow_mul, mul_comm (e j) 4, pow_mul, ← artTowerC5_jet_pow_four]
      exact artTowerC5_pow_mem _ (artTowerC5_jet_mem _ _) (e j))
  have h3 := artTowerC5_mul_mem (modTwoJz ^ 4) h1 h2
  rw [artTowerC5_sum_support] at h3
  exact artTowerC5_mono (modTwoJz ^ 4) (by omega) h3

/-- **Stage C5' (transport `U → f → 𝔍 → Ḡ`).** `dim 𝒲_U(N) ≤ dim 𝒲_{Ḡ}(16 N)`, `Ḡ` the
reduction of `G(z) = E(z²)`. -/
theorem artIndep_weight_transport (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) (N : ℕ) :
    Module.finrank (ZMod 2) (artTower_WeightSpan artTower_Uy N) ≤
      Module.finrank (ZMod 2)
        (artTower_WeightSpan (map (Int.castRingHom (ZMod 2)) (expand 2 two_ne_zero E))
          (16 * N)) := by
  rw [modTwo_bridge_z modTwoBridgeHyp_holds E hE1 hE]
  have hJ : constantCoeff modTwoJz ≠ 0 := by
    rw [modTwoGauge_Jz_constantCoeff]
    exact one_ne_zero
  have hJ4 : constantCoeff (modTwoJz ^ 4) ≠ 0 := by
    rw [map_pow, modTwoGauge_Jz_constantCoeff, one_pow]
    exact one_ne_zero
  have hfd1 := artTowerC5_finiteDimensional modTwoJz (artTowerC5_jet_zero hJ) (4 * N)
  have hfd2 := artTowerC5_finiteDimensional (modTwoJz ^ 4) (artTowerC5_jet_zero hJ4) (16 * N)
  -- `U → 𝔍`: `x ↦ (1 + y)^N Φ(x)`
  let Ψ : LaurentSeries (ZMod 2) →ₗ[ZMod 2] LaurentSeries (ZMod 2) :=
    AddMonoidHom.toZModLinearMap 2 ((AddMonoidHom.mulLeft
      ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ N)).comp artTower_PhiL.toAddMonoidHom)
  have hΨ : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).mpr fun x hx ↦ ?_
    have hx' : (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ N * artTower_PhiL x = 0 := hx
    rcases mul_eq_zero.mp hx' with h0 | h0
    · exact absurd h0 (pow_ne_zero _ modTwoJets_one_add_ne_zero)
    · exact artTower_PhiL_injective (h0.trans (map_zero _).symm)
  have hmap1 : Submodule.map Ψ (artTower_WeightSpan artTower_Uy N) ≤
      artTower_WeightSpan modTwoJz (4 * N) := by
    rw [artTower_WeightSpan, Submodule.map_span_le]
    rintro _ ⟨k, e, hk, rfl⟩
    exact artTowerC5_PhiL_gen_mem N k e hk
  have h1 : Module.finrank (ZMod 2) (artTower_WeightSpan artTower_Uy N) ≤
      Module.finrank (ZMod 2) (artTower_WeightSpan modTwoJz (4 * N)) := by
    rw [(Submodule.equivMapOfInjective Ψ hΨ (artTower_WeightSpan artTower_Uy N)).finrank_eq]
    exact Submodule.finrank_mono hmap1
  -- `𝔍 → 𝔍⁴`: Frobenius `x ↦ x⁴`
  let Fr : LaurentSeries (ZMod 2) →ₗ[ZMod 2] LaurentSeries (ZMod 2) :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun x ↦ x ^ 4, map_zero' := by simp, map_add' := artTowerC5_add_pow_four }
  have hFr : Function.Injective Fr := by
    refine (injective_iff_map_eq_zero Fr).mpr fun x hx ↦ ?_
    have hx' : x ^ 4 = 0 := hx
    exact pow_eq_zero_iff (by norm_num) |>.mp hx'
  have hmap2 : Submodule.map Fr (artTower_WeightSpan modTwoJz (4 * N)) ≤
      artTower_WeightSpan (modTwoJz ^ 4) (16 * N) := by
    rw [artTower_WeightSpan, Submodule.map_span_le]
    rintro _ ⟨k, e, hk, rfl⟩
    have h := artTowerC5_frob_gen_mem (4 * N) k e hk
    rw [show 4 * (4 * N) = 16 * N by ring] at h
    exact h
  have h2 : Module.finrank (ZMod 2) (artTower_WeightSpan modTwoJz (4 * N)) ≤
      Module.finrank (ZMod 2) (artTower_WeightSpan (modTwoJz ^ 4) (16 * N)) := by
    rw [(Submodule.equivMapOfInjective Fr hFr (artTower_WeightSpan modTwoJz (4 * N))).finrank_eq]
    exact Submodule.finrank_mono hmap2
  exact h1.trans h2

end Ising3D
