import Ising.Shared.Theta.Growth.GrowthAndTransport

/-!
# The explicit count in the growth theorem: `dim 𝒲_U(13h) ≥ h³/(8we)`

The quantitative step in the proof of the theorem "Superquadratic growth of the derivative
algebra" of the article on the cubic Ising model. Fix a dyadic `d ≥ 4` (`N = 8d = 2ⁿ`, `n ≥ 5`)
and `Z = S_j` with `pole_∞(S_j) > (4d+3) j` (`artIndep_high_pole`). With

* `w = 3j` (the weight of `S_j`, `artTowerC5_S_mem`),
* `e = [F₂(y, Z) : F₂(y)]`, the degree of the minimal polynomial `Q` of `Z` over `F₂[y]`
  (`combQI_growthE j`, `combQI_growthE_eq_finrank`),
* `h = e · pole_∞(Z) = deg_y Norm_{F₂(y,Z)/F₂(y)}(Z) = deg_y Q(y, 0)` (`combQI_growthH j`,
  `combQI_growthH_eq_norm_degree`, `combQI_growthH_norm`),

the article chooses a dyadic `D` with `max(h, 8d) ≤ D < 2 max(h, 8d) < 4h`, a subfamily
`v_1, …, v_{D/e}` of `S_0, …, S_{D-1}` independent over `F₂(y, Z)`, and the rectangle
`0 ≤ a ≤ ⌊h/(2w)⌋`, `0 ≤ i < ⌊h/2⌋`; the products `yⁱ Zᵃ v_l` are independent over `F₂` and
have weight `< h/2 + h/2 + 12h = 13h`. Hence (`combQI_growth_count`)

`dim 𝒲_U(13h) ≥ (D/e) h²/(8w) ≥ h³/(8we)`, `dim 𝒲_U(13h)/(13h)² ≥ h/(1352we) > (4d+3)/4056`,

stated in cleared form over `ℕ`, and as an inequality of rational numbers in
`combQI_growth_ratio`. This is a sharper bookkeeping of `artIndep_superquadratic_U`
(`ArtTowerC5.lean`), which uses `D = 2^{n+h}` and the weight `5D`.
-/

set_option autoImplicit false

open PowerSeries IntermediateField

namespace Ising3D

/-- `e = [F₂(y, S_j) : F₂(y)]`: the degree in `T` of the minimal polynomial `Q(y, T)` of
`Z = S_j` over `F₂[y]` (`combQI_growthE_eq_finrank`). -/
noncomputable def combQI_growthE (j : ℕ) : ℕ :=
  (minpoly (Polynomial (ZMod 2)) (artTower_S j)).natDegree

/-- `h = e · pole_∞(S_j) = deg_y Norm_{F₂(y,Z)/F₂(y)}(Z)`: the degree in `y` of the constant
coefficient `Q(y, 0)` of the minimal polynomial `Q(y, T)` of `Z = S_j` over `F₂[y]`
(`combQI_growthH_eq_norm_degree`, `combQI_growthH_norm`). -/
noncomputable def combQI_growthH (j : ℕ) : ℕ :=
  ((minpoly (Polynomial (ZMod 2)) (artTower_S j)).coeff 0).natDegree

/-- `S_j` is integral over `F₂[y]` (`artIndep_S_integral` in the form `IsIntegral`). -/
theorem combQI_growth_S_isIntegral (j : ℕ) : IsIntegral (Polynomial (ZMod 2)) (artTower_S j) := by
  obtain ⟨Q₀, hQ₀m, hQ₀⟩ := artIndep_S_integral j
  exact ⟨Q₀, hQ₀m, by rwa [← IsScalarTower.algebraMap_eq] at hQ₀⟩

/-- `e = [E₀ : F₂(y)]` for `E₀ = F₂(y, S_j)`. -/
theorem combQI_growthE_eq_finrank (j : ℕ) :
    Module.finrank (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2)) {artTower_S j}) = combQI_growthE j := by
  have hint := combQI_growth_S_isIntegral j
  rw [adjoin.finrank hint.tower_top, artTowerC5_natDegree_minpoly hint, combQI_growthE]

/-- `1 ≤ e`. -/
theorem combQI_growthE_pos (j : ℕ) : 1 ≤ combQI_growthE j :=
  minpoly.natDegree_pos (combQI_growth_S_isIntegral j)

/-- **`deg_y Norm_{E₀/F₂(y)}(Z) = h`** for `Z = S_j`, `E₀ = F₂(y, Z)`: the norm of the
generator is `(-1)^e Q(y, 0)`. -/
theorem combQI_growthH_eq_norm_degree (j : ℕ) :
    (Algebra.norm (RatFunc (ZMod 2))
      (IntermediateField.AdjoinSimple.gen (RatFunc (ZMod 2)) (artTower_S j))).intDegree =
        combQI_growthH j := by
  have hint := combQI_growth_S_isIntegral j
  have hxK : IsIntegral (RatFunc (ZMod 2)) (artTower_S j) := hint.tower_top
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hxK)
  rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim, artTowerC5_minpoly_eq hint,
    Polynomial.coeff_map] at h
  rw [h]
  rcases neg_one_pow_eq_or (RatFunc (ZMod 2)) _ with h1 | h1
  · rw [h1, one_mul, RatFunc.intDegree_polynomial, combQI_growthH]
  · rw [h1, neg_one_mul, RatFunc.intDegree_neg, RatFunc.intDegree_polynomial, combQI_growthH]

/-- **`h = e · pole_∞(S_j)` in norm form**: for `S_j ∈ L_N`, `N = 2ⁿ`, `S_j ≠ 0`,
`e · deg N_{L_N/F₂(y)}(S_j) = N · h` (the pole order at infinity of `x ∈ L_N` is
`deg N_{L_N/F₂(y)}(x) / N`). -/
theorem combQI_growthH_norm (n j : ℕ) (hS : artTower_S j ∈ artTower_Ly n)
    (h0 : artTower_S j ≠ 0) :
    (combQI_growthE j : ℤ) *
        (Algebra.norm (RatFunc (ZMod 2)) (⟨artTower_S j, hS⟩ : artTower_Ly n)).intDegree =
      2 ^ n * (combQI_growthH j : ℤ) := by
  have hx0 : (⟨artTower_S j, hS⟩ : artTower_Ly n) ≠ 0 := by
    intro h
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero] at h
    exact h0 h
  exact (artTowerC5_norm_degree n ⟨artTower_S j, hS⟩ (combQI_growth_S_isIntegral j) hx0).2

/-- The arithmetic of the count. With `w = 3j`, `h > e (4d+3) j`, `h ≤ D ≤ e c`,
`A = ⌊h/(2w)⌋ + 1` (so `h < 2 w A`) and `⌊h/2⌋ A c ≤ dim`:
`h³ ≤ 8 w e · dim` and `(4d+3) (13h)² < 4056 · dim`. -/
theorem combQI_growth_arith {d j e h D A c dim : ℕ} (hj : 1 ≤ j) (he : 1 ≤ e)
    (hkey : e * ((4 * d + 3) * j) < h) (hD : h ≤ D) (hcard : D ≤ e * c)
    (hA : h < 2 * (3 * j) * A) (hdim : h / 2 * A * c ≤ dim) :
    h ^ 3 ≤ 8 * (3 * j) * e * dim ∧ (4 * d + 3) * (13 * h) ^ 2 < 4056 * dim := by
  have hej : 1 ≤ e * j := Nat.mul_pos he hj
  have h3 : 3 ≤ e * ((4 * d + 3) * j) := by
    calc 3 ≤ (4 * d + 3) * (e * j) := by nlinarith
      _ = e * ((4 * d + 3) * j) := by ring
  have h2 : 2 ≤ h := by omega
  have hhalf : h ≤ 2 * (h / 2) + 1 := by omega
  -- `h² ≤ 4 ⌊h/2⌋ (h + 1)`
  have hsq : h ^ 2 ≤ 4 * (h / 2) * (h + 1) := by nlinarith
  have hfirst : h ^ 3 ≤ 8 * (3 * j) * e * dim := by
    calc h ^ 3 = h ^ 2 * h := by ring
      _ ≤ 4 * (h / 2) * (h + 1) * h := Nat.mul_le_mul_right _ hsq
      _ ≤ 4 * (h / 2) * (2 * (3 * j) * A) * (e * c) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) (hD.trans hcard)
      _ = 8 * (3 * j) * e * (h / 2 * A * c) := by ring
      _ ≤ 8 * (3 * j) * e * dim := Nat.mul_le_mul_left _ hdim
  refine ⟨hfirst, ?_⟩
  by_contra hcon
  have hcon' : 24 * dim ≤ (4 * d + 3) * h ^ 2 := by
    have : 4056 * dim ≤ (4 * d + 3) * (13 * h) ^ 2 := not_lt.mp hcon
    have h169 : (4 * d + 3) * (13 * h) ^ 2 = 169 * ((4 * d + 3) * h ^ 2) := by ring
    omega
  have hlt : e * j * ((4 * d + 3) * h ^ 2) < h ^ 3 := by
    calc e * j * ((4 * d + 3) * h ^ 2) = e * ((4 * d + 3) * j) * h ^ 2 := by ring
      _ < h * h ^ 2 := Nat.mul_lt_mul_of_pos_right hkey (by positivity)
      _ = h ^ 3 := by ring
  have hle : h ^ 3 ≤ e * j * ((4 * d + 3) * h ^ 2) := by
    calc h ^ 3 ≤ 8 * (3 * j) * e * dim := hfirst
      _ = e * j * (24 * dim) := by ring
      _ ≤ e * j * ((4 * d + 3) * h ^ 2) := Nat.mul_le_mul_left _ hcon'
  omega

/-- **The count of the growth theorem.** For `N = 2ⁿ = 8d`, `d = 2^{n-3} ≥ 4`, there is
`1 ≤ j < N` such that, with `Z = S_j`, `w = 3j`, `e = [F₂(y, Z) : F₂(y)]` and
`h = e · pole_∞(Z) = deg_y Q(y, 0)`:

* `pole_∞(S_j) > (4d+3) j`, in the form `e (4d+3) j < h`;
* `dim_{F₂} 𝒲_U(13h) ≥ h³/(8we)`;
* `dim_{F₂} 𝒲_U(13h) / (13h)² > (4d+3)/4056`.

Proof of the article: `D = 2^m` with `max(h, 8d) ≤ D < 4h`, a subfamily `S_{a(l)}` of
`S_0, …, S_{D-1}` with at least `D/e` members independent over `F₂(y, Z)`
(`artTowerC5_select`), the rectangle `i < ⌊h/2⌋`, `a ≤ ⌊h/(2w)⌋`; the products
`yⁱ Zᵃ S_{a(l)}` are independent over `F₂` (`artTowerC5_product_indep`) and lie in
`𝒲_U(13h)`. -/
theorem combQI_growth_count (n : ℕ) (hn : 5 ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2 ^ n ∧
      combQI_growthE j * ((4 * 2 ^ (n - 3) + 3) * j) < combQI_growthH j ∧
      combQI_growthH j ^ 3 ≤ 8 * (3 * j) * combQI_growthE j *
        Module.finrank (ZMod 2) (artTower_WeightSpan artTower_Uy (13 * combQI_growthH j)) ∧
      (4 * 2 ^ (n - 3) + 3) * (13 * combQI_growthH j) ^ 2 <
        4056 *
          Module.finrank (ZMod 2) (artTower_WeightSpan artTower_Uy (13 * combQI_growthH j)) := by
  obtain ⟨j, hj1, hjn, hP⟩ := artIndep_high_pole n hn
  have hS : artTower_S j ∈ artTower_Ly n := (artIndep_S_basis n).2.1 j hjn
  have hP' := hP hS
  have hint := combQI_growth_S_isIntegral j
  have hSj : artTower_S j ≠ 0 := by
    have h := (artIndep_S_basis n).2.2.ne_zero ⟨j, hjn⟩
    exact h
  have hx0 : (⟨artTower_S j, hS⟩ : artTower_Ly n) ≠ 0 := by
    intro h0
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero] at h0
    exact hSj h0
  obtain ⟨hc0, hdeg⟩ := artTowerC5_norm_degree n ⟨artTower_S j, hS⟩ hint hx0
  have he1 := combQI_growthE_pos j
  rw [combQI_growthE] at he1
  refine ⟨j, hj1, hjn, ?_⟩
  rw [combQI_growthE, combQI_growthH]
  set Q := minpoly (Polynomial (ZMod 2)) (artTower_S j) with hQ
  -- `h = deg Q(0) > e (4d + 3) j`
  have hkey : Q.natDegree * ((4 * 2 ^ (n - 3) + 3) * j) < (Q.coeff 0).natDegree := by
    have he : (0 : ℤ) < Q.natDegree := by exact_mod_cast he1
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
  set h := (Q.coeff 0).natDegree with hh
  -- `h > 4d + 3`, so `8d < 2h`
  have hlow : 4 * 2 ^ (n - 3) + 3 < h := by
    have : (4 * 2 ^ (n - 3) + 3) * 1 ≤ Q.natDegree * ((4 * 2 ^ (n - 3) + 3) * j) := by
      calc (4 * 2 ^ (n - 3) + 3) * 1 ≤ (4 * 2 ^ (n - 3) + 3) * (Q.natDegree * j) :=
            Nat.mul_le_mul_left _ (Nat.mul_pos he1 hj1)
        _ = Q.natDegree * ((4 * 2 ^ (n - 3) + 3) * j) := by ring
    omega
  have h8d : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    congr 1
    omega
  -- the dyadic level `D = 2^m`, `max(h, 8d) ≤ D < 2 max(h, 8d) < 4h`
  set m := max n (Nat.clog 2 h) with hm
  set D := 2 ^ m with hD
  have hhD : h ≤ D :=
    (Nat.le_pow_clog one_lt_two h).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hD4 : D < 4 * h := by
    rcases max_cases n (Nat.clog 2 h) with ⟨hmax, -⟩ | ⟨hmax, -⟩
    · rw [hD, hm, hmax, h8d]
      omega
    · have hpos : 0 < Nat.clog 2 h := Nat.clog_pos one_lt_two (by omega)
      have hlt := Nat.pow_pred_clog_lt_self 2 (show 1 < h by omega)
      have hsplit : 2 ^ Nat.clog 2 h = 2 * 2 ^ (Nat.clog 2 h).pred := by
        rw [← pow_succ']
        congr 1
        exact (Nat.succ_pred_eq_of_pos hpos).symm
      rw [hD, hm, hmax, hsplit]
      omega
  obtain ⟨κ, hκ, a, hli, hcard⟩ := artTowerC5_select hint m
  set A := h / (2 * (3 * j)) + 1 with hA
  have hind := artTowerC5_product_indep hint hc0 A (fun l ↦ artTower_S (a l)) hli
  -- restriction to the rectangle `i < ⌊h/2⌋`
  let g : (Fin (h / 2) × Fin A) × κ → (Fin h × Fin A) × κ :=
    fun p ↦ ((Fin.castLE (Nat.div_le_self h 2) p.1.1, p.1.2), p.2)
  have hg : Function.Injective g := by
    rintro ⟨⟨i, b⟩, l⟩ ⟨⟨i', b'⟩, l'⟩ hpp
    simp only [g, Prod.mk.injEq] at hpp
    obtain ⟨⟨hi, hb⟩, hl⟩ := hpp
    rw [Fin.castLE_inj] at hi
    rw [hi, hb, hl]
  have hind' := hind.comp g hg
  -- the products lie in `𝒲_U(13h)`
  have hmem : ∀ p : (Fin (h / 2) × Fin A) × κ,
      ((fun p : (Fin h × Fin A) × κ ↦ ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^
        (p.1.1 : ℕ) * artTower_S j ^ (p.1.2 : ℕ) * artTower_S (a p.2)) ∘ g) p ∈
          artTower_WeightSpan artTower_Uy (13 * h) := by
    rintro ⟨⟨i, b⟩, l⟩
    have h1 := artTowerC5_mul_mem artTower_Uy (artTowerC5_mul_mem artTower_Uy
      (artTowerC5_pow_mem artTower_Uy (artTowerC5_X_mem artTower_Uy) i)
      (artTowerC5_pow_mem artTower_Uy (artTowerC5_S_mem j) b)) (artTowerC5_S_mem (a l))
    refine artTowerC5_mono artTower_Uy ?_ h1
    have hi : (i : ℕ) < h / 2 := i.2
    have hb : 2 * ((b : ℕ) * (3 * j)) ≤ h := by
      have hb1 : (b : ℕ) ≤ h / (2 * (3 * j)) := Nat.lt_succ_iff.mp b.2
      calc 2 * ((b : ℕ) * (3 * j)) = (b : ℕ) * (2 * (3 * j)) := by ring
        _ ≤ h / (2 * (3 * j)) * (2 * (3 * j)) := Nat.mul_le_mul_right _ hb1
        _ ≤ h := Nat.div_mul_le_self _ _
    have hl : ((a l : Fin (2 ^ m)) : ℕ) < D := (a l).2
    omega
  have hfd := artTowerC5_finiteDimensional artTower_Uy
    (artTowerC5_jet_zero (by rw [artTowerC5_Uy_constantCoeff]; exact one_ne_zero)) (13 * h)
  have hle := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem))
  rw [finrank_span_eq_card hind', Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hle
  have hAlt : h < 2 * (3 * j) * A := by
    rw [hA]
    exact Nat.lt_mul_div_succ h (by omega)
  obtain ⟨hfirst, hratio⟩ := combQI_growth_arith hj1 he1 hkey hhD hcard hAlt hle
  exact ⟨hkey, hfirst, hratio⟩

/-- **The ratio of the growth theorem**, as an inequality of rational numbers: for
`N = 2ⁿ = 8d`, `d = 2^{n-3} ≥ 4`, some `1 ≤ j < N` has `h = combQI_growthH j > 0` and
`dim_{F₂} 𝒲_U(13h) / (13h)² > (4d+3)/4056`. -/
theorem combQI_growth_ratio (n : ℕ) (hn : 5 ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2 ^ n ∧ 0 < combQI_growthH j ∧
      ((4 * 2 ^ (n - 3) + 3 : ℕ) : ℚ) / 4056 <
        (Module.finrank (ZMod 2)
          (artTower_WeightSpan artTower_Uy (13 * combQI_growthH j)) : ℚ) /
            ((13 * combQI_growthH j : ℕ) : ℚ) ^ 2 := by
  obtain ⟨j, hj1, hjn, hkey, -, hratio⟩ := combQI_growth_count n hn
  have hpos : 0 < combQI_growthH j := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hkey
    exact Nat.not_lt_zero _ hkey
  refine ⟨j, hj1, hjn, hpos, ?_⟩
  have h13 : (0 : ℚ) < ((13 * combQI_growthH j : ℕ) : ℚ) ^ 2 := by
    have : (0 : ℚ) < ((13 * combQI_growthH j : ℕ) : ℚ) := by exact_mod_cast (by omega)
    positivity
  rw [div_lt_div_iff₀ (by norm_num) h13, mul_comm (Module.finrank _ _ : ℚ)]
  exact_mod_cast hratio

end Ising3D
