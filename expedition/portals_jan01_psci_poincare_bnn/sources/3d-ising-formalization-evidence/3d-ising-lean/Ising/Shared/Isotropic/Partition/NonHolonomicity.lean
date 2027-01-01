import Ising.Shared.Isotropic.Partition.ModTwoDescent
import Ising.Shared.Theta.HasseDerivatives.Main

/-!
# The first step of the proof of `thm:nonhol`: minimal orders and jet spans (l.2189-2196)

The proof of Theorem `thm:nonhol` in `manuscript/ising_obstructions_combined.tex` starts
(audit entry NHp1):

"Suppose that `G` has a nonzero linear differential annihilator of minimal order `m < ∞`.
By Lemma `lem:descent`, the minimal order over `ℚ(z)` is also `m`; the first `m` ordinary
derivatives (starting with `G`) are linearly independent, while the annihilating equation of
order `m` and its successive derivatives express all higher derivatives in their span. Dividing
by `G` and normalising by factorials therefore yields
`dim_{ℚ(z)} Span_{ℚ(z)} {a_j(G) : j ≥ 0} = m`. Applying Lemma `lem:descent` to every finite
subfamily gives `s := dim_{𝔽₂(z)} Span_{𝔽₂(z)} {ā_j(G) : j ≥ 0} ≤ m`."

The library only had the upper bound "any `m + 1` jets are dependent" for some `m`
(`hasseObs_rat_rank_bound`), not the equality with the minimal order.

* `combQI_AnnOrderLE G m`: `G` is annihilated by a nonzero operator of order `≤ m` with
  polynomial coefficients; `combQI_IsMinOrder G m`: `m` is the minimal order.
* `combQI_isDFinite_iff_annOrder`: the link with the library's `IsDFinite`.
* `combQI_annOrder_descent`, `combQI_minOrder_descent` (proved): the minimal orders over `ℂ(z)`
  and over `ℚ(z)` agree for series with rational coefficients (functional descent
  `functional_descent`, which keeps the order).
* `combQI_finrank_jets_eq_minOrder`: `dim_{ℚ(z)} Span {a_j(G)} = m`.
* `combQI_reduced_jets_finrank_le`: `s ≤ m` for the reduced jets, derived here from the
  preceding statement and `lem:descent` (`combQI_linIndep_ratFunc_of_modTwo`).
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

noncomputable section

/-- `G ∈ K⟦z⟧` is annihilated by a nonzero linear differential operator `Σ_{i ≤ m} a_i ∂^i` of
order at most `m` with coefficients `a_i ∈ K[z]`. -/
def combQI_AnnOrderLE {K : Type*} [Field K] (G : K⟦X⟧) (m : ℕ) : Prop :=
  ∃ a : ℕ →₀ K[X], a ≠ 0 ∧ (∀ i ∈ a.support, i ≤ m) ∧
    (a.sum fun i c ↦ c • (fun H : K⟦X⟧ ↦ PowerSeries.derivative H)^[i] G) = 0

/-- `m` is the minimal order of a nonzero linear differential annihilator of `G` with
polynomial coefficients. -/
def combQI_IsMinOrder {K : Type*} [Field K] (G : K⟦X⟧) (m : ℕ) : Prop :=
  combQI_AnnOrderLE G m ∧ ∀ k < m, ¬ combQI_AnnOrderLE G k

/-- A complex power series is D-finite (`IsDFinite`) iff it has a nonzero annihilator of some
finite order. -/
theorem combQI_isDFinite_iff_annOrder (G : ℂ⟦X⟧) :
    IsDFinite G ↔ ∃ m, combQI_AnnOrderLE G m := by
  constructor
  · rintro ⟨a, ha, hsum⟩
    exact ⟨a.support.sup id, a, ha, fun i hi ↦ Finset.le_sup (f := id) hi, hsum⟩
  · rintro ⟨m, a, ha, -, hsum⟩
    exact ⟨a, ha, hsum⟩

/-- **Descent of the order** (l.2189, from `lem:descent`): a series with rational coefficients
has a nonzero annihilator of order `≤ m` over `ℂ[z]` iff it has one over `ℚ[z]`. -/
theorem combQI_annOrder_descent (G : ℚ⟦X⟧) (m : ℕ) :
    combQI_AnnOrderLE (PowerSeries.map (algebraMap ℚ ℂ) G) m ↔ combQI_AnnOrderLE G m := by
  constructor
  · rintro ⟨a, ha, hsupp, hsum⟩
    obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp ha
    obtain ⟨lam, hlam⟩ : ∃ lam : ℂ →ₗ[ℚ] ℚ, polyFunctional lam (a i₀) ≠ 0 :=
      not_forall.mp fun hall ↦ hi₀ (eq_zero_of_forall_polyFunctional (a i₀) hall)
    obtain ⟨q, hq, hqP⟩ := functional_descent lam G a hsum
    refine ⟨q, fun hq0 ↦ hlam (by rw [← hq, hq0, Finsupp.coe_zero, Pi.zero_apply]), ?_, hqP⟩
    intro i hi
    refine hsupp i (Finsupp.mem_support_iff.mpr fun h0 ↦ ?_)
    exact Finsupp.mem_support_iff.mp hi (by rw [hq, h0, polyFunctional_zero])
  · rintro ⟨q, hq, hsupp, hsum⟩
    have hinj : Function.Injective (Polynomial.map (algebraMap ℚ ℂ)) :=
      Polynomial.map_injective _ (algebraMap ℚ ℂ).injective
    refine ⟨q.mapRange (Polynomial.map (algebraMap ℚ ℂ)) (Polynomial.map_zero _), ?_, ?_, ?_⟩
    · obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hq
      refine Finsupp.ne_iff.mpr ⟨i₀, ?_⟩
      rw [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact fun h0 ↦ hi₀ (hinj (h0.trans (Polynomial.map_zero _).symm))
    · intro i hi
      refine hsupp i (Finsupp.mem_support_iff.mpr fun h0 ↦ ?_)
      exact Finsupp.mem_support_iff.mp hi (by rw [Finsupp.mapRange_apply, h0, Polynomial.map_zero])
    · rw [Finsupp.sum_mapRange_index fun i ↦ by simp]
      have h1 := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hsum
      rw [Finsupp.sum, map_sum, map_zero] at h1
      rw [Finsupp.sum, ← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hasseObs_map_smul, ← iterDeriv_map]
      rfl

/-- **The minimal orders over `ℂ(z)` and `ℚ(z)` agree** (l.2189): "by Lemma `lem:descent`, the
minimal order over `ℚ(z)` is also `m`". -/
theorem combQI_minOrder_descent (G : ℚ⟦X⟧) (m : ℕ) :
    combQI_IsMinOrder (PowerSeries.map (algebraMap ℚ ℂ) G) m ↔ combQI_IsMinOrder G m := by
  simp only [combQI_IsMinOrder, combQI_annOrder_descent]

/-- A nonzero series has no nonzero annihilator of order `0`: the minimal order of a series
with constant coefficient `1` is at least `1`. -/
theorem combQI_minOrder_pos {K : Type*} [Field K] (G : K⟦X⟧) (hG : G ≠ 0) :
    ¬ combQI_AnnOrderLE G 0 := by
  rintro ⟨a, ha, hsupp, hsum⟩
  apply ha
  have hsub : a.support ⊆ {0} := fun i hi ↦
    Finset.mem_singleton.mpr (Nat.le_zero.mp (hsupp i hi))
  rw [Finsupp.sum, Finset.sum_subset hsub (fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]), Finset.sum_singleton,
    Function.iterate_zero, id, hasseObs_smul_eq_mul, mul_eq_zero,
    Polynomial.coe_eq_zero_iff] at hsum
  have h0 : a 0 = 0 := hsum.resolve_right hG
  ext i : 1
  by_cases hi : i ∈ a.support
  · rw [Finset.mem_singleton.mp (hsub hi), h0, Finsupp.coe_zero, Pi.zero_apply]
  · rw [Finsupp.notMem_support_iff.mp hi, Finsupp.coe_zero, Pi.zero_apply]

/-- An annihilator `Σ_{i ≤ k} p_i ∂^i` given by a function on `Fin (k + 1)`. -/
theorem combQI_annOrder_of_fin {K : Type*} [Field K] (G : K⟦X⟧) (k : ℕ) (p : Fin (k + 1) → K[X])
    (hp : p ≠ 0)
    (hsum : ∑ i, p i • (fun H : K⟦X⟧ ↦ PowerSeries.derivative H)^[(i : ℕ)] G = 0) :
    combQI_AnnOrderLE G k := by
  classical
  refine ⟨(Finsupp.equivFunOnFinite.symm p).mapDomain Fin.val, ?_, ?_, ?_⟩
  · intro h0
    apply hp
    have h1 : Finsupp.equivFunOnFinite.symm p = 0 :=
      Finsupp.mapDomain_injective Fin.val_injective (h0.trans Finsupp.mapDomain_zero.symm)
    funext i
    exact DFunLike.congr_fun h1 i
  · intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
    exact Nat.lt_succ_iff.mp j.2
  · rw [Finsupp.sum_mapDomain_index_inj Fin.val_injective, Finsupp.sum_fintype]
    · exact hsum
    · intro i
      exact zero_smul _ _

/-- **The jets span a space of dimension the minimal order** (l.2189-2192, audit NHp1). Let
`G ∈ 1 + zℤ⟦z⟧` and let `m` be the minimal order of a nonzero linear differential annihilator
of `G` with coefficients in `ℚ[z]` (equivalently in `ℂ[z]`, `combQI_minOrder_descent`). Then the
normalised Hasse jets `a_j(G) = ∂^{[j]} G / G` satisfy
`dim_{ℚ(z)} Span_{ℚ(z)} {a_j(G) : j ≥ 0} = m` (span inside `ℚ⸨z⸩`).

Proof, as in the manuscript: the first `m` derivatives `G, …, G^{(m-1)}` are linearly
independent over `ℚ(z)` (a dependence would be an annihilator of smaller order); the equation of
order `m` has nonzero top coefficient, so `G^{(m)}` lies in the saturation of their
`ℚ[z]`-span, which is stable under differentiation (`hasseObsSat_iterate_derivative_mem`), hence
all derivatives lie in their `ℚ(z)`-span; dividing by `G` (a linear automorphism of `ℚ⸨z⸩`) and
by the factorials turns the derivatives into the jets. -/
theorem combQI_finrank_jets_eq_minOrder (G : ℤ⟦X⟧) (hG : PowerSeries.constantCoeff G = 1)
    (m : ℕ) (hm : combQI_IsMinOrder (PowerSeries.map (Int.castRingHom ℚ) G) m) :
    Module.finrank (RatFunc ℚ) (Submodule.span (RatFunc ℚ) (Set.range fun j : ℕ ↦
      (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) (hasseObsJet G j)) :
        LaurentSeries ℚ))) = m := by
  classical
  set g : ℚ⟦X⟧ := PowerSeries.map (Int.castRingHom ℚ) G with hgdef
  have hg1 : PowerSeries.constantCoeff g = 1 := by
    rw [hgdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hG, map_one]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hg1
    exact zero_ne_one hg1
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    exact combQI_minOrder_pos _ hg0 (hm0 ▸ hm.1)
  set D : ℕ → ℚ⟦X⟧ := fun n ↦ (fun H : ℚ⟦X⟧ ↦ PowerSeries.derivative H)^[n] g with hD
  have hDsucc : ∀ n, PowerSeries.derivative (D n) = D (n + 1) := fun n ↦
    (Function.iterate_succ_apply' _ _ _).symm
  set coe : ℚ⟦X⟧ →+* LaurentSeries ℚ := HahnSeries.ofPowerSeries ℤ ℚ with hcoe
  have hcoe_inj : Function.Injective coe := HahnSeries.ofPowerSeries_injective
  have hsmul : ∀ (c : ℚ[X]) (y : ℚ⟦X⟧),
      coe (c • y) = algebraMap ℚ[X] (RatFunc ℚ) c • coe y := by
    intro c y
    rw [hasseObs_smul_eq_mul, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    rfl
  -- the first `m` derivatives are independent
  have hLI : LinearIndependent (RatFunc ℚ) (fun i : Fin m ↦ coe (D i)) := by
    rw [combR_descent_linIndep_iff]
    intro p hp
    by_contra hp0
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine hm.2 k (Nat.lt_succ_self k)
      (combQI_annOrder_of_fin g k p (fun h ↦ hp0 fun i ↦ congrFun h i) ?_)
    apply hcoe_inj
    rw [map_sum, map_zero, ← hp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  -- an annihilator of order `m` has nonzero top coefficient
  obtain ⟨a, ha, hsupp, hsum⟩ := hm.1
  have ham : a m ≠ 0 := by
    intro h0
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine hm.2 k (Nat.lt_succ_self k) ⟨a, ha, fun i hi ↦ ?_, hsum⟩
    have h1 := hsupp i hi
    have h2 : i ≠ k + 1 := fun h ↦ Finsupp.mem_support_iff.mp hi (h ▸ h0)
    omega
  -- the saturation of the span of the first `m` derivatives
  set S : Set ℚ⟦X⟧ := D '' Set.Iio m with hS
  have hSmem : ∀ i, i < m → D i ∈ Submodule.span ℚ[X] S := fun i hi ↦
    Submodule.subset_span ⟨i, hi, rfl⟩
  have hDm : D m ∈ hasseObsSat (Submodule.span ℚ[X] S) := by
    refine ⟨a m, ham, ?_⟩
    have h1 : a m • D m = -∑ i ∈ a.support.erase m, a i • D i := by
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.mpr ham)] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (hSmem i ?_))
    have h2 := hsupp i (Finset.mem_of_mem_erase hi)
    have h3 := Finset.ne_of_mem_erase hi
    omega
  have hSclosed : ∀ w ∈ S,
      PowerSeries.derivative w ∈ hasseObsSat (Submodule.span ℚ[X] S) := by
    rintro _ ⟨i, hi, rfl⟩
    rw [hDsucc]
    by_cases h : i + 1 < m
    · exact hasseObsSat_le _ (hSmem _ h)
    · have h1 : i + 1 = m := by
        have := Set.mem_Iio.mp hi
        omega
      rw [h1]
      exact hDm
  have hall : ∀ n, D n ∈ hasseObsSat (Submodule.span ℚ[X] S) := fun n ↦
    hasseObsSat_iterate_derivative_mem S hSclosed (hasseObsSat_le _ (hSmem 0 (by omega))) n
  -- all derivatives lie in the `ℚ(z)`-span of the first `m`
  set T : Submodule (RatFunc ℚ) (LaurentSeries ℚ) :=
    Submodule.span (RatFunc ℚ) (Set.range fun i : Fin m ↦ coe (D i)) with hT
  have hspanT : ∀ x ∈ Submodule.span ℚ[X] S, coe x ∈ T := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, hi, rfl⟩ := hw
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    | zero =>
      rw [map_zero]
      exact T.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add]
      exact T.add_mem hx hy
    | smul c x _ hx =>
      rw [hsmul]
      exact T.smul_mem _ hx
  have hDT : ∀ n, coe (D n) ∈ T := by
    intro n
    obtain ⟨d, hd, hdx⟩ := hall n
    have h1 := hspanT _ hdx
    rw [hsmul] at h1
    have hd' : algebraMap ℚ[X] (RatFunc ℚ) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hd
    have h2 := T.smul_mem (algebraMap ℚ[X] (RatFunc ℚ) d)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hd', one_smul] at h2
  have hV : Submodule.span (RatFunc ℚ) (Set.range fun n : ℕ ↦ coe (D n)) = T := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨n, rfl⟩
      exact hDT n
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  have hfrT : Module.finrank (RatFunc ℚ) T = m := by
    rw [hT, finrank_span_eq_card hLI, Fintype.card_fin]
  -- from the derivatives to the jets: multiplication by `G`
  set F : ℕ → LaurentSeries ℚ := fun j ↦
    coe (PowerSeries.map (Int.castRingHom ℚ) (hasseObsJet G j)) with hF
  have hc0 : coe g ≠ 0 := (map_ne_zero_iff _ hcoe_inj).mpr hg0
  have hFc : ∀ j, F j * coe g = coe (hasseObsDeriv j g) := fun j ↦ by
    rw [hF, ← map_mul, hasseObsJet_map_mul_self _ G hG j]
  have hfac : ∀ j : ℕ, ((j.factorial : ℕ) : RatFunc ℚ) ≠ 0 := fun j ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hDj : ∀ j, coe (D j) = ((j.factorial : ℕ) : RatFunc ℚ) • (F j * coe g) := by
    intro j
    rw [hFc, show D j = j.factorial • hasseObsDeriv j g from hasseObs_iterate_derivative j g,
      map_nsmul, Nat.cast_smul_eq_nsmul]
  set f : LaurentSeries ℚ →ₗ[RatFunc ℚ] LaurentSeries ℚ :=
    LinearMap.mulRight (RatFunc ℚ) (coe g) with hf
  have hfinj : Function.Injective f := fun x y hxy ↦ mul_right_cancel₀ hc0 hxy
  have hmap : (Submodule.span (RatFunc ℚ) (Set.range F)).map f =
      Submodule.span (RatFunc ℚ) (Set.range fun n : ℕ ↦ coe (D n)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      have h1 : (f ∘ F) j = ((j.factorial : ℕ) : RatFunc ℚ)⁻¹ • coe (D j) := by
        rw [hDj, smul_smul, inv_mul_cancel₀ (hfac j), one_smul]
        rfl
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      show coe (D j) ∈ _
      rw [hDj]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have heq := (Submodule.equivMapOfInjective f hfinj
    (Submodule.span (RatFunc ℚ) (Set.range F))).finrank_eq
  rw [heq, hmap, hV, hfrT]

/-- **The reduced jets span a space of dimension at most the minimal order** (l.2193-2196,
audit NHp1): under the hypotheses of `combQI_finrank_jets_eq_minOrder`, the `𝔽₂(z)`-span of the
reduced jets `ā_j(G)` (`hasseObsJetBar 2 G j`) inside `𝔽₂⸨z⸩` is finite-dimensional of dimension
`s ≤ m`.

Derived from `combQI_finrank_jets_eq_minOrder` by "applying Lemma `lem:descent` to every finite
subfamily" (`combQI_linIndep_ratFunc_of_modTwo`): a finite family of reduced jets that is
linearly independent over `𝔽₂(z)` comes from jets that are independent over `ℚ(z)`, so it has at
most `m` members; a maximal independent subfamily is therefore finite, with at most `m`
members. -/
theorem combQI_reduced_jets_finrank_le (G : ℤ⟦X⟧) (hG : PowerSeries.constantCoeff G = 1)
    (m : ℕ) (hm : combQI_IsMinOrder (PowerSeries.map (Int.castRingHom ℚ) G) m) :
    Module.Finite (RatFunc (ZMod 2))
        (Submodule.span (RatFunc (ZMod 2)) (Set.range (hasseObsJetBar 2 G))) ∧
      Module.finrank (RatFunc (ZMod 2))
        (Submodule.span (RatFunc (ZMod 2)) (Set.range (hasseObsJetBar 2 G))) ≤ m := by
  classical
  have hb := combQI_finrank_jets_eq_minOrder G hG m hm
  have hG0 : PowerSeries.map (Int.castRingHom ℚ) G ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.constantCoeff (R := ℚ)) h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hG, map_zero] at h1
    simp at h1
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    exact combQI_minOrder_pos _ hG0 (hm0 ▸ hm.1)
  set F : ℕ → LaurentSeries ℚ := fun j ↦
    HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) (hasseObsJet G j)) with hF
  have hWfin : Module.Finite (RatFunc ℚ) (Submodule.span (RatFunc ℚ) (Set.range F)) :=
    Module.finite_of_finrank_pos (by rw [hb]; omega)
  -- a finite independent family of reduced jets has at most `m` members
  have key : ∀ {κ : Type} [Fintype κ] (a : κ → ℕ),
      LinearIndependent (RatFunc (ZMod 2)) (fun x : κ ↦ hasseObsJetBar 2 G (a x)) →
        Fintype.card κ ≤ m := by
    intro κ _ a ha
    have e1 : (fun x : κ ↦ (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red
        (PowerSeries.map (algebraMap ℤ combQI_ZLoc) (hasseObsJet G (a x)))) :
          LaurentSeries (ZMod 2))) = fun x ↦ hasseObsJetBar 2 G (a x) :=
      funext fun x ↦ by rw [combQI_map_red_int]; rfl
    have e2 : (fun x : κ ↦ (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map combQI_ZLoc_toRat
        (PowerSeries.map (algebraMap ℤ combQI_ZLoc) (hasseObsJet G (a x)))) :
          LaurentSeries ℚ)) = fun x ↦ F (a x) :=
      funext fun x ↦ by rw [combQI_map_toRat_int]
    have ha' := ha
    rw [← e1] at ha'
    have h1 := combQI_linIndep_ratFunc_of_modTwo
      (fun x : κ ↦ PowerSeries.map (algebraMap ℤ combQI_ZLoc) (hasseObsJet G (a x))) ha'
    rw [e2] at h1
    have h3 : LinearIndependent (RatFunc ℚ) (fun x : κ ↦
        (⟨F (a x), Submodule.subset_span ⟨a x, rfl⟩⟩ :
          Submodule.span (RatFunc ℚ) (Set.range F))) :=
      LinearIndependent.of_comp (Submodule.span (RatFunc ℚ) (Set.range F)).subtype h1
    have h4 := h3.fintype_card_le_finrank
    rwa [hb] at h4
  -- a maximal independent subfamily
  obtain ⟨b, hbsub, hbspan, hbli⟩ :=
    exists_linearIndependent (RatFunc (ZMod 2)) (Set.range (hasseObsJetBar 2 G))
  have hidx : ∀ x : b, ∃ j, hasseObsJetBar 2 G j = x := fun x ↦ hbsub x.2
  choose idx hidx' using hidx
  have hbli' : LinearIndependent (RatFunc (ZMod 2))
      (fun x : b ↦ hasseObsJetBar 2 G (idx x)) := by
    have e : (fun x : b ↦ hasseObsJetBar 2 G (idx x)) = fun x : b ↦ (x : LaurentSeries (ZMod 2)) :=
      funext hidx'
    rw [e]
    exact hbli
  have hbfin : Finite b := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq b (m + 1)
    have h1 := key (fun x : s ↦ idx x.1) (hbli'.comp (fun x : s ↦ x.1) Subtype.val_injective)
    rw [Fintype.card_coe, hs] at h1
    omega
  have := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ m := key idx hbli'
  have hfr := finrank_span_eq_card hbli
  rw [Subtype.range_coe, hbspan] at hfr
  refine ⟨?_, by rw [hfr]; exact hcard⟩
  rw [← hbspan]
  exact FiniteDimensional.span_of_finite _ (Set.toFinite b)

end

end Ising3D
