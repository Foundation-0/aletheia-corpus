import Ising.Shared.Arithmetic.Independence.Main
import Ising.Shared.Isotropic.Partition.PartitionSpan
import Ising.Shared.Anisotropic.NormalForms.Jet

/-!
# Theorem `thm:indep` as transcendence degrees over `K = ℂ(z)`

The combined manuscript states Theorem `thm:indep` (l.237-244) in the form
`trdeg_K K(H, H') = trdeg_K K(𝒰, 𝒰') = 2` (equation `eq:rank2`) and
`trdeg_K K(F, F', F'') = trdeg_K K(P, P', P'') = 3` (equation `eq:rank3`), `K = ℂ(z)`. The library
proves the equivalent statements "`z, h, h', …` are algebraically independent over `ℂ`" in `ℂ⟦z⟧`
(`artIndep_main`). This file states the literal form: the fields `K(h, h', …)` are intermediate
fields of `ℂ⸨z⸩ / ℂ(z)` (algebra structure `comb_laurentAlgebraC`), power series being coerced by
`HahnSeries.ofPowerSeries ℤ ℂ`.

* `combQI_algebraMap_const`, `combQI_coe_X`: the constants and the variable of `ℂ(z)` inside
  `ℂ⸨z⸩`; `combQI_trdeg_ratFuncC`: `trdeg_ℂ ℂ(z) = 1`.
* `combQI_trdeg_tower`: for fields `k ⊆ K ⊆ L` with `trdeg_k K = 1` and `t ∈ K`, if
  `t, y₁, …, yₙ ∈ L` are algebraically independent over `k`, then `y₁, …, yₙ` are algebraically
  independent over `K` and `trdeg_K K(y₁, …, yₙ) = n`. (Additivity of the transcendence degree
  in the tower: `1 + trdeg_K K(y) = trdeg_k K(y) ≥ n + 1`, and `n` generators give `≤ n`.)
* `combQI_trdeg_of_algebraicIndependent`: the case `k = ℂ`, `K = ℂ(z)`, `L = ℂ⸨z⸩`, `t = z`,
  for power series `z, x₁, …, xₙ ∈ ℂ⟦z⟧`.
* `combQI_trdeg_H`, `combQI_trdeg_energy` (`eq:rank2`), `combQI_trdeg_F`, `combQI_trdeg_P`
  (`eq:rank3`, through `combQI_trdeg_three`) and the summary `combQI_thm_indep_trdeg`.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

noncomputable section

universe u v

/-- The constants of `ℂ(z)` inside `ℂ⸨z⸩`: the image of `c ∈ ℂ ⊆ ℂ(z)` is the constant series
`c`. -/
theorem combQI_algebraMap_const (c : ℂ) :
    algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (algebraMap ℂ (RatFunc ℂ) c) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) := by
  rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
    ← IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ),
    Polynomial.algebraMap_hahnSeries_apply, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self_apply, Polynomial.coe_C]

/-- The Laurent expansion of the variable: `z ∈ ℂ⸨z⸩` is the image of `z ∈ ℂ(z)`. -/
theorem combQI_coe_X :
    HahnSeries.ofPowerSeries ℤ ℂ (X : ℂ⟦X⟧) =
      algebraMap (RatFunc ℂ) (LaurentSeries ℂ) RatFunc.X := by
  rw [← RatFunc.algebraMap_X,
    ← IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ),
    Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X]

/-- `trdeg_ℂ ℂ(z) = 1`: the field of rational functions is algebraic over `ℂ[z]`. -/
theorem combQI_trdeg_ratFuncC : Algebra.trdeg ℂ (RatFunc ℂ) = 1 := by
  have halg : Algebra.IsAlgebraic (Polynomial ℂ) (RatFunc ℂ) :=
    IsLocalization.isAlgebraic (RatFunc ℂ) (nonZeroDivisors (Polynomial ℂ))
  have h := trdeg_add_eq ℂ (Polynomial ℂ) (A := RatFunc ℂ)
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero_iff.mpr halg, add_zero] at h
  exact h.symm

/-- **Transcendence degree in a tower with a base of transcendence degree one.** Let
`k ⊆ K ⊆ L` be fields with `trdeg_k K = 1` and `t ∈ K`. If `t, y₁, …, yₙ ∈ L` are algebraically
independent over `k`, then `y₁, …, yₙ` are algebraically independent over `K` and
`trdeg_K K(y₁, …, yₙ) = n`. (Additivity: `1 + trdeg_K K(y) = trdeg_k K(y) ≥ n + 1`, and `n`
generators give `trdeg_K K(y) ≤ n`; a generating family of `n` elements in transcendence degree
`n` is a transcendence basis.) -/
theorem combQI_trdeg_tower {k : Type v} {K L : Type u} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (htr : Algebra.trdeg k K = 1) (t : K)
    {n : ℕ} (y : Fin n → L)
    (hy : AlgebraicIndependent k (Fin.cons (algebraMap K L t) y : Fin (n + 1) → L)) :
    AlgebraicIndependent K y ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = n := by
  set E := IntermediateField.adjoin K (Set.range y) with hE
  -- the family `t, y₁, …, yₙ` inside `E`, algebraically independent over `k`
  have hmem : ∀ i : Fin (n + 1), (Fin.cons (algebraMap K L t) y : Fin (n + 1) → L) i ∈ E := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero]
      exact E.algebraMap_mem _
    · rw [Fin.cons_succ]
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  let w : Fin (n + 1) → E := fun i ↦ ⟨_, hmem i⟩
  have hw : AlgebraicIndependent k w :=
    AlgebraicIndependent.of_comp (E.val.restrictScalars k) hy
  have h1 : ((n + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k E := by
    have := hw.lift_cardinalMk_le_trdeg
    rwa [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_id'] at this
  -- `n` generators: the transcendence degree over `K` is at most `n`
  have h2 : Algebra.trdeg K E ≤ (n : Cardinal) := by
    have ha := combA_trdeg_le (K := K) (Set.range y) (Set.range y) subset_rfl
      (fun z hz ↦ combA_isAlgebraic_of_mem_adjoin (IntermediateField.subset_adjoin _ _ hz))
    have hb := combA_mk_le_card (K := K) (Set.range y) y Finset.univ
    rw [Finset.coe_univ, Set.image_univ, Finset.card_univ, Fintype.card_fin] at hb
    exact ha.trans hb
  -- additivity in the tower `k ⊆ K ⊆ E`
  have h3 := trdeg_add_eq k K (A := E)
  rw [htr] at h3
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (h2.trans_lt (Cardinal.natCast_lt_aleph0 (n := n)))
  rw [hm] at h2 h3
  rw [← h3] at h1
  have h2n : m ≤ n := by exact_mod_cast h2
  have h1n : n + 1 ≤ 1 + m := by exact_mod_cast h1
  have hmn : m = n := by omega
  have htrE : Algebra.trdeg K E = n := by rw [hm, hmn]
  refine ⟨?_, htrE⟩
  let yE : Fin n → E := fun i ↦ ⟨y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range yE)) E := by
    refine ⟨fun a ↦ combA_isAlgebraic_of_val E (Set.range yE) a ?_⟩
    have hr : ((↑) : E → L) '' Set.range yE = Set.range y := by
      rw [← Set.range_comp]
      rfl
    rw [hr]
    exact combA_isAlgebraic_of_mem_adjoin a.2
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K yE
    (by rw [Cardinal.mk_fin, htrE, Cardinal.lift_natCast, Cardinal.lift_natCast])
  exact hbasis.1.map' (f := E.val) E.val.injective

/-- **From independence over `ℂ` to the transcendence degree over `ℂ(z)`.** If
`z, x₁, …, xₙ ∈ ℂ⟦z⟧` are algebraically independent over `ℂ`, then the Laurent expansions of
`x₁, …, xₙ` are algebraically independent over `ℂ(z)` inside `ℂ⸨z⸩`, and the field
`ℂ(z)(x₁, …, xₙ)` has transcendence degree `n` over `ℂ(z)`. -/
theorem combQI_trdeg_of_algebraicIndependent {n : ℕ} (x : Fin n → ℂ⟦X⟧)
    (hx : AlgebraicIndependent ℂ (Fin.cons (X : ℂ⟦X⟧) x : Fin (n + 1) → ℂ⟦X⟧)) :
    AlgebraicIndependent (RatFunc ℂ) (fun i ↦ HahnSeries.ofPowerSeries ℤ ℂ (x i)) ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        (Set.range fun i ↦ HahnSeries.ofPowerSeries ℤ ℂ (x i))) = n := by
  -- `ℂ⸨z⸩` as a `ℂ`-algebra through `ℂ(z)` (this avoids the two `ℂ`-algebra structures that
  -- Mathlib puts on Hahn series)
  let algL : Algebra ℂ (LaurentSeries ℂ) :=
    ((algebraMap (RatFunc ℂ) (LaurentSeries ℂ)).comp (algebraMap ℂ (RatFunc ℂ))).toAlgebra
  have tower : @IsScalarTower ℂ (RatFunc ℂ) (LaurentSeries ℂ) _ _ algL.toSMul :=
    @IsScalarTower.of_algebraMap_eq ℂ (RatFunc ℂ) (LaurentSeries ℂ) _ _ _ _ _ algL fun _ ↦ rfl
  let φ : @AlgHom ℂ ℂ⟦X⟧ (LaurentSeries ℂ) _ _ _ _ algL :=
    { toRingHom := HahnSeries.ofPowerSeries ℤ ℂ
      commutes' := fun c ↦ (combQI_algebraMap_const c).symm }
  have hφ : Function.Injective φ := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
  have h := hx.map' (f := φ) hφ
  have hcomp : (φ ∘ (Fin.cons (X : ℂ⟦X⟧) x : Fin (n + 1) → ℂ⟦X⟧)) =
      (Fin.cons (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) RatFunc.X)
        (fun i ↦ HahnSeries.ofPowerSeries ℤ ℂ (x i)) : Fin (n + 1) → LaurentSeries ℂ) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Function.comp_apply, Fin.cons_zero, Fin.cons_zero]
      exact combQI_coe_X
    · rw [Function.comp_apply, Fin.cons_succ, Fin.cons_succ]
      rfl
  rw [hcomp] at h
  exact @combQI_trdeg_tower ℂ (RatFunc ℂ) (LaurentSeries ℂ) _ _ _ _ _ algL tower
    combQI_trdeg_ratFuncC RatFunc.X n _ h

/-- **Equation `eq:rank2`, first half.** `H, H'` are algebraically independent over `ℂ(z)` and
`trdeg_{ℂ(z)} ℂ(z)(H, H') = 2`, where `H = F'` is the derivative of the reduced free energy. -/
theorem combQI_trdeg_H :
    AlgebraicIndependent (RatFunc ℂ)
        ![HahnSeries.ofPowerSeries ℤ ℂ artIndepH,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepH)] ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepH,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepH)} :
            Set (LaurentSeries ℂ))) = 2 := by
  have h := combQI_trdeg_of_algebraicIndependent
    ![artIndepH, PowerSeries.derivative artIndepH] artIndep_energy_jets
  have hf : (fun i ↦ HahnSeries.ofPowerSeries ℤ ℂ
      (![artIndepH, PowerSeries.derivative artIndepH] i)) =
      ![HahnSeries.ofPowerSeries ℤ ℂ artIndepH,
        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepH)] := by
    funext i
    fin_cases i <;> rfl
  rw [hf] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at h2
  exact h2

/-- **Equation `eq:rank2`, second half.** For a coupling `J ≠ 0`, the internal energy
`𝒰 = -J (3z + (1 - z²) H)` and its derivative are algebraically independent over `ℂ(z)` and
`trdeg_{ℂ(z)} ℂ(z)(𝒰, 𝒰') = 2`. -/
theorem combQI_trdeg_energy (J : ℂ) (hJ : J ≠ 0) :
    AlgebraicIndependent (RatFunc ℂ)
        ![HahnSeries.ofPowerSeries ℤ ℂ (artIndepEnergy J),
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (artIndepEnergy J))] ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ (artIndepEnergy J),
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (artIndepEnergy J))} :
            Set (LaurentSeries ℂ))) = 2 := by
  have h := combQI_trdeg_of_algebraicIndependent
    ![artIndepEnergy J, PowerSeries.derivative (artIndepEnergy J)] (artIndep_energy_u J hJ)
  have hf : (fun i ↦ HahnSeries.ofPowerSeries ℤ ℂ
      (![artIndepEnergy J, PowerSeries.derivative (artIndepEnergy J)] i)) =
      ![HahnSeries.ofPowerSeries ℤ ℂ (artIndepEnergy J),
        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (artIndepEnergy J))] := by
    funext i
    fin_cases i <;> rfl
  rw [hf] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at h2
  exact h2

/-- The passage for three jets `h, h', h''`: if `z, h, h', h''` are algebraically independent
over `ℂ`, then `h, h', h''` are algebraically independent over `ℂ(z)` and
`trdeg_{ℂ(z)} ℂ(z)(h, h', h'') = 3`. -/
theorem combQI_trdeg_three (h : ℂ⟦X⟧)
    (hind : AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), h, PowerSeries.derivative h,
      PowerSeries.derivative (PowerSeries.derivative h)]) :
    AlgebraicIndependent (RatFunc ℂ)
        ![HahnSeries.ofPowerSeries ℤ ℂ h,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative h),
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (PowerSeries.derivative h))] ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ h,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative h),
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (PowerSeries.derivative h))} :
            Set (LaurentSeries ℂ))) = 3 := by
  have h0 := combQI_trdeg_of_algebraicIndependent
    ![h, PowerSeries.derivative h, PowerSeries.derivative (PowerSeries.derivative h)] hind
  have hf : (fun i ↦ HahnSeries.ofPowerSeries ℤ ℂ
      (![h, PowerSeries.derivative h, PowerSeries.derivative (PowerSeries.derivative h)] i)) =
      ![HahnSeries.ofPowerSeries ℤ ℂ h,
        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative h),
        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (PowerSeries.derivative h))] := by
    funext i
    fin_cases i <;> rfl
  rw [hf] at h0
  refine ⟨h0.1, ?_⟩
  have h2 := h0.2
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty, Set.singleton_union, Set.singleton_union] at h2
  exact h2

/-- **Equation `eq:rank3`, first half.** `F, F', F''` are algebraically independent over `ℂ(z)`
and `trdeg_{ℂ(z)} ℂ(z)(F, F', F'') = 3` for the reduced free energy `F`. -/
theorem combQI_trdeg_F :
    AlgebraicIndependent (RatFunc ℂ)
        ![HahnSeries.ofPowerSeries ℤ ℂ artIndepF,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepF),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepF))] ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepF,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepF),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepF))} :
            Set (LaurentSeries ℂ))) = 3 :=
  combQI_trdeg_three artIndepF artIndep_free_energy_jets

/-- **Equation `eq:rank3`, second half.** `P, P', P''` are algebraically independent over `ℂ(z)`
and `trdeg_{ℂ(z)} ℂ(z)(P, P', P'') = 3` for the pressure `P = log 2 - (3/2) log(1 - z²) + F`. -/
theorem combQI_trdeg_P :
    AlgebraicIndependent (RatFunc ℂ)
        ![HahnSeries.ofPowerSeries ℤ ℂ artIndepP,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepP),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepP))] ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepP,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepP),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepP))} :
            Set (LaurentSeries ℂ))) = 3 :=
  combQI_trdeg_three artIndepP artIndep_pressure_jets

/-- **Theorem `thm:indep` in the form of the manuscript** (l.237-244), `K = ℂ(z)` inside
`ℂ⸨z⸩`: `trdeg_K K(H, H') = trdeg_K K(𝒰, 𝒰') = 2` (`eq:rank2`, for every coupling `J ≠ 0`) and
`trdeg_K K(F, F', F'') = trdeg_K K(P, P', P'') = 3` (`eq:rank3`). -/
theorem combQI_thm_indep_trdeg :
    Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepH,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepH)} :
            Set (LaurentSeries ℂ))) = 2 ∧
      (∀ J : ℂ, J ≠ 0 → Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ (artIndepEnergy J),
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (artIndepEnergy J))} :
            Set (LaurentSeries ℂ))) = 2) ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepF,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepF),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepF))} :
            Set (LaurentSeries ℂ))) = 3 ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepP,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepP),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepP))} :
            Set (LaurentSeries ℂ))) = 3 :=
  ⟨combQI_trdeg_H.2, fun J hJ ↦ (combQI_trdeg_energy J hJ).2, combQI_trdeg_F.2,
    combQI_trdeg_P.2⟩

end

end Ising3D
