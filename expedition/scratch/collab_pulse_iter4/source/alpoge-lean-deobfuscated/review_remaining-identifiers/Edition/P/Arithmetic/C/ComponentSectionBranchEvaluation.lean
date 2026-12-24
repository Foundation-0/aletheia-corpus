/- Reading edition
Defines linear evaluation maps from products of component divisor spaces to residue values
at a finite set of branches, and proves surjectivity onto vectors supported on components
satisfying the degree bound.
-/

import P.Arithmetic.B.BranchAgreementDimension

noncomputable section
namespace ArithmeticCore.Pipeline.GenusBound
open coordinateData.V Module IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

abbrev towerBound4 (c : Preliminaries5 W f) : Type := (V : ↥(residualTranscendenceLocus W f)) → ↥(riemannRochSpace (c.E V.1))

theorem branch_eq_mk_of_fst_eq {V : ResidualTranscendentalValuation L W} (b : GoodReductionData L W) (e : b.1 = V) : ∃ P, b = ⟨V, P⟩ := by
  subst e
  exact ⟨b.2, rfl⟩

theorem valuation_div_residue_le_one (c : Preliminaries5 W f) {b : GoodReductionData L W} (hb : b.1 ∈ residualTranscendenceLocus W f) {z : b.1.residueField4}
    (hz : z ∈ riemannRochSpace (c.E b.1)) : b.2.1 (z / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) ≤ 1 := by
  have t0 : b.1.reduce2 (c.t (b.localizedCoordinateSubring f)) ≠ 0 := b.1.reduce_ne_zero_iff.2 (c.unit b hb)
  have hz' : b.2.1 z ≤ WithZero.exp (c.E b.1 b.2) := mem_riemann_roch_iff_valuation_le.1 hz b.2
  rw [c.closed b hb, Place2.ord2, neg_neg, WithZero.exp_log ((map_ne_zero _).2 t0)] at hz'
  rw [map_div₀]
  exact div_le_one_of_le₀ hz' zero_le

theorem ev_zero5 {V : ResidualTranscendentalValuation L W} (P : Place2 (ResidueField W) V.residueField4) : P.ev 0 = 0 := P.ev_eq_of_residue (by simp)

variable [IsAlgClosed (ResidueField W)] [∀ V : ResidualTranscendentalValuation L W, hasGraphSizeBound (ResidueField W) V.residueField4]

theorem ev_algebra_map_mul {V : ResidualTranscendentalValuation L W} (P : Place2 (ResidueField W) V.residueField4) {z : V.residueField4} (hz : P.1 z ≤ 1)
    (a : ResidueField W) : P.ev (algebraMap _ _ a * z) = a * P.ev z := by
  rw [P.ev_mul (valuation_constant_le_one P a) hz, P.ev_eq_of_residue (a := a) (by simp)]

theorem branch_eval_add (c : Preliminaries5 W f) {b : GoodReductionData L W} (hb : b.1 ∈ residualTranscendenceLocus W f) (z z' : ↥(riemannRochSpace (c.E b.1))) :
    b.2.ev (((z + z' : ↥(riemannRochSpace (c.E b.1))) : b.1.residueField4) / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) =
      b.2.ev ((z : b.1.residueField4) / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) + b.2.ev ((z' : b.1.residueField4) / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) := by
  rw [Submodule.coe_add, add_div]
  exact b.2.ev_add (valuation_div_residue_le_one c hb z.2) (valuation_div_residue_le_one c hb z'.2)

theorem branch_eval_smul (c : Preliminaries5 W f) {b : GoodReductionData L W} (hb : b.1 ∈ residualTranscendenceLocus W f) (a : ResidueField W)
    (z : ↥(riemannRochSpace (c.E b.1))) : b.2.ev (((a • z : ↥(riemannRochSpace (c.E b.1))) : b.1.residueField4) / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) =
      a * b.2.ev ((z : b.1.residueField4) / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) := by
  rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc]
  exact ev_algebra_map_mul _ (valuation_div_residue_le_one c hb z.2) a

def evalHom11 (c : Preliminaries5 W f) {b : GoodReductionData L W} (hb : b.1 ∈ residualTranscendenceLocus W f) :
    ↥(riemannRochSpace (c.E b.1)) →ₗ[ResidueField W] ResidueField W where
  toFun z := b.2.ev ((z : b.1.residueField4) / b.1.reduce2 (c.t (b.localizedCoordinateSubring f)))
  map_add' z z' := branch_eval_add c hb z z'
  map_smul' a z := branch_eval_smul c hb a z

def evalAtBranchesMap (c : Preliminaries5 W f) (N : Finset (GoodReductionData L W)) (hN : ∀ b ∈ N, b.1 ∈ residualTranscendenceLocus W f) :
    towerBound4 c →ₗ[ResidueField W] (↥N → ResidueField W) :=
  LinearMap.pi fun b : ↥N => (evalHom11 c (hN _ b.2)).comp (LinearMap.proj (⟨b.1.1, hN _ b.2⟩ : ↥(residualTranscendenceLocus W f)))

theorem eval_at_branches_map_apply (c : Preliminaries5 W f) (N : Finset (GoodReductionData L W)) (hN : ∀ b ∈ N, b.1 ∈ residualTranscendenceLocus W f) (y : towerBound4 c)
    (b : ↥N) : evalAtBranchesMap c N hN y b = b.1.2.ev ((y ⟨b.1.1, hN _ b.2⟩ : b.1.1.residueField4) / b.1.1.reduce2 (c.t (b.1.localizedCoordinateSubring f))) :=
  rfl

variable [CharZero (ResidueField W)]

theorem mem_range_eval_of_supported_on_comp (hIndexJ : LargeDegreeDimensionAndApproximation) (c : Preliminaries5 W f) (N : Finset (GoodReductionData L W)) (hN : ∀ b ∈ N, b.1 ∈ residualTranscendenceLocus W f)
    (V : ResidualTranscendentalValuation L W) (hV : V ∈ residualTranscendenceLocus W f)
    (hd : 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (hWitness : ∀ b : ↥N, b.1.1 ≠ V → v b = 0) :
    v ∈ LinearMap.range (evalAtBranchesMap c N hN) := by
  let totalVGram : Finset (Place2 (ResidueField W) V.residueField4) := N.preimage (fun P => (⟨V, P⟩ : GoodReductionData L W))
    (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hMemIff : ∀ P, P ∈ totalVGram ↔ (⟨V, P⟩ : GoodReductionData L W) ∈ N := fun P => Finset.mem_preimage
  let a : Place2 (ResidueField W) V.residueField4 → ResidueField W := fun P =>
    if hP : P ∈ totalVGram then v ⟨⟨V, P⟩, (hMemIff P).1 hP⟩ else 0
  let tt : Place2 (ResidueField W) V.residueField4 → V.residueField4 := fun P => V.reduce2 (c.t (GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ f))
  let α : Place2 (ResidueField W) V.residueField4 → V.residueField4 := fun P => if P ∈ totalVGram then algebraMap _ _ (a P) * tt P else 0
  let E' : Divisor3 (ResidueField W) V.residueField4 := c.E V - ∑ P ∈ totalVGram, point2 P
  have hELower : ∀ P ∈ totalVGram, c.E V P - 1 ≥ E' P := by
    intro P hP
    have : (point2 P) P ≤ (∑ P' ∈ totalVGram, point2 P') P := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun P' => (point2 P') P)
        (fun P' _ => Finsupp.single_nonneg.2 zero_le_one P) hP
    rw [Finsupp.single_eq_same] at this
    simp only [E', Finsupp.sub_apply]
    omega
  have hELe : E' ≤ c.E V := sub_le_self _ (Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 zero_le_one)
  have hcard : totalVGram.card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : GoodReductionData L W))
      (fun P hP => Finset.mem_filter.2 ⟨(hMemIff P).1 hP, rfl⟩) (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hDegLower : 2 * (genus2 (ResidueField W) V.residueField4 : ℤ) - 1 ≤ E'.degree := by
    simp only [E', map_sub, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : V.g = genus2 (ResidueField W) V.residueField4 := rfl
    omega
  have hTtNeZero : ∀ P, tt P ≠ 0 := fun P => V.reduce_ne_zero_iff.2 (c.unit ⟨V, P⟩ hV)
  have hEEq : ∀ P, c.E V P = -P.ord2 (tt P) := fun P => c.closed ⟨V, P⟩ hV
  have hα : α ∈ boundedAdeleSpace (c.E V) := by
    intro P
    by_cases hP : P ∈ totalVGram
    · simp only [α, hP, ite_true]
      rw [hEEq P, Place2.ord2, neg_neg, WithZero.exp_log ((map_ne_zero _).2 (hTtNeZero P)), map_mul]
      exact mul_le_of_le_one_left' (valuation_constant_le_one P _)
    · simp only [α, hP, ite_false, map_zero]
      exact zero_le
  obtain ⟨x, hx, hxE⟩ := (hIndexJ (ResidueField W) V.residueField4).2 (c.E V) E' hELe hDegLower α hα
  refine ⟨Pi.single ⟨V, hV⟩ ⟨x, hx⟩, funext ?_⟩
  rintro ⟨hMemFst, hb⟩
  rw [eval_at_branches_map_apply]
  by_cases e : hMemFst.1 = V
  · obtain ⟨P, rfl⟩ := branch_eq_mk_of_fst_eq hMemFst e
    have hP : P ∈ totalVGram := (hMemIff P).2 hb
    change P.ev (((Pi.single (M := fun V : ↥(residualTranscendenceLocus W f) => ↥(riemannRochSpace (c.E V.1))) ⟨V, hV⟩ ⟨x, hx⟩ ⟨V, hV⟩ :
      ↥(riemannRochSpace (c.E V))) : V.residueField4) / tt P) = v ⟨⟨V, P⟩, hb⟩
    rw [Pi.single_eq_same]
    change P.ev (x / tt P) = v ⟨⟨V, P⟩, hb⟩
    have hva : a P = v ⟨⟨V, P⟩, hb⟩ := dite_eq_left hP
    rw [← hva]
    apply Place2.ev_eq_of_residue
    have h1 : P.1 (α P - x) ≤ WithZero.exp (E' P) := hxE P
    simp only [α, hP, ite_true] at h1
    set z := algebraMap (ResidueField W) V.residueField4 (a P) * tt P - x with hz
    have e2 : x / tt P - algebraMap (ResidueField W) V.residueField4 (a P) = -(z / tt P) := by
      rw [hz]
      field_simp [hTtNeZero P]
      ring
    rw [e2, Valuation.map_neg]
    by_cases z0 : z = 0
    · rw [z0, zero_div, map_zero]
      exact zero_lt_one
    · rw [P.v_eq_sum_V z0, WithZero.exp_le_exp] at h1
      have h2 := hELower P hP
      rw [hEEq P] at h2
      rw [← Place2.order_pos_iff_valuation_lt_one _ (div_ne_zero z0 (hTtNeZero P)), div_eq_mul_inv, Place2.order_mul3 _ z0 (inv_ne_zero (hTtNeZero P)),
        ← zpow_neg_one, Place2.order_zpow2]
      linarith
  · rw [hWitness ⟨hMemFst, hb⟩ e, Pi.single_eq_of_ne (fun h => e (congrArg Subtype.val h))]
    simp only [ZeroMemClass.coe_zero, zero_div]
    exact ev_zero5 _

theorem mem_range_eval_of_supported_on_set (hIndexJ : LargeDegreeDimensionAndApproximation) (c : Preliminaries5 W f) (N : Finset (GoodReductionData L W)) (hN : ∀ b ∈ N, b.1 ∈ residualTranscendenceLocus W f)
    [Fintype ↥(residualTranscendenceLocus W f)] (G : Set (ResidualTranscendentalValuation L W))
    (hG : ∀ V ∈ residualTranscendenceLocus W f, V ∈ G → 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (hWitness : ∀ b : ↥N, b.1.1 ∉ G → v b = 0) :
    v ∈ LinearMap.range (evalAtBranchesMap c N hN) := by
  have e : v = ∑ V : ↥(residualTranscendenceLocus W f), fun b : ↥N => if b.1.1 = V.1 then v b else 0 := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨b.1.1, hN _ b.2⟩ : ↥(residualTranscendenceLocus W f))]
    · simp
    · intro V _ hVNe
      have : ¬ b.1.1 = V.1 := fun e => hVNe (Subtype.ext e.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  refine Submodule.sum_mem _ fun V _ => ?_
  by_cases hGAux10 : V.1 ∈ G
  · exact mem_range_eval_of_supported_on_comp hIndexJ c N hN V.1 V.2 (hG _ V.2 hGAux10) _ (fun b hb => by simp [hb])
  · have : (fun b : ↥N => if b.1.1 = V.1 then v b else 0) = 0 := by
      funext b
      split_ifs with hb
      · exact hWitness b (hb ▸ hGAux10)
      · rfl
    rw [this]
    exact Submodule.zero_mem _

end ArithmeticCore.Pipeline.GenusBound
