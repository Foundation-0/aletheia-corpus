/- Reading edition
Defines combinations of residue-indexed points, bounds their norms and pairings, and
identifies Gram pairings of combined vectors with the triple form, giving explicit pairing
formulas for interpolation weights.
-/

module

public import P.Auxiliary.M.ModularShearNondegeneracyAndCombInvariancePart2
public import P.Auxiliary.E.ElementaryShearWeightAlgebra
public import P.Auxiliary.F.FourPointTripleNormInequality

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ElementaryShear
open MetricCone PrimeCoordinates Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem residue_point_injective : Injective (residueProjectivePoint (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def threeBranchMatrices (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨residueProjectivePoint, residue_point_injective⟩

def liftToClosure {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun residueProjectivePoint v)

omit [NeZero p] in
@[simp] theorem lift_to_closure_embed {X : Type*} (z : ZMod p → X) (s : ZMod p) : liftToClosure z (residueProjectivePoint s) = z s := by
  rw [liftToClosure, Function.leftInverse_invFun (residue_point_injective (p := p)) s]

omit [NeZero p] in
theorem sum_projective_points {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ threeBranchMatrices T, f v (liftToClosure z v) = ∑ t ∈ T, f (residueProjectivePoint t) (z t) := by
  simp only [threeBranchMatrices, Finset.sum_map, Function.Embedding.coeFn_mk, lift_to_closure_embed]

variable {W : PrimeCoordinates.ResidueClosureModel p}

def pointCombine (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := supportFiberLimit p (threeBranchMatrices T) (liftToClosure z) (residueProjectivePoint s)

omit [NeZero p] in
theorem norm_point_combine_le (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    MetricCone.norm2 (pointCombine T z s) ≤ ∑ t ∈ T, MetricCone.norm2 (z t) := by
  unfold pointCombine
  exact (norm_supportFiberLimit_le p _ _ _).trans (sum_projective_points T z fun _ x => MetricCone.norm2 x).le

omit [NeZero p] in
theorem sum_gram_le_point_combine (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, MetricCone.pairing2 (z t) u ≤ MetricCone.pairing2 (pointCombine T z s) u := by
  have hg := projective_limit_condition p (threeBranchMatrices T) (liftToClosure z)
  have c := hg.le (LocalModels.ProjectiveFiltration.constantLift _ u) (by unfold LocalModels.ProjectiveFiltration.HasFiniteDegree2; rw [LocalModels.ProjectiveFiltration.extendedDegree_constantLift]; simp)
  rw [LocalModels.ProjectiveFiltration.filtrationScore_constantLift] at c
  have f := LocalModels.ProjectiveFiltration.gram_le_gram_genericFiber (LocalModels.ProjectiveFiltration.constantLift _ u) (projectiveLimit p (threeBranchMatrices T) (liftToClosure z)) (residueProjectivePoint s)
  rw [LocalModels.ProjectiveFiltration.genericFiber_constantLift, generic_fiber_projective_limit] at f
  have e : ∑ v ∈ threeBranchMatrices T, MetricCone.pairing2 (liftToClosure z v) u = ∑ t ∈ T, MetricCone.pairing2 (z t) u :=
    sum_projective_points T z fun _ x => MetricCone.pairing2 x u
  have comm : MetricCone.pairing2 u (pointCombine T z s) = MetricCone.pairing2 (pointCombine T z s) u := by
    unfold MetricCone.pairing2; rw [dist_comm]; ring
  unfold pointCombine at comm ⊢
  linarith

omit [NeZero p] in
theorem combine_fin_eq_point_combine {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    perfectFieldFiltration p (fun v => residueProjectivePoint (N v)) (fun v => z (N v)) (residueProjectivePoint s) = pointCombine (Finset.univ.map ⟨N, hN⟩) z s := by
  classical
  unfold perfectFieldFiltration pointCombine
  refine (supportFiberLimit_congr p _ _ (liftToClosure z) _ fun v hWitness => ?_).trans ?_
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hWitness
    rw [lift_to_closure_embed]
    exact (residue_point_injective.comp hN).extend_apply _ _ k
  · congr 1
    ext x
    simp [threeBranchMatrices]

omit [NeZero p] in
theorem point_combine_gram_lower_bound {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).mean2 = 0 ∧ (r v).mean2 = 0 ∧ (q v).mean2 = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (MetricCone.norm2 (pointCombine T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • pointCombine T' q v) * MetricCone.norm2 (pointCombine T' q s) +
        ∑ t ∈ T', MetricCone.pairing2 (q t) (r v)) -
      MetricCone.norm2 (pointCombine T' q s) * (∑ t ∈ T', MetricCone.norm2 (q t) - MetricCone.norm2 (pointCombine T' q s)) ≤
    MetricCone.pairing2 (pointCombine T (fun v => a v ⊞₂ r v) s) (pointCombine T' q s) := by
  have key := gram_lower_bound_of_disjoint p (M := W.M) W.2
    (threeBranchMatrices T) (threeBranchMatrices T') ((Finset.disjoint_map _).2 hd) (by rwa [threeBranchMatrices, Finset.card_map])
    (liftToClosure a) (liftToClosure r) (liftToClosure q) (fun v => h0 (invFun residueProjectivePoint v)) ξ (by rwa [threeBranchMatrices, Finset.card_map]) (residueProjectivePoint s)
  simp only [pointCombine, threeBranchMatrices, Finset.sum_map, Function.Embedding.coeFn_mk, lift_to_closure_embed] at key ⊢
  exact key

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω δ => E δ ω) (hNonzero : α ≠ γ)
include hE

theorem gram_comb_eq_triple_form (w w' : σ × Λ × Fin n → ℝ≥0) : MetricCone.pairing2 (𝒥.comb E w) (𝒥.comb E w') = tripleForm η w w' := by
  exact 𝒥.gram E w w' hE

theorem norm_sq_comb_eq_triple_form (w : σ × Λ × Fin n → ℝ≥0) : MetricCone.norm2 (𝒥.comb E w) ^ 2 = tripleForm η w w := by
  rw [← gram_comb_eq_triple_form 𝒥 hE w w]
  unfold MetricCone.pairing2
  simp

theorem norm_comb_le_total_weight (h0 : 0 ≤ dyadicScale η) (h1 : dyadicScale η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    MetricCone.norm2 (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) := by
  have hf := triple_form_self_le h0 h1 w
  rw [← norm_sq_comb_eq_triple_form 𝒥 hE w] at hf
  have hB : 0 ≤ (n : ℝ) * ∑ q, (w q : ℝ) := by positivity
  nlinarith

include hNonzero

theorem constrained_value_eq_comb_pair (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.constrainedValue l j (E α) (E γ) s = 𝒥.comb (joinedRays E α γ s) (squareInterp α γ l j) := by
  let i : Fin 2 ↪ σ := ⟨![α, γ], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [hNonzero.symm]⟩
  have i0 : i 0 = α := rfl
  have hiOne : i 1 = γ := rfl
  have hz : ∀ q : σ × Λ × Fin n, q.1 ∉ Set.range i → squareInterp α γ l j q = 0 := by
    rintro ⟨δ, l', k⟩ hq
    exact pair_weight_apply_other (fun h => hq ⟨0, i0.trans h.symm⟩) (fun h => hq ⟨1, hiOne.trans h.symm⟩) l l' j k
  rw [𝒥.sub (joinedRays E α γ s) i (squareInterp α γ l j) (nondegenerate_shear hE hNonzero s) hz]
  dsimp only [CombinationSystem.constrainedValue]
  congr 1
  · funext k ω
    fin_cases k
    · simp [i0, joinedRays, shearValue]
    · simp [hiOne, joinedRays, update_of_ne hNonzero.symm]
  · funext q
    obtain ⟨k, l', m⟩ := q
    fin_cases k
    · change _ = squareInterp α γ l j (α, l', m)
      rw [pair_weight_apply_left hNonzero]
      simp only [slotCompression, add_zero, Nat.add_right_cancel_iff, Fin.val_inj]
      split_ifs <;> simp_all
    · change _ = squareInterp α γ l j (γ, l', m)
      rw [pair_weight_apply_right hNonzero]
      simp only [slotCompression]
      split_ifs <;> simp_all

theorem pair_combine_estimate (hK : 𝒥.SatisfiesFiberIdentity) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (joinedRays E α γ t) (squareInterp α γ l j)
    MetricCone.norm2 (pointCombine T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * dyadicScale η -
      2 * T.card * lo η l * (upperWindow η l - lo η l) + (upperWindow η l ^ 2 - lo η l ^ 2) ∧
    dist (pointCombine T q s) ((T.card : ℝ≥0) • q s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2 := by
  intro q
  set N : Finset (OnePoint (ZMod p)) :=
    T.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩
    with hN
  have hc : N.card = T.card := Finset.card_map _
  have H := hK l j (E α) (E γ) N (s : OnePoint (ZMod p)) (nondegenerate_fin_two_iff_pair hE hNonzero) (by rw [hc]; exact h3)
  simp only at H
  obtain ⟨h1, h2⟩ := H
  have hMapEq : N.map (embed2 p) = threeBranchMatrices T := by
    rw [hN, Finset.map_map]
    rfl
  have key : supportFiberLimit p (N.map (embed2 p))
      (fun v => (lo η l).toNNReal • 𝒥.constrainedValue l j (E α) (E γ) (Function.invFun (embed2 p) v))
      (embed2 p (s : OnePoint (ZMod p))) = pointCombine T q s := by
    rw [hMapEq]
    refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hWitness
    have ht : Function.invFun (embed2 p) (residueProjectivePoint t) = (t : OnePoint (ZMod p)) :=
      Function.leftInverse_invFun (embed2 p).injective (t : OnePoint (ZMod p))
    simp only [Function.Embedding.coeFn_mk, lift_to_closure_embed, ht, constrained_value_eq_comb_pair 𝒥 hE hNonzero, q]
  rw [key, hc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [mul_smul, constrained_value_eq_comb_pair 𝒥 hE hNonzero] at h2
  exact h2

theorem gram_pair_comb_shear_eq (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ levelDifference α γ R l m)
    (hSizePos2 : levelDifference α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    MetricCone.pairing2 (𝒥.comb (joinedRays E α γ t) (squareInterp α γ l j)) (𝒥.comb (joinedRays E α γ v) R) = tripleForm η (squareInterp α γ l j) R := by
  have hP : ∀ (l' : Λ) (m : ℕ),
      level2 (fun i => squareInterp α γ l j (γ, l', i)) m ≤ level2 (fun i => squareInterp α γ l j (α, l', i)) m := by
    intro l' m
    rw [← tail_diff_nonneg_iff, tail_diff_pair_weight hNonzero]
    split_ifs <;> norm_num
  rw [comb_shear_eq_double_swap hE hNonzero 𝒥 h hP, pair_weight_swap,
    comb_shear_eq_double_of_tail_ge hE hNonzero 𝒥 h fun l' m => tail_diff_nonneg_iff.1 (hR l' m)]
  have key : MetricCone.pairing2 (𝒥.comb (doubleShear E α γ v t) (squareInterp γ α l j)) (𝒥.comb (doubleShear E α γ v t) R) =
      tripleForm η (squareInterp γ α l j) R := 𝒥.gram _ _ _ (nondegenerate_double_shear hE hNonzero h)
  rw [key, triple_form_pair_swap, hSizePos2, zero_mul, sub_zero]

theorem pair_step_lower_bound (hK : 𝒥.SatisfiesFiberIdentity) (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ upperWindow η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ levelDifference α γ R l m)
    (hSizePos2 : levelDifference α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • squareInterp α γ l j
    let h := pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) (c • P + R)) s
    T.card * tripleForm η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * dyadicScale η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 h * L) / p ≤ MetricCone.pairing2 h (𝒥.comb (joinedRays E α γ s) (c • P)) := by
  dsimp only
  classical
  have hlo : 0 < lo η l := lo_pos hEtaLtQuarter hl.1
  have hLoLe : lo η l ≤ upperWindow η l := lo_le_upper hη hl.1
  have hScaleNonneg : 0 ≤ dyadicScale η := log_nonneg2 hη hEtaLtQuarter
  have hScaleLeOne : dyadicScale η ≤ 1 := variance_le_one hη hEtaLtQuarter
  have hGapBound : upperWindow η l - lo η l ≤ (1 + η) * lo η l * dyadicScale η := upper_sub_lo_le hη hEtaLtQuarter hl.1
  have hL : upperWindow η l ≤ L := hl.2
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hu : ∀ v : ZMod p, Uniform2 fun ω δ => joinedRays E α γ v δ ω := fun v => nondegenerate_shear hE hNonzero v
  set lo' : ℝ≥0 := (lo η l).toNNReal with hLo
  have hlor : (lo' : ℝ) = lo η l := Real.coe_toNNReal _ hlo.le
  set hC := pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) (c • lo' • squareInterp α γ l j + R)) s with hhCastNe
  have hH : 0 ≤ MetricCone.norm2 hC := normOf_nonneg _
  have hFormSelf : tripleForm η (squareInterp α γ l j) (squareInterp α γ l j) = (2 * j + 1) * dyadicScale η := triple_form_pair_self hNonzero l j
  have hFormScaled : tripleForm η (c • lo' • squareInterp α γ l j) (c • lo' • squareInterp α γ l j + R) =
      c * lo η l * (c * lo η l * ((2 * j + 1) * dyadicScale η) + tripleForm η (squareInterp α γ l j) R) := by
    rw [triple_form_smul_left, triple_form_smul_left, triple_form_comm, triple_form_add_left, triple_form_smul_left, triple_form_smul_left,
      triple_form_comm R, hFormSelf, hlor]
    ring
  rw [hFormScaled]
  rcases eq_or_ne c 0 with hc0 | hcNeZero
  · subst hc0
    rw [𝒥.weighted_sum_smul _ _ _ (hu s), inner_smul_right2]
    have : 0 ≤ 2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 hC * L) / p := by
      have : 0 < L := hlo.trans_le (hLoLe.trans hL)
      positivity
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    linarith
  set T' : Finset (ZMod p) := Finset.univ \ T with hT'
  have hd : Disjoint T T' := Finset.disjoint_sdiff
  have hN : T'.card = p - T.card := by rw [hT', Finset.card_univ_sdiff, ZMod.card]
  have h3 : 3 ≤ T'.card := by omega
  have cn := pair_combine_estimate 𝒥 hE hNonzero hK l j h3 s
  dsimp only at cn
  set q : ZMod p → W.M.F := fun t => lo' • 𝒥.comb (joinedRays E α γ t) (squareInterp α γ l j) with hq
  have hCombEq : ∀ t, q t = 𝒥.comb (joinedRays E α γ t) (lo' • squareInterp α γ l j) := fun t =>
    (𝒥.weighted_sum_smul (joinedRays E α γ t) lo' (squareInterp α γ l j) (hu t)).symm
  set N : ℝ := (T'.card : ℝ) with hNDef4
  have hEightLeN : (8 : ℝ) ≤ N := by
    have : 8 ≤ T'.card := by omega
    rw [hNDef4]
    exact_mod_cast this
  have hPLeTwoN : (p : ℝ) ≤ 2 * N := by
    have : p ≤ 2 * T'.card := by omega
    rw [hNDef4]
    exact_mod_cast this
  have hcpos : 0 < c := pos_iff_ne_zero.2 hcNeZero
  have hcPos : (0 : ℝ) < c := hcpos
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hCardNe : (T'.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ξ : ℝ≥0 := (T'.card : ℝ≥0) / c with hXiDef
  have hXiEq : (ξ : ℝ) = N / c := by rw [hXiDef, NNReal.coe_div, NNReal.coe_natCast]
  have hξ : (T'.card : ℝ) - 2 ≤ ξ := by
    rw [hXiEq, le_div_iff₀ hcPos]
    nlinarith
  set a : ZMod p → W.M.F := fun v => 𝒥.comb (joinedRays E α γ v) (c • lo' • squareInterp α γ l j) with ha
  set r : ZMod p → W.M.F := fun v => 𝒥.comb (joinedRays E α γ v) R with hr
  have h0 : ∀ v, (a v).mean2 = 0 ∧ (r v).mean2 = 0 ∧ (q v).mean2 = 0 := fun v =>
    ⟨𝒥.mean _ _ (hu v), 𝒥.mean _ _ (hu v), by rw [hCombEq]; exact 𝒥.mean _ _ (hu v)⟩
  have test := point_combine_gram_lower_bound hd h3 a r q h0 ξ hξ s
  have hh : hC = pointCombine T (fun v => a v ⊞₂ r v) s := by
    rw [hhCastNe]
    congr 1
    funext v
    exact 𝒥.weightedGeneratorSum_add _ _ _ (hu v)
  rw [← hh] at test
  set G := MetricCone.norm2 (pointCombine T' q s) with hGEq2
  set D := dist (pointCombine T' q s) ((T'.card : ℝ≥0) • q s) with hDDef
  have hDistSum : ∀ v, dist (pointCombine T' q v) ((T'.card : ℝ≥0) • q v) = D := fun v => by
    have e := (pair_combine_estimate 𝒥 hE hNonzero hK l j h3 v).2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (e.trans cn.2.symm)
  have hav : ∀ v, a v = c • q v := fun v => by
    rw [hCombEq]
    exact 𝒥.weighted_sum_smul _ _ _ (hu v)
  have hDistScaled : ∀ v, dist (a v) (ξ⁻¹ • pointCombine T' q v) = c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) := fun v => by
    rw [hav, hXiDef, inv_div, div_eq_mul_inv, ← smul_smul, MetricCone.dist_smul_smul, ← hDistSum v]
    congr 1
    conv_lhs => rw [← inv_smul_smul₀ hCardNe (q v)]
    rw [MetricCone.dist_smul_smul, dist_comm]
  have hip : ∀ v ∈ T, ∑ t ∈ T', MetricCone.pairing2 (q t) (r v) = N * (lo η l * tripleForm η (squareInterp α γ l j) R) := by
    intro v hWitness
    rw [Finset.sum_congr rfl (g := fun _ => lo η l * tripleForm η (squareInterp α γ l j) R), Finset.sum_const,
      nsmul_eq_mul]
    intro t ht
    have hvt : v ≠ t := fun e => Finset.disjoint_left.1 hd hWitness (e ▸ ht)
    simp only [hq, hr]
    rw [inner_comm, inner_smul_right2, inner_comm, gram_pair_comb_shear_eq 𝒥 hE hNonzero l j hR hSizePos2 hvt, hlor]
  have hnq : ∀ t, MetricCone.norm2 (q t) ^ 2 = lo η l ^ 2 * ((2 * j + 1) * dyadicScale η) := fun t => by
    rw [hCombEq, norm_sq_comb_eq_triple_form 𝒥 (hu t), triple_form_smul_left, triple_form_comm, triple_form_smul_left, hFormSelf, hlor]
    ring
  have hNormConst2 : ∀ t, MetricCone.norm2 (q t) = MetricCone.norm2 (q s) := fun t =>
    (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 ((hnq t).trans (hnq s).symm)
  have hsum : ∑ v ∈ T, (G ^ 2 / ξ - dist (a v) (ξ⁻¹ • pointCombine T' q v) * G +
      ∑ t ∈ T', MetricCone.pairing2 (q t) (r v)) =
      T.card * (G ^ 2 / ξ - c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) * G +
        N * (lo η l * tripleForm η (squareInterp α γ l j) R)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun v hWitness => by rw [hDistScaled v, hip v hWitness]
  have hsq : ∑ t ∈ T', MetricCone.norm2 (q t) = N * MetricCone.norm2 (q s) := by
    rw [Finset.sum_congr rfl fun t _ => hNormConst2 t, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsq, hXiEq, NNReal.coe_inv, NNReal.coe_natCast] at test
  rw [𝒥.weighted_sum_smul _ _ _ (hu s), inner_smul_right2, ← hCombEq s]
  have hB := abs_inner_sub_le_norm_mul_dist hC (pointCombine T' q s) ((T'.card : ℝ≥0) • q s)
  rw [inner_smul_right2, NNReal.coe_natCast] at hB
  have hB' := (abs_le.1 hB).2
  rw [← hDDef] at hB'
  simp only [← hNDef4] at test hB'
  set H := MetricCone.norm2 hC
  set J := MetricCone.pairing2 hC (q s)
  set I := MetricCone.pairing2 hC (pointCombine T' q s)
  set qImage := MetricCone.norm2 (q s)
  set F := tripleForm η (squareInterp α γ l j) R
  have hGNonneg : 0 ≤ G := normOf_nonneg _
  have hD0 : 0 ≤ D := dist_nonneg
  have hPairNonneg : 0 ≤ qImage := normOf_nonneg _
  have hCnLeft := cn.1
  have hCnRight := cn.2
  have hNormSq7 : qImage ^ 2 = lo η l ^ 2 * ((2 * j + 1) * dyadicScale η) := hnq s
  have hNPos : (0 : ℝ) < N := by linarith
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j := by positivity
  set w := dyadicScale η
  set x := lo η l
  set y := upperWindow η l
  have hinv : N * N⁻¹ = 1 := mul_inv_cancel₀ hNPos.ne'
  have hInvNPos : 0 < N⁻¹ := inv_pos.2 hNPos
  have hInvNLeOne : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hDivEq : G ^ 2 / (N / c) = c * G ^ 2 * N⁻¹ := by field_simp
  rw [hDivEq] at test
  clear_value G D H J I qImage F w x y N
  have e1 : G * (N * qImage - G) ≤ N * ((1 + η) * (x ^ 2 * w)) := by
    have k1_2 : N * x * (y - x) ≤ N * x * ((1 + η) * x * w) :=
      mul_le_mul_of_nonneg_left hGapBound (mul_nonneg hNPos.le hlo.le)
    have k2 : (N * qImage) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, hNormSq7]
    linarith [sq_nonneg (N * qImage - G), sq_nonneg D, cn.1, cn.2]
  have hLNonneg : 0 ≤ L := hlo.le.trans (hLoLe.trans hL)
  have hxL : x ≤ L := hLoLe.trans hL
  have hyL : y * y ≤ L * L := mul_le_mul hL hL (by linarith) hLNonneg
  have hDSqLe : D ^ 2 ≤ L ^ 2 := by linarith only [hyL, cn.2, sq_nonneg x]
  have hDL : D ≤ L := (pow_le_pow_iff_left₀ hD0 hLNonneg two_ne_zero).1 hDSqLe
  have hNormLe16 : qImage ≤ n * L := by
    have a1 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo.le hxL 2
    have a0 := mul_le_mul_of_nonneg_left hScaleLeOne (by linarith : (0 : ℝ) ≤ 2 * j + 1)
    have a2 : (2 * j + 1) * w ≤ (n : ℝ) ^ 2 := by
      linarith only [a0, hj, sq_nonneg ((n : ℝ) - 1)]
    have a3 := mul_le_mul a1 a2 (by positivity) (sq_nonneg L)
    have : qImage ^ 2 ≤ (n * L) ^ 2 := by rw [hNormSq7]; linarith only [a3]
    exact (pow_le_pow_iff_left₀ hPairNonneg (mul_nonneg (Nat.cast_nonneg n) hLNonneg) two_ne_zero).1 this
  have k1_2 : 0 ≤ N * x * (y - x) := mul_nonneg (mul_nonneg hNPos.le hlo.le) (sub_nonneg.2 hLoLe)
  have k2 : (N * qImage) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, hNormSq7]
  have hGLe : G ≤ N * qImage + D := by
    have : G ^ 2 ≤ (N * qImage + D) ^ 2 := by
      linarith only [cn.1, cn.2, k1_2, k2, mul_nonneg (mul_nonneg hNPos.le hPairNonneg) hD0]
    exact (pow_le_pow_iff_left₀ hGNonneg (by positivity) two_ne_zero).1 this
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hMainBound : c ^ 2 * (2 * x * (y - x) + N⁻¹ * D * G) ≤ (2 + 2 * n) * L ^ 2 := by
    have hProdLe : x * (y - x) ≤ L * L := mul_le_mul hxL (by linarith) (sub_nonneg.2 hLoLe) hLNonneg
    have e := mul_le_mul_of_nonneg_left hGLe (mul_nonneg hInvNPos.le hD0)
    have e' : N⁻¹ * D * (N * qImage + D) = D * qImage + N⁻¹ * D ^ 2 := by
      linear_combination (D * qImage) * hinv
    have hDMulLe : D * qImage ≤ L * (n * L) := mul_le_mul hDL hNormLe16 hPairNonneg hLNonneg
    have hInvSqLe : N⁻¹ * D ^ 2 ≤ D ^ 2 := mul_le_of_le_one_left (sq_nonneg D) hInvNLeOne
    have hSumNonneg : 0 ≤ 2 * x * (y - x) + N⁻¹ * D * G :=
      add_nonneg (mul_nonneg (mul_nonneg two_pos.le hlo.le) (sub_nonneg.2 hLoLe))
        (mul_nonneg (mul_nonneg hInvNPos.le hD0) hGNonneg)
    have hcSqLeOne : (c : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hcPos.le hc1
    have hScaledLe := mul_le_of_le_one_left hSumNonneg hcSqLeOne
    linarith only [hScaledLe, hProdLe, e, e', hDMulLe, hInvSqLe, hDSqLe, mul_nonneg (sub_nonneg.2 hn1) (sq_nonneg L)]
  set Q := 2 * (T.card * (2 + 2 * n) * L ^ 2 + H * L) / p with hQ
  have hTotalLe : T.card * (2 + 2 * n) * L ^ 2 + H * L ≤ N * Q := by
    have hTotalNonneg : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + H * L :=
      add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hn1])) (sq_nonneg L))
        (mul_nonneg hH hLNonneg)
    rw [hQ, mul_div_assoc', le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hPLeTwoN hTotalNonneg]
  have e2 : c * H * D ≤ H * L := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hc1 hDL hD0 zero_le_one) hH
    linarith only [this]
  have hCardNonneg : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hCardMul := mul_le_mul_of_nonneg_left hMainBound hCardNonneg
  have hCardTermNonneg : 0 ≤ T.card * c ^ 2 * ((y ^ 2 - x ^ 2) * N⁻¹) := by
    rw [← cn.2]
    exact mul_nonneg (mul_nonneg hCardNonneg (sq_nonneg _)) (mul_nonneg (sq_nonneg D) hInvNPos.le)
  have hCardExpand : T.card * (c ^ 2 * G ^ 2 * N⁻¹) = T.card * (c ^ 2 * (N * (x ^ 2 * ((2 * j + 1) * w)) -
      2 * x * (y - x) + (y ^ 2 - x ^ 2) * N⁻¹)) := by
    linear_combination (T.card * c ^ 2 * N⁻¹) * cn.1 +
      (T.card * c ^ 2 * (N * x ^ 2 * ((2 * j + 1) * w) - 2 * x * (y - x))) * hinv
  have hcMulE1 := mul_le_mul_of_nonneg_left e1 hcPos.le
  have hcMulB := mul_le_mul_of_nonneg_left hB' hcPos.le
  have hcMulTest := mul_le_mul_of_nonneg_left test hcPos.le
  have key : N * (T.card * (c * x * (c * x * ((2 * j + 1) * w) + F)) - c * ((1 + η) * (x ^ 2 * w)) -
      Q) ≤ N * (c * J) := by
    linarith only [hcMulE1, hcMulB, hcMulTest, hCardExpand, hCardMul, hCardTermNonneg, hTotalLe, e2]
  exact le_of_mul_le_mul_left key hNPos

end AuxiliaryTheory.GrowthScaleModels.ElementaryShear
