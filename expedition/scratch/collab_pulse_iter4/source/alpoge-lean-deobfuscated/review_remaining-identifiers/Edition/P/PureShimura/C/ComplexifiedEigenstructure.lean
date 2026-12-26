/- Reading edition
Complexifies real matrices to study eigenvectors, proving conjugation and rank
compatibilities and constructing a square root of −1 in the generated algebra acting by
prescribed scalars on eigenspaces.
-/

import P.PureShimura.L.LieRepresentationLiftLemmas
import P.PureShimura.T.TensorPowerMinorPairings
import P.PureShimura.A.AnalyticMatrixPathsAndSpectralProjectors
import P.PureShimura.G.GaloisEquivariantMatrixDescent

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ComplexStructure
open Matrix Polynomial SubmoduleModel SubdataAndModularForms.A Topology
open W (reindexRat realSquareMatrix FrameworkConditions Pair)
open NormedSpace (exp)
variable {D : Datum2} {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z A B : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {g h : SquareMatrix D.n ℝ} {x y : Vec2 D.n ℝ}
def hcLe2 : SquareMatrix m ℝ →ₐ[ℝ] SquareMatrix m ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
theorem ofReal_map_injective : Function.Injective (hcLe2 (m := m)) := Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
theorem complexified_rat_fixed_by_ring_hom (σ : ℂ →+* ℂ) (c : SquareMatrix m ℚ) : (hcLe2 (realSquareMatrix c)).map σ = hcLe2 (realSquareMatrix c) := Matrix.ext fun i j => map_ratCast σ (c i j)
theorem complexify_mulVec_star (v : Vec2 m ℂ) : hcLe2 A *ᵥ star v = star (hcLe2 A *ᵥ v) := funext fun i => by simp [hcLe2, mulVec, dotProduct]
theorem complexify_mulVec_ofReal (v : Vec2 m ℝ) : hcLe2 A *ᵥ (fun i => (v i : ℂ)) = fun i => ((A *ᵥ v) i : ℂ) := funext fun i => by simp [hcLe2, mulVec, dotProduct]
theorem rank_cast_eq (c : SquareMatrix m ℚ) : (hcLe2 (realSquareMatrix c)).rank = c.rank ∧ (realSquareMatrix c).rank = c.rank :=
  ⟨LT.M.rank_map (algebraMap ℚ ℂ) c, LT.M.rank_map (algebraMap ℚ ℝ) c⟩
theorem growthRate {U : SquareMatrix m ℝ} (u : IsUnit U) (h : A * U = U * B) : A.rank = B.rank := by
  rw [← rank_mul_eq_left_of_isUnit_det U A ((isUnit_iff_isUnit_det U).1 u), h,
    rank_mul_eq_right_of_isUnit_det U B ((isUnit_iff_isUnit_det U).1 u)]
theorem mk {s : Finset ℂ} {P : ℂ → SquareMatrix m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, IsSpectralProjection (hcLe2 A) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0)
    {ε : ℂ → ℂ} (h : ∀ l ∈ s, ε l * ε l = -1) : ∃ u, (u ∈ Algebra.adjoin ℝ {A} ∧ u ^ 2 = -1) ∧
      ∀ l ∈ s, 0 < l.im → ∀ v, hcLe2 A *ᵥ v = l • v → hcLe2 u *ᵥ v = ε l • v := by
  obtain ⟨Q, k⟩ := rel (s := s) (ε := fun l => if 0 < l.im then ε l else starRingEnd ℂ (ε (starRingEnd ℂ l))) fun l a =>
    ⟨(hs l a).2.1, by rcases (hs l a).2.2.lt_or_gt with b | b <;> simp [b, b.not_gt]⟩
  have c : hcLe2 (aeval A Q) = aeval (hcLe2 A) (Q.map (algebraMap ℝ ℂ)) := by rw [aeval_map_algebraMap, aeval_algHom_apply]
  refine ⟨_, ⟨aeval_mem_adjoin_singleton ℝ A (p := Q), ofReal_map_injective ?_⟩, fun l a b v w => by rw [c, aeval_mulVec_eigen2 w, k l a]; simp [b]⟩
  rw [map_pow, map_neg, map_one, c, ← map_pow, ← mul_one (aeval _ _), ← s1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l a => ?_
  rw [ev (hs l a).1.1, eval_pow, k l a, ← neg_one_smul ℂ, sq]
  congr 1
  split_ifs
  exacts [h l a, by rw [← map_mul, h _ (hs l a).2.1, map_neg, map_one]]
variable (ρ) in
def local_rules : Vec2 D.n ℝ →ₗ[ℝ] SquareMatrix m ℂ := hcLe2.toLinearMap ∘ₗ rhoLinear ρ
variable (ρ z y) in
def centralizerSet : Set (SquareMatrix m ℂ) := {T ∈ Set.range (local_rules ρ) | Commute (hcLe2 (doubledPeriodMatrix ρ z y)) T}
variable (p : Pair D m ρ ψ a z t e)
include p
theorem commute_cast (i) : Commute (realSquareMatrix (e i)) (realSquareMatrix a) := Commute.map (p.inv i).2.2.2.2.2.1.symm ratMatrixToRealHom
theorem modular_uniform_below_budget (u : Lift ρ ψ a g A) : IsUnit A := .of_mul_eq_one _ (inv_mul_and_det p u).2.1
theorem adjoin_eq_ev (u : Lift ρ ψ a g A) {i} (h : B * A = A * realSquareMatrix (e i)) : Bᵀ * realSquareMatrix ψ = realSquareMatrix ψ * B := by
  refine (modular_uniform_below_budget p u).mul_right_cancel (((isUnit_transpose A).2 (modular_uniform_below_budget p u)).mul_left_cancel ?_)
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, h, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc Aᵀ, u.1, mul_assoc, h,
    ← mul_assoc, ← mul_assoc, u.1]
  simpa only [map_mul, ratMatrixToRealHom_transpose, realSquareMatrix_eq_cast] using congrArg ratMatrixToRealHom (p.inv i).2.2.2.2.1
theorem smul_up_eq_self (i) (v : Vec2 D.n ℝ) : Commute (rhoCombination ρ (realSquareMatrix (1 + t i) *ᵥ v)) (realSquareMatrix (e i)) := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (realSquareMatrix (e i)) ∘ₗ rhoLinear ρ)
    (LinearMap.mulLeft ℝ (realSquareMatrix (e i)) ∘ₗ rhoLinear ρ))).2 (Set.forall_mem_range.2 fun k => ?_) ((range_mulVecLin (realSquareMatrix (1 + t i))).le ⟨v, rfl⟩)
  have := Commute.map (((p.inv i).2.2.2.2.2.2 ((1 + t i).col k)).1 (funext fun j => congrFun₂
    (by rw [mul_add, mul_one, (p.inv i).2.1, add_comm] : t i * (1 + t i) = 1 + t i) j k)) ratMatrixToRealHom
  rwa [← realSquareMatrix_eq_cast, realSquareMatrix_sum_smul] at this
theorem exists_scaled_trace_projection (hy : y ∈ D.X) (totalVariationDistance : ∀ v ∈ D.pp y, (∀ i, reindexRat (t i) v = -v) → v = 0) (x : Vec2 D.n ℝ) : ∃ (w : Fin 2 → _) (k : _),
    x = w 0 + w 1 + k ∧ (∀ i, Commute (rhoCombination ρ (w i)) (realSquareMatrix (e i))) ∧ Commute (rhoCombination ρ k) (doubledPeriodMatrix ρ z y) := by
  have top : LinearMap.range (realSquareMatrix (1 + t 0)).mulVecLin ⊔ LinearMap.range (realSquareMatrix (1 + t 1)).mulVecLin ⊔
      LinearMap.range (1 + ad D.L ℝ y ^ 2).mulVecLin = ⊤ := by
    by_contra n
    obtain ⟨φ, hLeKer, f⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have d := L.killing_det_ne_zero (R := ℝ) (L.mem_periods_of_mem_domain hy)
    obtain ⟨v, hvMulVec⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) fun i => φ (Pi.single i 1)
    have hPhiRepr : ∀ x, φ x = x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [hvMulVec, dotProduct]
    have k : ∀ M : SquareMatrix D.n ℝ, (∀ x, (M *ᵥ x) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v = x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ M *ᵥ v) → (∀ x, φ ((1 + M) *ᵥ x) = 0) →
        M *ᵥ v = -v := fun M s h => eq_neg_of_add_eq_zero_right (eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero _ fun x => by
      rw [dotProduct_comm, mulVec_add, dotProduct_add, ← s, ← add_dotProduct, ← hPhiRepr, ← h x, add_mulVec, one_mulVec]))
    simp only [sup_le_iff] at f
    refine hLeKer (LinearMap.ext fun x => ?_)
    rw [hPhiRepr, totalVariationDistance v ⟨-(ad D.L ℝ y *ᵥ v), ?_⟩ fun i => k (realSquareMatrix (t i)) (fun x => ?_) fun x => ?_]
    · simp
    · rw [mulVecLin_apply, mulVec_neg, mulVec_mulVec, ← sq, k _ (fun x => by
        rw [sq, ← mulVec_mulVec, L.killing_ad_mulVec_left, L.killing_ad_mulVec_left, neg_neg, mulVec_mulVec v]) fun x => f.2 ⟨x, rfl⟩, neg_neg]
    · have s : realSquareMatrix (t i) * realSquareMatrix (t i) = 1 := by rw [realSquareMatrix_eq_cast, ← map_mul, (p.inv i).2.1, map_one]
      have c : ∀ x, ad D.L ℝ (realSquareMatrix (t i) *ᵥ x) = realSquareMatrix (t i) * ad D.L ℝ x * realSquareMatrix (t i) := fun x => by
        rw [show realSquareMatrix (t i) * ad D.L ℝ x = ad D.L ℝ (realSquareMatrix (t i) *ᵥ x) * realSquareMatrix (t i) from L.realMatrix_mul_ad_eq_ad_mul (p.inv i).1.2.2 x, mul_assoc, s, mul_one]
      rw [L.killing_eq_trace_ad_mul, L.killing_eq_trace_ad_mul, c, c, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
    · rw [realSquareMatrix_eq_cast, ← map_one ratMatrixToRealHom, ← map_add]
      fin_cases i
      exacts [f.1.1 ⟨x, rfl⟩, f.1.2 ⟨x, rfl⟩]
  obtain ⟨_, h, _, ⟨k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := x)))
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨![_, _], _, rfl, Fin.forall_fin_two.2 ⟨smul_up_eq_self p 0 u, smul_up_eq_self p 1 v⟩, commute_doubledPeriodMatrix p (commute_productMultiplicity_a p _) (sub_eq_zero.1 ((productMultiplicity_ad p y _).symm.trans ?_)).symm⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_add, mul_one, ← pow_succ', (L.mem_periods_of_mem_domain hy).1, add_neg_cancel, zero_mulVec, rho_linear_apply, map_zero]
theorem eigenvector_eq_zero (k : IsPositiveDefiniteAt ρ ψ z y) {c : ℝ} (c0 : c ≠ 0) {v : Vec2 m ℝ} (h : realSquareMatrix a *ᵥ v = c • v) : v = 0 := by_contra fun n => by
  have := k.dotProduct_mulVec_pos n
  have s : (realSquareMatrix a *ᵥ v) ⬝ᵥ (realSquareMatrix ψ * expPeriod ρ z y) *ᵥ v = -(v ⬝ᵥ (realSquareMatrix ψ * expPeriod ρ z y) *ᵥ realSquareMatrix a *ᵥ v) := by
    rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, transpose_mul_form_neg p, neg_mul, mul_assoc,
      (commute_copyTailWeight p (.refl _) (commute_productMultiplicity_a p y).symm).eq, mul_assoc, neg_mulVec, dotProduct_neg]
  rw [h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, self_eq_neg, mul_eq_zero] at s
  exact this.ne' (s.resolve_left c0)
theorem diagonal_equalizer_stable (hy : y ∈ D.X) (u : g ∈ FrameworkConditions D) (v : g *ᵥ y = y) : ∃ B, Lift ρ ψ a g B ∧ hcLe2 B ∈ Submonoid.closure (exp '' centralizerSet ρ z y) := by
  refine induction_of_connected (P := fun g => ∃ B, Lift ρ ψ a g B ∧ hcLe2 B ∈ Submonoid.closure (exp '' centralizerSet ρ z y)) ((fourPermutations D).2.2.2.2 y hy).2.1
    (Set.sep_subset _ _) ⟨one_mem_component, one_mulVec _⟩ (((rhoLinear ρ).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually
    (eventually_commute_of_commute_exp (doubledPeriodMatrix ρ z y))) (fun g a x o b => ?_) ⟨1, one7, by rw [map_one]; exact one_mem _⟩ g ⟨u, v⟩
  have c : Commute (doubledPeriodMatrix ρ z y) (rhoCombination ρ x) := o (by
    have := lift_mul_doubledPeriodMatrix p (lift_exp_ad p x) y
    rw [show exp (ad D.L ℝ x) *ᵥ y = y by simpa only [← mulVec_mulVec, a.2] using b.2] at this; exact this.symm)
  have k : ∀ x, Commute (doubledPeriodMatrix ρ z y) (rhoCombination ρ x) → hcLe2 (exp (rhoCombination ρ x)) ∈ Submonoid.closure (exp '' centralizerSet ρ z y) := fun x c => by
    open scoped Matrix.Norms.Operator in
    exact Submonoid.subset_closure ⟨_, ⟨⟨x, rfl⟩, c.map hcLe2⟩,
      (NormedSpace.map_exp hcLe2 hcLe2.toLinearMap.continuous_of_finiteDimensional _).symm⟩
  exact ⟨fun ⟨_, u, v⟩ => ⟨_, mul24 (lift_exp_ad p x) u, by rw [map_mul]; exact mul_mem (k x c) v⟩, fun ⟨_, u, v⟩ => ⟨_, by
    simpa only [← mul_assoc, L.ad_neg, mul_eq_one_comm.1 (L.exp_mul_exp_neg (ad D.L ℝ x)), one_mul] using mul24 (lift_exp_ad p (-x)) u, by
    rw [map_mul]; exact mul_mem (k _ (by rw [rho_linear_apply, map_neg]; exact c.neg_right)) v⟩⟩
theorem change_support_weight_bound (hy : y ∈ D.X) (ty : ∀ i, reindexRat (t i) y = y) (totalVariationDistance : ∀ v ∈ D.pp y, (∀ i, reindexRat (t i) v = -v) → v = 0) {s : Finset ℂ}
    {P : ℂ → SquareMatrix m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, IsSpectralProjection (hcLe2 (realSquareMatrix a)) l (P l) ∧ ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, σ l = l') {l₀ l : ℂ}
    (h₀ : l₀ ∈ s) (d : ∀ i, (hcLe2 (doubledPeriodMatrix ρ z y) * (P l₀ * hcLe2 (realSquareMatrix (e i)))).trace ≠ (hcLe2 (doubledPeriodMatrix ρ z y) * (P l₀ * hcLe2 (realSquareMatrix (e (i + 1))))).trace)
    (i) (h : l ∈ s) : ∃ ε : ℂ, ε * ε = -1 ∧ ∀ B ∈ Submonoid.closure (exp '' centralizerSet ρ z y), Commute B (hcLe2 (realSquareMatrix a)) → ∃ v, v ≠ 0 ∧
      hcLe2 (realSquareMatrix a) *ᵥ v = l • v ∧ hcLe2 (realSquareMatrix (e i)) *ᵥ v = v ∧ hcLe2 (doubledPeriodMatrix ρ z y) *ᵥ v = ε • v ∧ hcLe2 (realSquareMatrix (e (i + 1))) *ᵥ B *ᵥ v = 0 := by
  have hIdem : ∀ i, hcLe2 (realSquareMatrix (e i)) * hcLe2 (realSquareMatrix (e i)) = hcLe2 (realSquareMatrix (e i)) := fun i => by rw [← map_mul, realSquareMatrix_eq_cast, ← map_mul, (p.inv i).2.2.2.1]
  have hCommAux := fun l h i => (hs l h).1.stabilizer_proj_eq_of_cond_indep ((commute_cast p i).map hcLe2)
  have id : ∀ l ∈ s, ∀ i, P l * hcLe2 (realSquareMatrix (e i)) * (P l * hcLe2 (realSquareMatrix (e i))) = P l * hcLe2 (realSquareMatrix (e i)) := fun l h i => by
    rw [(hCommAux l h i).mul_mul_mul_comm, hIdem, (hs l h).1.mul (hs l h).1]
  have mv : ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, ∀ i, (P l * hcLe2 (realSquareMatrix (e i))).map σ = P l' * hcLe2 (realSquareMatrix (e i)) := fun l' h' =>
    ((hs l h).2 l' h').imp fun σ k i => by
      subst k; rw [Matrix.map_mul, complexified_rat_fixed_by_ring_hom, ((hs l h).1.map σ (complexified_rat_fixed_by_ring_hom σ a)).eq (hs _ h').1]
  have tr : ∀ i, (s.card : ℂ) * (P l * hcLe2 (realSquareMatrix (e i))).trace = (e 0).rank := fun i => by
    rw [show (e 0).rank = (e i).rank by fin_cases i; exacts [rfl, p.cross.1], ← (rank_cast_eq _).1, ← exists_supported_translate_relation (hIdem i), ← nsmul_eq_mul,
      ← Finset.sum_const]
    conv_rhs => rw [← one_mul (hcLe2 _), ← s1, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun l' h' => by
      obtain ⟨σ, k⟩ := mv l' h'
      rw [exists_supported_translate_relation (id l h i), exists_supported_translate_relation (id l' h' i), ← k, LT.M.rank_map]
  have hCommute : ∀ i, Commute (doubledPeriodMatrix ρ z y) (realSquareMatrix (e i)) := fun i => (commute_doubledPeriodMatrix p (commute_cast p i) (by
    have := (smul_up_eq_self p i ((2 : ℝ)⁻¹ • y)).symm
    rwa [realSquareMatrix_eq_cast (1 + _), map_add, map_one, mulVec_smul, add_mulVec, one_mulVec, show ratMatrixToRealHom (t i) *ᵥ y = y from ty i, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero] at this)).symm
  have cp : ∀ l ∈ s, ∀ i T, Commute T (realSquareMatrix a) → Commute T (realSquareMatrix (e i)) → Commute (hcLe2 T) (P l * hcLe2 (realSquareMatrix (e i))) := fun l h i T u v =>
    ((hs l h).1.stabilizer_proj_eq_of_cond_indep (u.map hcLe2)).mul_right (v.map hcLe2)
  have ja := (commute_doubledPeriodMatrix p (.refl _) (commute_productMultiplicity_a p y).symm).symm
  obtain ⟨σ, k⟩ := mv l₀ h₀
  have V := exists_fixed_vector_annihilated (local_rules ρ) (fun x y => ⟨_, (congrArg hcLe2 (productMultiplicity_ad p x y)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩) σ
    (fun k => by change (hcLe2 (rhoCombination ρ _)).map σ = hcLe2 (rhoCombination ρ _); rw [productMultiplicity_single, complexified_rat_fixed_by_ring_hom]) (id l h i) (id l h (i + 1))
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h)) ((tr i).trans (tr _).symm)) (j := hcLe2 (doubledPeriodMatrix ρ z y))
  simp only [k] at V
  obtain ⟨ε, e1, e2⟩ := signOf (S := centralizerSet ρ z y) (fun _ ⟨⟨x, u⟩, v⟩ => ⟨v, fun t => ⟨⟨t • x, u ▸ map_smul _ t x⟩, v.smul_right t⟩⟩) (id l h i)
    (cp l h i _ ja (hCommute i)) (by
      rw [← (hCommAux l h i).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sq, show doubledPeriodMatrix ρ z y ^ 2 * _ = _ from (p.two i y hy (ty i)).1,
        map_neg, neg_mul]) (cp l h _ _ ja (hCommute _)) fun B b => V (cp l₀ h₀ _ _ ja (hCommute _)) (cp l₀ h₀ _ _ ja (hCommute _)) (d i) (fun x => by
      obtain ⟨w, c, rfl, u, v⟩ := exists_scaled_trace_projection p hy totalVariationDistance x
      exact ⟨w (i + 1), c, w i, by fin_cases i <;> simp <;> abel, cp l₀ h₀ _ _ (commute_productMultiplicity_a p _) (u _), v.map hcLe2,
        cp l₀ h₀ _ _ (commute_productMultiplicity_a p _) (u _)⟩) B (Submonoid.closure_mono (Set.image_mono (Set.sep_subset _ _)) b)
  refine ⟨ε, e1, fun B b c => (e2 B b).imp fun v ⟨v0, v1, v2, v3⟩ => ⟨v0, ?_, ?_, v2, ?_⟩⟩
  · rw [← v1, mulVec_mulVec, ← mul_assoc, (hs l h).1.1, smul_mul_assoc, smul_mulVec]
  · rw [← v1, mulVec_mulVec, ← (hCommAux l h i).eq, ← mul_assoc, hIdem]
  · rwa [← (hCommAux l h _).eq, ← mulVec_mulVec, mulVec_mulVec v, ← ((hs l h).1.stabilizer_proj_eq_of_cond_indep c).eq, ← mulVec_mulVec, ← v1, mulVec_mulVec v,
      ← mul_assoc, (hs l h).1.mul (hs l h).1, v1] at v3
end PureShimura2.ModularFunctionBounds.ComplexStructure
