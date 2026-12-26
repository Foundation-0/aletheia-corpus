/- Reading edition
Builds a Galois-stable commutative subspace T from conjugated root data and shows it acts
by weights. Weight-vector pairs then span blocks whose dimension is three times their
intersection with T.
-/

import P.PureShimura.G.GaloisSpansAndRationalParts
import P.PureShimura.R.ReductionModPFrameworkForThetaCoordinates
import P.PureShimura.G.GaloisActionOnRationalTori
import P.PureShimura.C.CentralizerKillingOrthogonality

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.normProduct.RealRootApproximation
open Matrix PureShimura2.LT PureShimura2.LT.A PureShimura2.Lie PureShimura2.L Complex Submodule
open Module (finrank)
open Top (TriBits FrameReduction)
variable {D : Datum2} {E : TriBits} (p : FrameReduction D E) {V : Submodule ℂ (Vec2 D.n ℂ)} {t x y : Vec2 D.n ℂ} {i j : Fin p.m} {σ : IsIntegralAutomorph}

theorem realPeriodCoords (d : i ≠ j) (a : x ∈ degreeBlock (p.U i)) (b : y ∈ degreeBlock (p.U j)) : B D.L x y = 0 := bracket_mem_of_complexSpan (V := ⊥) (fun u c w e => by
  rw [← rat_cast_ad_mulVec, mem_centralizer_iff2.1 (p.sum.2 j i d.symm e) u c]; exact funext fun _ => Rat.cast_zero) a b
theorem mem_of_degreeBlock_le (h : ∀ j, degreeBlock (p.U j) ≤ V) (x) : x ∈ V :=
  degreeBlock_le_iff2.2 (fun _ m => iSup_le (a := reindexRat V) (fun j _ c => h j (cast_mem_complexSpan_iff.2 c)) (p.sum.1.ge m)) (Top.U.mem_degreeBlock_top x)
theorem bracket_mem_component (j) (x) : ∀ y ∈ W (p.P j), B D.L x y ∈ W (p.P j) := mem_transporter_iff.1 (mem_of_degreeBlock_le p (fun i u a => mem_transporter_iff.2 fun y b => by
  obtain rfl | d := eq_or_ne i j
  exacts [defectIdeal _ a b, base_point_mem_domain (realPeriodCoords p d a (generated_le_block _ b))]) x)
theorem coordValue (j σ i) : S σ ((p.P j).e i) ∈ degreeBlock (p.U j) := (p.P j).gen.1.2 σ i
theorem eq_zero_of_bracket_eq_zero (h : ∀ j σ i, B D.L x (S σ ((p.P j).e i)) = 0) : x = 0 := eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun y =>
  (LinearMap.mem_ker.1 (mem_of_degreeBlock_le p (V := LinearMap.ker (B D.L x)) (fun j => A.gen _ (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (map_log_jacobian_det x u v).trans (by rw [a, b]; simp)) (h j)) y)).trans (zero_mulVec _).symm)
theorem all (h : ∀ j σ, ∀ x ∈ W (p.P j), S σ x ∈ V) (x) : x ∈ V := mem_of_degreeBlock_le p (fun j => by
  have k : ∀ u, hbMem (W (p.P j)) ≤ (hbMem (W (p.P j))).comap (B D.L u) := fun u => galoisSpan_le fun σ y c => by
    rw [mem_comap, bracket_conj_eq]; exact conj_mem_galoisSpan σ (bracket_mem_component p j _ y c)
  exact (A.gen (p.P j) (W := hbMem (W (p.P j))) (fun u _ y b => show B D.L u y ∈ _ from k u b) fun σ i => conj_mem_galoisSpan σ (e_mem_generated i)).trans
    (galoisSpan_le (h j))) x
def T : Submodule ℂ (Vec2 D.n ℂ) := ⨅ (j) (σ) (i), (ℂ ∙ S σ ((p.P j).e i)).comap ((B D.L).flip (S σ ((p.P j).e i)))
theorem mem_torus_iff : t ∈ T p ↔ ∀ j σ i, ∃ a : ℂ, a • S σ ((p.P j).e i) = B D.L t (S σ ((p.P j).e i)) := by
  simp [T, mem_iInf, mem_span_singleton]
theorem torus_galois_stable : isGaloisStable (T p) := fun ρ t h => (mem_torus_iff p).2 fun j σ i =>
  let ⟨a, e⟩ := (mem_torus_iff p).1 h j (σ.trans ρ.symm) i
  ⟨ρ a, by rw [← galoisMap_galoisMap_symm ρ (S σ _), ← galoisMap_bracket, ← galoisMap_smul, galoisMap_galoisMap ρ.symm, e]⟩
theorem basepoint_mem_torus : permutationTags D.y₀ ∈ T p := (mem_torus_iff p).2 fun _ σ i => ⟨_, (third_joint_of_generation_and_bounds _ σ i).symm⟩
theorem coroot_mem_torus (j k) : coroot2 (p.P j) k ∈ T p := (mem_torus_iff p).2 fun i σ l => by
  have m : coroot2 (p.P j) k ∈ W (p.P j) := bracket_mem_generated (e_mem_generated k) (f_mem_generated k)
  obtain rfl | d := eq_or_ne j i
  · by_cases q : A.Place2 E σ (.refl ℂ)
    · exact (conj_preserves_or_negates_weight p.cm q).elim (fun h => ⟨_, ((h _ _ (e_isWeightVector _ l)).2 k).symm⟩) fun h => ⟨_, ((h _ _ (e_isWeightVector _ l)).2 k).symm⟩
    · exact ⟨0, (zero_smul _ _).trans ((degree_blockSum_ge _).stabilizer_proj_eq_of_cond_indep (p.bounded_equiv_of_indep_specialization j).1 (fun z => q z.symm) m (e_mem_generated l)).symm⟩
  · exact ⟨0, (zero_smul _ _).trans (realPeriodCoords p d (generated_le_block _ m) (coordValue p i σ l)).symm⟩
variable {p}
theorem bracket_eq_zero_of_mem_torus (a : t ∈ T p) (b : x ∈ T p) : B D.L t x = 0 := eq_zero_of_bracket_eq_zero p fun j σ i => by
  obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro ((mem_torus_iff p).1 a j σ i) ((mem_torus_iff p).1 b j σ i)
  have := map_log_jacobian_det (L := D.L) t x (S σ ((p.P j).e i))
  rw [← e, ← e', map_smul, map_smul, ← e, ← e', smul_comm] at this
  exact (add_eq_right.1 this.symm)
theorem mem_torus_of_commutes (h : ∀ t ∈ T p, B D.L t x = 0) : x ∈ T p := (mem_torus_iff p).2 fun j σ i => by
  obtain ⟨q, R⟩ := exists_finite_fiber_values D.mem (bracket_mem_component p j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S σ.symm x) ((p.P j).e i)) (by simp) (e_isWeightVector _ i) ((degree_blockSum_ge _).e0 i)
    ⟨bracket_mem_component p j _ _ (e_mem_generated i), fun k => by
      rw [map_log_jacobian_det, (e_isWeightVector _ i).2, map_smul, bracket_conj_eq, h _ (torus_galois_stable p _ _ (coroot_mem_torus p j k)), map_zero, map_zero, LinearMap.zero_apply, zero_add]⟩
  exact ⟨σ c, by rw [bracket_conj_eq, ← e, galoisMap_smul]⟩
theorem torus_acts_by_weights (a : t ∈ T p) (j) : ∃ c : Fin (p.r j) → ℂ, ∀ v x, IsWeightVector (p.P j) v x → B D.L t x = (∑ k, v k * c k) • x := by
  choose c e using (mem_torus_iff p).1 a j
  exact ⟨_, fun v x h => h.tor (fun i => (e (.refl ℂ) i).symm) fun i => ⟨c (powAct.trans (.refl ℂ)) i, by
    rw [show (p.P j).f i = _ from (degree_blockSum_ge _).IsBoundedIntegral i (.refl ℂ), map_smul, ← e, smul_comm]⟩⟩
theorem killing_orthogonal_of_weight_sum_ne_zero {a b : ℂ} (h : B D.L t x = a • x) (h' : B D.L t y = b • y) (d : a + b ≠ 0) : x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ y = 0 := by
  have := killing_ad_mulVec_left (L := D.L) t x y
  rw [← bracket_apply, ← bracket_apply, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left d

def complex_rho_grade_two_blocks (x : Vec2 D.n ℂ) : Fin 2 → Vec2 D.n ℂ := ![x, S powAct x]
def complex_rho_grade_one_blocks (x : Vec2 D.n ℂ) (_ : Fin 1) : Vec2 D.n ℂ := B D.L x (S powAct x)
abbrev hTwoLeX2 (x : Vec2 D.n ℂ) := hbMem (Set.range (complex_rho_grade_two_blocks x))
abbrev gradeOneOrbit (x : Vec2 D.n ℂ) := hbMem (Set.range (complex_rho_grade_one_blocks x))
theorem bracket_mem_span_gradeOne {a b} (c : a ∈ span ℂ (Set.range (complex_rho_grade_two_blocks x))) (e : b ∈ span ℂ (Set.range (complex_rho_grade_two_blocks x))) : B D.L a b ∈ span ℂ (Set.range (complex_rho_grade_one_blocks x)) := by
  have t : B D.L x (S powAct x) ∈ span ℂ (Set.range (complex_rho_grade_one_blocks x)) := subset_span ⟨0, rfl⟩
  obtain ⟨⟨r, rfl⟩, s, rfl⟩ := And.intro ((mem_span_range_iff_exists_fun ℂ).1 c) ((mem_span_range_iff_exists_fun ℂ).1 e)
  simp only [Fin.sum_univ_two, show complex_rho_grade_two_blocks x 0 = x from rfl, show complex_rho_grade_two_blocks x 1 = S powAct x from rfl, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, bracket_self, bracket_antisymm (S powAct x) x, smul_zero, zero_add, add_zero]
  exact add_mem (smul_mem _ _ (smul_mem _ _ (neg_mem t))) (smul_mem _ _ (smul_mem _ _ t))
theorem sup_le_of_mem (s : isGaloisStable V) (a : x ∈ V) (b : B D.L x (S powAct x) ∈ V) : hTwoLeX2 x ⊔ gradeOneOrbit x ≤ V :=
  sup_le (fun _ => map_mem_of_galoisSpan .id fun σ => Fin.forall_fin_two.2 ⟨s σ _ a, s σ _ (s powAct _ a)⟩) fun _ => map_mem_of_galoisSpan .id fun σ _ => s σ _ b
theorem triple_span_galois_stable : isGaloisStable (hTwoLeX2 x ⊔ gradeOneOrbit x) := fun σ w a => by
  obtain ⟨u, b, c, d, rfl⟩ := mem_sup.1 a
  rw [map_add]
  exact add_mem_sup (galoisSpan_stable σ u b) (galoisSpan_stable σ c d)
section
variable {v : Fin (p.r j) → ℤ} (h : IsWeightVector (p.P j) v x)
include h
theorem levelProduct : ∀ i, ∃ u, (u = v ∨ u = -v) ∧ IsWeightVector (p.P j) u (complex_rho_grade_two_blocks x i) := Fin.forall_fin_two.2 ⟨⟨_, .inl rfl, h⟩, _, .inr rfl, h.powAct⟩
theorem hgZero2 (i) : complex_rho_grade_two_blocks x i ∈ W (p.P j) := (levelProduct h i).choose_spec.2.1
theorem grade_two_mem_component (i) : complex_rho_grade_one_blocks x i ∈ W (p.P j) := bracket_mem_generated h.1 h.powAct.1
theorem exists_eigenvalue_bracket (a : t ∈ T p) (σ i) : ∃ c : ℂ, B D.L t (S σ (complex_rho_grade_two_blocks x i)) = c • S σ (complex_rho_grade_two_blocks x i) :=
  let ⟨_, e⟩ := torus_acts_by_weights (torus_galois_stable p σ.symm t a) j
  ⟨_, by rw [bracket_conj_eq, e _ _ (levelProduct h i).choose_spec.2, galoisMap_smul]⟩
theorem gammaOrbit_le_torus : gradeOneOrbit x ≤ T p := fun _ => map_mem_of_galoisSpan .id fun σ _ => torus_galois_stable p σ _ (mem_torus_of_commutes fun t a => by
  obtain ⟨c, e⟩ := torus_acts_by_weights a j
  rw [complex_rho_grade_one_blocks, map_log_jacobian_det, e _ _ h, e _ _ h.powAct]; simp)
theorem torus_bracket_preserves_triple_span (t) (a : t ∈ T p) : ∀ w ∈ hTwoLeX2 x ⊔ gradeOneOrbit x, B D.L t w ∈ hTwoLeX2 x ⊔ gradeOneOrbit x := fun w b => by
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 b
  rw [map_add, bracket_eq_zero_of_mem_torus a (gammaOrbit_le_torus h e), add_zero]
  refine mem_sup_left (map_mem_of_galoisSpan (B D.L t) (fun σ i => ?_) c)
  obtain ⟨c, e⟩ := exists_eigenvalue_bracket h a σ i
  rw [e]
  exact smul_mem _ c (conj_mem_galoisSpan σ ⟨i, rfl⟩)
variable (v0 : v ≠ 0)
include v0
theorem disjoint_center : hTwoLeX2 x ⊓ T p = ⊥ := eq_bot_iff.2 fun w a => auxNode D.mem (torus_galois_stable p powAct) (fun w b => base_point_mem_domain (bracket_eq_zero_of_mem_torus (basepoint_mem_torus p) b)) w a.2 fun t b => by
  obtain ⟨l, hlNeZero2⟩ := exists_vecMul_ne_zero (p.P j) v0
  rw [← toBilin'_apply']
  refine map_mem_of_galoisSpan ((toBilin' (killingMatrix2 D.L ℂ)).flip t) (N := ⊥) (fun σ i => ?_) a.1
  obtain ⟨u, c, e⟩ := levelProduct h i
  show toBilin' (killingMatrix2 D.L ℂ) (S σ (complex_rho_grade_two_blocks x i)) t = 0
  rw [toBilin'_apply']
  refine killing_orthogonal_of_weight_sum_ne_zero (t := S σ (coroot2 (p.P j) l)) (by rw [← galoisMap_bracket, e.2, galoisMap_smul]) ((bracket_eq_zero_of_mem_torus (torus_galois_stable p σ _ (coroot_mem_torus p j l)) b).trans (zero_smul ℂ t).symm) ?_
  rcases c with rfl | rfl <;> simpa [neg_vecMul] using hlNeZero2
variable (x0 : x ≠ 0)
include x0
theorem hFactors3 (σ) (a : A.Place2 E σ (.refl ℂ)) (i) : S σ (complex_rho_grade_two_blocks x i) ∈ span ℂ (Set.range (complex_rho_grade_two_blocks x)) := by
  obtain ⟨q, R⟩ := exists_finite_fiber_values D.mem (bracket_mem_component p j)
  have hEigenSpan : ∀ u y, u = v ∨ u = -v → IsWeightVector (p.P j) u y → y ∈ span ℂ (Set.range (complex_rho_grade_two_blocks x)) := by
    rintro _ y (rfl | rfl) a
    · obtain ⟨c, rfl⟩ := R.line _ _ _ v0 h x0 a
      exact smul_mem _ c (subset_span ⟨0, rfl⟩)
    · obtain ⟨c, rfl⟩ := R.line _ _ _ (neg_ne_zero.2 v0) h.powAct (galoisMap_ne_zero x0) a
      exact smul_mem _ c (subset_span ⟨1, rfl⟩)
  obtain ⟨u, b, c⟩ := levelProduct h i
  exact (conj_preserves_or_negates_weight p.cm a).elim (fun e => hEigenSpan _ _ b (e _ _ c)) fun e => hEigenSpan _ _ (b.symm.imp neg_eq_iff_eq_neg.2 (congrArg _)) (e _ _ c)
theorem bracket_mem_sup : ∀ t ∈ hTwoLeX2 x ⊔ gradeOneOrbit x, ∀ w ∈ hTwoLeX2 x ⊔ gradeOneOrbit x, B D.L t w ∈ hTwoLeX2 x ⊔ gradeOneOrbit x := fun t a w b => by
  obtain ⟨u, c, t, e, rfl⟩ := mem_sup.1 a
  rw [map_add, LinearMap.add_apply]
  refine add_mem ?_ (torus_bracket_preserves_triple_span h t (gammaOrbit_le_torus h e) w b)
  obtain ⟨u', c', w, e', rfl⟩ := mem_sup.1 b
  rw [map_add, bracket_antisymm u w]
  refine add_mem (mem_sup_right (map_mem_of_galoisSpan (B D.L u) (fun ρ k => map_mem_of_galoisSpan ((B D.L).flip (S ρ (complex_rho_grade_two_blocks x k))) (fun σ i => ?_) c) c'))
    (neg_mem (torus_bracket_preserves_triple_span h w (gammaOrbit_le_torus h e') u (mem_sup_left c)))
  rw [LinearMap.flip_apply, bracket_conj_eq, galoisMap_galoisMap]
  by_cases c : A.Place2 E (σ.trans ρ.symm) (.refl ℂ)
  · exact conj_span_mem_galoisSpan ρ (bracket_mem_span_gradeOne (hFactors3 h v0 x0 _ c i) (subset_span ⟨k, rfl⟩))
  · exact base_point_mem_domain ((congrArg (S ρ) ((degree_blockSum_ge _).stabilizer_proj_eq_of_cond_indep (p.bounded_equiv_of_indep_specialization j).1 c (hgZero2 h i) (hgZero2 h k))).trans (map_zero _))
theorem hK6 : B D.L x (S powAct x) ≠ 0 := fun z => by
  obtain ⟨l, hlNeZero2⟩ := exists_vecMul_ne_zero (p.P j) v0
  refine x0 (auxNode D.mem (W := span ℂ (Set.range (complex_rho_grade_two_blocks x))) (fun w => semilinear_map_mem_of_span (S powAct) (hFactors3 h v0 x0 powAct fun _ _ => id))
    (fun w => semilinear_map_mem_of_span (B D.L (permutationTags D.y₀)) fun i => ?_) x (subset_span ⟨0, rfl⟩) fun w a => ?_)
  · obtain ⟨c, e : B D.L _ (complex_rho_grade_two_blocks x i) = c • complex_rho_grade_two_blocks x i⟩ := exists_eigenvalue_bracket h (basepoint_mem_torus p) (.refl ℂ) i
    rw [e]
    exact smul_mem _ c (subset_span ⟨i, rfl⟩)
  rw [← toBilin'_apply']
  refine semilinear_map_mem_of_span (toBilin' (killingMatrix2 D.L ℂ) x) (N := ⊥) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) a <;> rw [mem_bot, toBilin'_apply']
  · exact killing_orthogonal_of_weight_sum_ne_zero (h.2 l) (h.2 l) (add_self_eq_zero.not.2 hlNeZero2)
  · have := killing_ad_mulVec_left (L := D.L) x (coroot2 (p.P j) l) (S powAct x)
    rw [← bracket_apply, ← bracket_apply, bracket_antisymm, h.2, z, mulVec_zero, dotProduct_zero, neg_dotProduct, neg_inj, smul_dotProduct] at this
    exact (smul_eq_zero.1 this).resolve_left hlNeZero2
theorem hErr2 : finrank ℂ ↥(hTwoLeX2 x ⊔ gradeOneOrbit x) = 3 * finrank ℂ ↥((hTwoLeX2 x ⊔ gradeOneOrbit x) ⊓ T p) := by
  obtain ⟨q, R⟩ := exists_finite_fiber_values D.mem (bracket_mem_component p j)
  obtain ⟨d, hDim⟩ := R.dim D.mem (p.bounded_equiv_of_indep_specialization j).1 p.cm
  obtain ⟨l, hlNeZero2⟩ := exists_vecMul_ne_zero (p.P j) v0
  have d2 := hDim 2 (complex_rho_grade_two_blocks x) (LinearIndependent.pair_iff.2 fun a b e => by
    have := congrArg (B D.L (coroot2 (p.P j) l)) e
    rw [map_add, map_smul, map_smul, h.2, h.powAct.2, map_zero, smul_comm a, smul_comm b, eq_neg_of_add_eq_zero_right e, smul_neg,
      ← neg_smul, ← add_smul, smul_smul, smul_eq_zero_iff_left x0, mul_eq_zero] at this
    obtain rfl := this.resolve_left (by simpa [neg_vecMul] using hlNeZero2)
    exact ⟨rfl, Or.resolve_right (by simpa using e) (galoisMap_ne_zero (σ := powAct) x0)⟩) (hgZero2 h) (hFactors3 h v0 x0)
  have d1 := hDim 1 (complex_rho_grade_one_blocks x) (linearIndependent_unique_iff.2 (hK6 h v0 x0)) (grade_two_mem_component h) fun σ a _ => by
    rw [complex_rho_grade_one_blocks, galoisMap_bracket]; exact bracket_mem_span_gradeOne (hFactors3 h v0 x0 σ a 0) (hFactors3 h v0 x0 σ a 1)
  have := finrank_sup_add_finrank_inf_eq (hTwoLeX2 x) (gradeOneOrbit x)
  rw [eq_bot_iff.2 ((inf_le_inf_left _ (gammaOrbit_le_torus h)).trans (disjoint_center h v0).le), finrank_bot, d1, d2] at this
  rw [sup_comm, sup_inf_assoc_of_le _ (gammaOrbit_le_torus h), disjoint_center h v0, sup_bot_eq, sup_comm, d1]
  omega
theorem bracket_eq_zero_of_pairing_zero {q} (R : ComponentProjection (p.P j) q) (z : v ⬝ᵥ (p.P j).μ σ = 0) (a : y ∈ hTwoLeX2 x ⊔ gradeOneOrbit x) : B D.L (S σ.symm (permutationTags D.y₀)) (q *ᵥ y) = 0 := by
  have o : ∀ {ι : Type} {g : ι → _} {y}, (∀ i, g i ∈ W (p.P j)) → (∀ ρ, A.Place2 E ρ (.refl ℂ) → ∀ i,
      B D.L (S σ.symm (permutationTags D.y₀)) (S ρ (g i)) = 0) → y ∈ hbMem (Set.range g) → B D.L (S σ.symm (permutationTags D.y₀)) (q *ᵥ y) = 0 := fun a b =>
    map_mem_of_galoisSpan (B D.L (S σ.symm (permutationTags D.y₀)) ∘ₗ q.mulVecLin) (N := ⊥) fun ρ i => by
      rw [mem_bot, LinearMap.comp_apply, mulVecLin_apply]
      by_cases e : A.Place2 E ρ (.refl ℂ)
      · rw [R.id _ ((degree_blockSum_ge _).galoisMap_mem_generated p.cm e (a i)), b ρ e]
      · rw [R.agreeOff D.mem (p.bounded_equiv_of_indep_specialization j).1 e (a i), map_zero]
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 a
  rw [mulVec_add, map_add, o (grade_two_mem_component h) (fun ρ _ i => bracket_eq_zero_of_mem_torus (torus_galois_stable p _ _ (basepoint_mem_torus p)) (gammaOrbit_le_torus h (conj_mem_galoisSpan ρ ⟨i, rfl⟩))) e, add_zero]
  refine o (hgZero2 h) (fun ρ e i => semilinear_map_mem_of_span (B D.L _) (N := ⊥) (fun i => ?_) (hFactors3 h v0 x0 ρ e i)) c
  obtain ⟨u, b, c⟩ := levelProduct h i
  rw [mem_bot, ← galoisMap_symm_galoisMap σ (complex_rho_grade_two_blocks x i), ← galoisMap_bracket, c.third_joint_of_generation_and_bounds p.cm, show u ⬝ᵥ (p.P j).μ σ = 0 by rcases b with rfl | rfl <;> simp [z], Int.cast_zero,
    mul_zero, zero_smul, map_zero]
omit v0 in
theorem hCompact2 (al : p.everyAtom) (mem_roots_map_of_eval_eq_zero : LocalChartData3 (p.A j) v) : ∃ τ, v ⬝ᵥ (p.P j).μ τ = 0 := by
  obtain ⟨_, ⟨τ, rfl⟩, c, e⟩ := exists_even_pairing (𝓜 := Set.range (p.P j).μ) (p.P j).isActiveSlot.1 (p.bounded_equiv_of_indep_specialization j).2.1 (p.bounded_equiv_of_indep_specialization j).2.2.1 ⟨_, powAct, rfl⟩
    (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩) mem_roots_map_of_eval_eq_zero
  obtain ⟨m, m1, hMemSpec⟩ := norm_charpoly_root_le D.mem (galoisMap_ne_zero x0) (h.third_joint_of_generation_and_bounds p.cm τ)
  have := Int.cast_injective (mul_left_cancel₀ I_ne_zero hMemSpec)
  have := abs_le.1 m1
  exact ⟨τ, by omega⟩
end
theorem eq_zero_of_nilpotent_annihilated {q u} (R : ComponentProjection (p.P j) q) (z : B D.L (S σ.symm (permutationTags D.y₀)) (q *ᵥ A.ratVecToComplex u) = 0) (a : u ∈ p.U j)
    (hNilpotent5 : IsNilpotent (ad D.L ℚ u)) : u = 0 := by
  have hBilinZero : ∀ w ∈ W (p.P j), B D.L (A.ratVecToComplex u - q *ᵥ A.ratVecToComplex u) w = 0 := fun w b => by
    rw [bracket_antisymm, map_sub, ← R.stabilizer_proj_eq_of_cond_indep, R.id _ (by rw [bracket_antisymm]; exact neg_mem (bracket_mem_component p j _ w b)), sub_self, neg_zero]
  have pl : A.Place2 E ((σ.trans powAct).trans σ.symm) (.refl ℂ) := fun c d e => σ.symm_apply_eq.2
    (((p.cm.2.2 σ c d).2.symm.trans (congrArg σ e) :))
  obtain ⟨w, hw⟩ := real_ceiling_bound (x := S σ (q *ᵥ A.ratVecToComplex u)) (by
    have := R.map_filter_compl D.mem (x := S ((σ.trans powAct).trans σ.symm) (A.ratVecToComplex u - q *ᵥ A.ratVecToComplex u)) fun w b => by
      rw [← galoisMap_galoisMap_symm ((σ.trans powAct).trans σ.symm) w, ← galoisMap_bracket, hBilinZero _ ((degree_blockSum_ge _).galoisMap_mem_generated p.cm (σ := ((σ.trans powAct).trans σ.symm).symm)
        (fun c d e => (RingEquiv.symm_apply_eq _).2 (pl c d e).symm) b), map_zero]
    rw [map_sub, galois_fixes_rat_cast, mulVec_sub, R.id _ ((degree_blockSum_ge _).galoisMap_mem_generated p.cm pl (R.mem _)), sub_eq_zero, ← galoisMap_galoisMap, ← galoisMap_galoisMap] at this
    exact ((congrArg (S σ) this).trans (galoisMap_galoisMap_symm _ _)).symm)
  have hAdMul : ad D.L ℂ (q *ᵥ A.ratVecToComplex u) = q * ad D.L ℂ (A.ratVecToComplex u) := ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, ← bracket_apply, ← bracket_apply, bracket_antisymm, ← R.stabilizer_proj_eq_of_cond_indep, bracket_antisymm (A.ratVecToComplex u), mulVec_neg]
  have n0 : IsNilpotent (ad D.L ℂ (A.ratVecToComplex u)) := (congrArg IsNilpotent (ad_ratToComplex u)).mpr (hNilpotent5.map (algebraMap ℚ ℂ).mapMatrix)
  have n1 : IsNilpotent (ad D.L ℂ (q *ᵥ A.ratVecToComplex u)) := by
    rw [hAdMul]
    exact Commute.isNilpotent_mul_left (ext_iff_mulVec.2 fun w => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact R.stabilizer_proj_eq_of_cond_indep _ w) n0
  have hAdZero : ad D.L ℝ D.y₀ *ᵥ w = 0 := ofReal_injective2 (by rw [ofReal_ad_mulVec, hw, bracket_conj_eq, z, map_zero]; exact funext fun _ => rfl)
  have hQuadZero : w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w = 0 := ofReal_eq_zero.1 (by
    rw [killing_real_cast, hw, killing_galois_conj, killing_eq_trace_ad_mul, (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left n1)).eq_zero, map_zero])
  obtain rfl := LinearGroup.DomainOrbitGeometry.eq_zero_of_ad_kernel_nonneg (mem_connectedComponentIn D.mem) hAdZero hQuadZero.ge
  rw [show q *ᵥ A.ratVecToComplex u = 0 from by_contra fun z => galoisMap_ne_zero z (hw.symm.trans (funext fun _ => rfl)), sub_zero] at hBilinZero
  refine ratCast_matrix_injective ((eq_zero_of_bracket_eq_zero p fun i ρ c => ?_).trans castComplex_zero.symm)
  obtain rfl | e := eq_or_ne j i
  · rw [bracket_conj_eq, galois_fixes_rat_cast, hBilinZero _ (e_mem_generated c), map_zero]
  · exact realPeriodCoords p e (cast_mem_complexSpan_iff.2 a) (coordValue p i ρ c)
theorem exists_stable_subspace_containing (a2 : Siegel2.F.GaloisTransitivity) (al : p.everyAtom) {v} (v0 : v ≠ 0) (mem_roots_map_of_eval_eq_zero : LocalChartData3 (p.A j) v) (h : IsWeightVector (p.P j) v x) (x0 : x ≠ 0)
    (m0 : v ⬝ᵥ (p.P j).μ σ ≠ 0) : ∃ U, isAdaptedTripleBlock D.y₀ (reindexRat (T p)) U ∧ S σ x ∈ degreeBlock U := by
  have e1 := complexSpan_rationalPart_eq a2 (triple_span_galois_stable (x := x))
  have hMemSup : S σ x ∈ degreeBlock (reindexRat (hTwoLeX2 x ⊔ gradeOneOrbit x)) := e1.ge (mem_sup_left (conj_mem_galoisSpan σ ⟨0, rfl⟩))
  have hAdMem : ∀ u ∈ reindexRat (hTwoLeX2 x ⊔ gradeOneOrbit x), ad D.L ℝ D.y₀ *ᵥ countable_algebraicClosure_rat u ∈ project2 (reindexRat (hTwoLeX2 x ⊔ gradeOneOrbit x)) := fun u a => by
    rw [← ofReal_mem_rationalSpan_iff, e1, ofReal_ad_mulVec]; exact torus_bracket_preserves_triple_span h _ (basepoint_mem_torus p) _ a
  refine ⟨_, ⟨⟨⟨mem_connectedComponentIn D.mem, ad_mem_rationalPart (bracket_mem_sup h v0 x0), hAdMem⟩, fun U s le u a => ?_⟩, ad_mem_rationalPart (torus_bracket_preserves_triple_span h), ?_, fun u a hNilpotent5 => ?_⟩, hMemSup⟩
  · have := map_mem_of_complexSpan (B D.L (permutationTags D.y₀)) (V := degreeBlock U) (fun u a =>
      (congrArg (· ∈ degreeBlock U) (ofReal_ad_mulVec D.y₀ (countable_algebraicClosure_rat u))).mp (ofReal_mem_rationalSpan_iff.2 (le ⟨hAdMem u a, _, rfl⟩))) hMemSup
    rw [h.third_joint_of_generation_and_bounds p.cm, smul_mem_iff _ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0))] at this
    have xU := galois_mem_rationalSpan σ.symm _ this
    rw [galoisMap_symm_galoisMap] at xU
    exact cast_mem_complexSpan_iff.1 (sup_le_of_mem galois_mem_rationalSpan xU (bracket_mem_of_complexSpan (fun u a w b => by rw [← rat_cast_ad_mulVec]; exact cast_mem_complexSpan_iff.2 (s u a w b)) xU (galois_mem_rationalSpan powAct x xU)) a)
  · rw [← finrank_complexSpan_eq, ← finrank_complexSpan_eq, complexSpan_inf, e1, complexSpan_rationalPart_eq a2 (torus_galois_stable p), hErr2 h v0 x0]
  · obtain ⟨q, R⟩ := exists_finite_fiber_values D.mem (bracket_mem_component p j)
    obtain ⟨τ, z⟩ := hCompact2 h x0 al mem_roots_map_of_eval_eq_zero
    exact eq_zero_of_nilpotent_annihilated R (bracket_eq_zero_of_pairing_zero h v0 x0 R z a) (cast_mem_complexSpan_iff.1 (sup_le_of_mem galois_mem_rationalSpan (generated_le_block _ h.1) (generated_le_block _ (grade_two_mem_component h 0)) a)) hNilpotent5
theorem realSpan_iSup_le {n : ℕ} {Q : RationalSubspace n → Prop} : project2 (⨆ U, ⨆ _ : Q U, U) ≤ ⨆ U, ⨆ _ : Q U, project2 U := by
  have : (⨆ U, ⨆ _ : Q U, U) ≤ ((⨆ U, ⨆ _ : Q U, project2 U).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin n)) :=
    iSup₂_le fun U b u c => show countable_algebraicClosure_rat u ∈ (⨆ U, ⨆ _ : Q U, project2 U) from mem_iSup_of_mem U (mem_iSup_of_mem b (cast_mem_realSpan c))
  exact realSpan_le_iff.2 this
theorem mem_centralizer_iff_commute2 (a2 : Siegel2.F.GaloisTransitivity) (a) : a ∈ reindexRat (T p) ↔ ∀ b ∈ reindexRat (T p), ad D.L ℚ a *ᵥ b = 0 := by
  refine ⟨fun c b d => ratCast_matrix_injective ?_, fun h => mem_rationalPart_iff.2 (mem_torus_of_commutes fun t c => ?_)⟩
  · rw [rat_cast_ad_mulVec, castComplex_zero, bracket_eq_zero_of_mem_torus (mem_rationalPart_iff.1 c) (mem_rationalPart_iff.1 d)]
  · rw [← complexSpan_rationalPart_eq a2 (torus_galois_stable p)] at c
    rw [bracket_antisymm, neg_eq_zero, ← mem_bot ℂ]
    exact map_mem_of_complexSpan (B D.L (A.ratVecToComplex a)) (fun b d => base_point_mem_domain (by rw [← rat_cast_ad_mulVec, h b d, castComplex_zero])) c
theorem mem_comap_degreeBlock (a2 : Siegel2.F.GaloisTransitivity) (al : p.everyAtom) {U₀} (h₀ : ∀ U, isAdaptedTripleBlock D.y₀ (reindexRat (T p)) U → U ≤ U₀) (m : x ∈ W (p.P j)) :
    x ∈ ((degreeBlock U₀).comap (B D.L (permutationTags D.y₀))).comap (S σ) := by
  obtain ⟨q, R⟩ := exists_finite_fiber_values D.mem (bracket_mem_component p j)
  refine R.span.trans (span_le.2 fun x a => ?_) m
  rw [SetLike.mem_coe, mem_comap, mem_comap]
  obtain ⟨i, rfl⟩ | ⟨x0, v, v0, mem_roots_map_of_eval_eq_zero, h⟩ := a
  · exact base_point_mem_domain (bracket_eq_zero_of_mem_torus (basepoint_mem_torus p) (torus_galois_stable p σ _ (coroot_mem_torus p j i)))
  rw [h.third_joint_of_generation_and_bounds p.cm]
  by_cases z : v ⬝ᵥ (p.P j).μ σ = 0
  · exact base_point_mem_domain (by rw [z, Int.cast_zero, mul_zero, zero_smul])
  obtain ⟨U, a, b⟩ := exists_stable_subspace_containing a2 al v0 mem_roots_map_of_eval_eq_zero h x0 z
  exact smul_mem _ _ (map_mem_of_complexSpan .id (fun u c => cast_mem_complexSpan_iff.2 (h₀ U a c)) b)
theorem hundred_le_lam (a2 : Siegel2.F.GaloisTransitivity) : boundedCommonFieldExtension := fun D ⟨E, p, al⟩ => by
  refine ⟨reindexRat (T p), ⟨mem_connectedComponentIn D.mem, fun a c b d => ?_, ?_⟩, mem_centralizer_iff_commute2 a2, le_trans ?_ realSpan_iSup_le⟩
  · rw [(mem_centralizer_iff_commute2 a2 a).1 c b d]; exact zero_mem _
  · rw [← ofReal_mem_rationalSpan_iff, complexSpan_rationalPart_eq a2 (torus_galois_stable p)]; exact basepoint_mem_torus p
  rintro _ ⟨w, rfl⟩
  rw [← ofReal_mem_rationalSpan_iff, mulVecLin_apply, ofReal_ad_mulVec, ← mem_comap]
  exact all p (fun j σ x m => mem_comap.1 (mem_comap_degreeBlock a2 al (fun U a => le_iSup₂_of_le U a le_rfl) m)) _
end PureShimura2.normProduct.RealRootApproximation
