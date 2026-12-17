/- Reading edition
Uses Galois conjugates of a projection pair summing to the identity to decompose complex
vectors and matrices, transfer Killing and weight properties, and lift Galois-compatible
complex data to p-adic vectors and matrices.
-/

import P.PureShimura.R.RingHomMapsOfWeightSpaces
import P.PureShimura.A.ArithmeticGroupCellStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix Polynomial
open L (harm)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)

abbrev IsIntegralAutomorph := ℂ ≃+* ℂ
section
variable {F : ComplexSubfield} {σ τ ρ : IsIntegralAutomorph} {a c : Type}
theorem map_eq_of_agree_on_entries {A : Matrix a c ℂ} (h : entriesInField F A) (e : IsRelated2 F σ τ) : A.map σ = A.map τ := Matrix.ext fun i j => e _ (h i j)
theorem agree_refl : IsRelated2 F σ σ := fun _ _ => rfl
theorem charactersAgreeOn_symm (e : IsRelated2 F σ τ) : IsRelated2 F τ σ := fun z m => (e z m).symm
theorem charactersAgreeOn_trans (e : IsRelated2 F σ τ) (e' : IsRelated2 F τ ρ) : IsRelated2 F σ ρ := fun z m => (e z m).trans (e' z m)
theorem agree_trans_symm_refl_iff : IsRelated2 F (σ.trans τ.symm) (.refl ℂ) ↔ IsRelated2 F σ τ := forall₂_congr fun _ _ => τ.symm_apply_eq
theorem definedOver_mul {b : Type} [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (p : entriesInField F A) (q : entriesInField F B) : entriesInField F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (p i k) (q k j)
theorem comp_symm_apply_vec (σ : IsIntegralAutomorph) (x : a → ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem map_symm_map4 (σ : IsIntegralAutomorph) (A : Matrix a c ℂ) : (A.map σ.symm).map σ = A := Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem relation_consequence_of_bounds (σ ρ : IsIntegralAutomorph) (A : Matrix a c ℂ) : (A.map (σ.trans ρ.symm)).map ρ = A.map σ := map_symm_map4 ρ (A.map σ)
theorem ratMatrix_map_aut (σ : IsIntegralAutomorph) (A : Matrix a c ℚ) : (hMem8 A).map σ = hMem8 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem conj_mem_degreeBlock {n : ℕ} {U : RationalSubspace n} (σ : IsIntegralAutomorph) {x : Vec2 n ℂ} (m : x ∈ degreeBlock U) : σ ∘ x ∈ degreeBlock U := by
  refine Submodule.span_induction (p := fun x _ => σ ∘ x ∈ degreeBlock U) ?_ (by simp [valuation_pointX_nonneg_of_torsion]) (fun x y _ _ p q => comp_add2 σ x y ▸ add_mem p q)
    (fun t x _ p => comp_smul4 σ t x ▸ Submodule.smul_mem _ _ p) m
  rintro _ ⟨y, p, rfl⟩
  exact Submodule.subset_span ⟨y, p, funext fun i => by simp [permutationTags, countable_algebraicClosure_rat]⟩
variable {l : ℕ} [Fact l.Prime] {v : Place2 l}
theorem compatible_refl2 : v.IsProductDecomp (.refl ℂ) := fun _ => rfl
theorem fixesField_symm (h : v.IsProductDecomp ρ) : v.IsProductDecomp ρ.symm := fun a => ρ.symm_apply_eq.2 (h a).symm
theorem fixesField_trans (h : v.IsProductDecomp ρ) (h' : v.IsProductDecomp τ) : v.IsProductDecomp (ρ.trans τ) := fun a => (congrArg τ (h a)).trans (h' a)
theorem compatible_comp_embed (h : v.IsProductDecomp ρ) (y : a → ℚ_[l]) : ρ ∘ v.κ ∘ y = v.κ ∘ y := funext fun _ => h _
theorem complex_invariant_mono (h : v.IsProductDecomp ρ) (A : Matrix a c ℚ_[l]) : (A.map v.κ).map ρ = A.map v.κ := Matrix.ext fun _ _ => h _
theorem vecBound_comp_compatible_iff (h : v.IsProductDecomp ρ) {r : ℝ} {y : a → ℂ} : logT v.toVal r (ρ ∘ y) ↔ logT v.toVal r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.iso ρ h]
theorem matBound_map_compatible_iff (h : v.IsProductDecomp ρ) {r : ℝ} {A : Matrix a c ℂ} : RationalPeriodMap v.toVal r (A.map ρ) ↔ RationalPeriodMap v.toVal r A := forall_congr' fun _ => vecBound_comp_compatible_iff h
theorem vecBound_embed_iff {r : ℝ} {y : a → ℚ_[l]} : logT v.toVal r (v.κ ∘ y) ↔ logT (padicVal l) r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.nm]; rfl
theorem matBound_embed_iff {r : ℝ} {A : Matrix a c ℚ_[l]} : RationalPeriodMap v.toVal r (A.map v.κ) ↔ RationalPeriodMap (padicVal l) r A := forall_congr' fun _ => vecBound_embed_iff
theorem ratLift_map_embed {n : ℕ} (g : FiniteGrowthAlgebra n) : (shiftedCoordEval l g).1.map v.κ = hMem8 g.1 := Matrix.ext fun _ _ => map_ratCast v.κ _
abbrev On2 (v : Place2 l) (F : ComplexSubfield) (σ : IsIntegralAutomorph) : Prop := ∃ ρ, v.IsProductDecomp ρ ∧ IsRelated2 F σ ρ
theorem onOrbit_congr (e : IsRelated2 F σ τ) : On2 v F σ ↔ On2 v F τ :=
  exists_congr fun _ => and_congr_right' ⟨charactersAgreeOn_trans (charactersAgreeOn_symm e), charactersAgreeOn_trans e⟩
theorem onOrbit_trans_compatible_iff (h : v.IsProductDecomp ρ) : On2 v F (σ.trans ρ) ↔ On2 v F σ :=
  ⟨fun ⟨τ, p, q⟩ => ⟨τ.trans ρ.symm, fixesField_trans p (fixesField_symm h), fun z m => ρ.eq_symm_apply.2 (q z m)⟩,
    fun ⟨τ, p, q⟩ => ⟨τ.trans ρ, fixesField_trans p h, fun z m => congrArg ρ (q z m)⟩⟩
end

variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q) {a : Type}
theorem conj_mul_eq2 (σ : IsIntegralAutomorph) : b.J'.map σ * b.J.map σ = ε.map σ := by rw [← mul_supported, b.conj_mul_eq2.1]
theorem incl_mul_idem_map (σ : IsIntegralAutomorph) : b.J.map σ * ε.map σ = b.J.map σ := by rw [← mul_supported, b.conj_mul_eq2.2.1]
theorem idempotent_mul_conj (σ : IsIntegralAutomorph) : ε.map σ * b.J'.map σ = b.J'.map σ := by rw [← mul_supported, b.conj_mul_eq2.2.2.1]
theorem map_log_jacobian_det (σ : IsIntegralAutomorph) : b.J.map σ * b.J'.map σ ∈ lieCenter D₁.L ℂ := mul_supported σ b.J b.J' ▸ lie_center_map_aut σ b.conj_mul_eq2.2.2.2.2.1
theorem trace_zero_on_real_span {σ τ : IsIntegralAutomorph} (h : ¬ IsRelated2 F τ σ) : b.J'.map σ * b.J.map τ = 0 := by
  rw [← relation_consequence_of_bounds τ σ, ← mul_supported, (b.rat.2.2.2.2.1 _).1 (mt agree_trans_symm_refl_iff.1 h), inverse_matching_holds]
theorem sum_conjugate_eq_one : ∑ σ ∈ b.s, b.J.map σ * b.J'.map σ = 1 := by simpa only [mul_supported] using b.rat.2.2.2.2.2
theorem hSumExpand3 (A : Matrix (Fin D₁.n) a ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc]; rw [← Matrix.sum_mul, sum_conjugate_eq_one, Matrix.one_mul]
theorem eq_sum_galois_conjugates (y : Vec2 D₁.n ℂ) : y = ∑ σ ∈ b.s, b.J.map σ *ᵥ b.J'.map σ *ᵥ y := by
  simp only [mulVec_mulVec]; rw [← sum_mulVec, sum_conjugate_eq_one, one_mulVec]
theorem matrix_eq_of_conj_proj_eq {A B : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : IsIntegralAutomorph, b.J'.map σ * A = b.J'.map σ * B) : A = B := by
  rw [hSumExpand3 b A, hSumExpand3 b B]; simp only [h]
theorem vec_eq_of_conj_proj_eq {x y : Vec2 D₁.n ℂ} (h : ∀ σ : IsIntegralAutomorph, b.J'.map σ *ᵥ x = b.J'.map σ *ᵥ y) : x = y := by
  rw [eq_sum_galois_conjugates b x, eq_sum_galois_conjugates b y]; simp only [h]
theorem ad_conj_inclusion (σ : IsIntegralAutomorph) (x : Vec2 D.n ℂ) : ad D₁.L ℂ (b.J.map σ *ᵥ x) = b.J.map σ * ad D.L ℂ x * b.J'.map σ := by
  rw [← comp_symm_apply_vec σ x, ← modularAction, ← scaleFilter, ← scaleFilter, ← mul_supported, ← mul_supported, b.conj_mul_eq2.2.2.2.2.2.2]
theorem composeLeft {A : SquareMatrix D₁.n ℂ} (σ : IsIntegralAutomorph) (h : b.J.map σ * b.J'.map σ * A = A * (b.J.map σ * b.J'.map σ)) :
    b.J'.map σ * A = b.J'.map σ * A * b.J.map σ * b.J'.map σ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, conj_mul_eq2, idempotent_mul_conj]
theorem up {A : FiniteGrowthAlgebra D₁.n} {A₀ : SquareMatrix D.n ℂ} (h : b.Upper A A₀) (σ : IsIntegralAutomorph) : b.J'.map σ * hMem8 A.1 = A₀.map σ * b.J'.map σ := by
  rw [← ratMatrix_map_aut σ, ← mul_supported, h.2, mul_supported]
section
variable (hε : ε ∈ lieCenter D.L ℂ)
include hε
theorem hom (σ : IsIntegralAutomorph) (y : Vec2 D₁.n ℂ) : b.J'.map σ * ad D₁.L ℂ y = ad D.L ℂ (b.J'.map σ *ᵥ y) * b.J'.map σ := by
  have := congrArg (b.J'.map σ * ·) (ad_conj_inclusion b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, ad_mulVec_center_eq_mul (map_log_jacobian_det b σ), ← Matrix.mul_assoc, conj_mul_eq2, idempotent_mul_conj] at this
  rw [this, lie_center_map_aut σ hε, Matrix.mul_assoc, idempotent_mul_conj]
theorem hom' (σ : IsIntegralAutomorph) (y : Vec2 D₁.n ℂ) : b.J.map σ * ad D.L ℂ (b.J'.map σ *ᵥ y) = ad D₁.L ℂ y * b.J.map σ := by
  have := congrArg (· * b.J.map σ) (ad_conj_inclusion b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, ad_mulVec_center_eq_mul (map_log_jacobian_det b σ), map_log_jacobian_det b σ y, Matrix.mul_assoc, conj_mul_eq2, incl_mul_idem_map] at this
  rw [this, ← lie_center_map_aut σ hε, ← Matrix.mul_assoc, incl_mul_idem_map]
theorem killing_eq_sum_conj : killingMatrix2 D₁.L ℂ = ∑ σ ∈ b.s, (b.J'.map σ)ᵀ * killingMatrix2 D.L ℂ * b.J'.map σ := PureShimura2.L.matrix_ext_of_dot_mul_vec fun x y => by
  rw [PureShimura2.L.killing_eq_trace_ad_mul, hSumExpand3 b (_ * _), trace_sum, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, PureShimura2.L.killing_eq_trace_ad_mul, trace_mul_comm, ← Matrix.mul_assoc,
    hom b hε, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (b.J.map σ), hom b hε, Matrix.mul_assoc, conj_mul_eq2, ← lie_center_map_aut σ hε,
    ← ad_mulVec_center_eq_mul (lie_center_map_aut σ hε), mulVec_mulVec, idempotent_mul_conj]
theorem killing_self_adjoint_of_conj {A : SquareMatrix D₁.n ℂ} (h : ∀ σ : IsIntegralAutomorph, ∃ B, b.J'.map σ * A = B * b.J'.map σ ∧ Bᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * B) :
    Aᵀ * killingMatrix2 D₁.L ℂ = killingMatrix2 D₁.L ℂ * A := by
  rw [killing_eq_sum_conj b hε, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨B, p, r⟩ := h σ
  rw [Matrix.mul_assoc _ _ A, p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc _ Bᵀ, r]
  simp only [Matrix.mul_assoc]
theorem boundedWeights_of_conj {c : ℕ} {y : Vec2 D₁.n ℂ} (h : ∀ σ : IsIntegralAutomorph, residualTerm2 D.L c (b.J'.map σ *ᵥ y)) : residualTerm2 D₁.L c y := boundedWeights_iff_aeval_zero.2 <| matrix_eq_of_conj_proj_eq b fun σ => by
  rw [slotDegree (hom b hε σ y), boundedWeights_iff_aeval_zero.1 (h σ), Matrix.zero_mul, Matrix.mul_zero]
end

variable {l : ℕ} [Fact l.Prime] {v : Place2 l}
theorem matBound_of_conj_bounds {r : ℝ} (hrZeroCond : 0 ≤ r) {A : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : IsIntegralAutomorph, RationalPeriodMap v.toVal r (b.J'.map σ * A)) :
    RationalPeriodMap v.toVal (l ^ q.factorization l * r) A := fun i j => by
  rw [hSumExpand3 b A, Matrix.sum_apply]
  exact nu_sum_le _ (by positivity) fun σ _ => (matBound_of_denominator_conj v b.quarterMin.2.1 b.rat.2.2.1 σ).mul (h σ) (by positivity) hrZeroCond i j
theorem bound_of_conjugate_bounds {r : ℝ} (hrZeroCond : 0 ≤ r) {y : Vec2 D₁.n ℂ} (h : ∀ σ : IsIntegralAutomorph, logT v.toVal r (b.J'.map σ *ᵥ y)) :
    logT v.toVal (l ^ q.factorization l * r) y := fun i => matBound_of_conj_bounds b hrZeroCond (A := of fun i (_ : Unit) => y i) (fun σ i _ => h σ i) i ()
theorem conj_mul_embed_eq_map {σ ρ : IsIntegralAutomorph} (h : v.IsProductDecomp ρ) (e : IsRelated2 F σ ρ) (A : Matrix (Fin D₁.n) a ℚ_[l]) :
    b.J'.map σ * A.map v.κ = (b.J' * A.map v.κ).map ρ := by rw [mul_supported, complex_invariant_mono h, map_eq_of_agree_on_entries b.rat.2.1 e]
theorem conj_mulVec_embed_eq_comp {σ ρ : IsIntegralAutomorph} (h : v.IsProductDecomp ρ) (e : IsRelated2 F σ ρ) (y : Vec2 D₁.n ℚ_[l]) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) := by rw [modularAction, compatible_comp_embed h, map_eq_of_agree_on_entries b.rat.2.1 e]
theorem dual_apply_sum_mul_eval (φ : IsIntegralAutomorph → Vec2 D.n ℂ) (h1 : ∀ σ τ, IsRelated2 F σ τ → φ σ = φ τ) (h2 : ∀ σ ρ, v.IsProductDecomp ρ → φ (σ.trans ρ) = ρ ∘ φ σ)
    (h3 : ∀ σ : IsIntegralAutomorph, ε.map σ *ᵥ φ σ = φ σ) : ∃ y : Vec2 D₁.n ℚ_[l], ∀ σ : IsIntegralAutomorph, b.J'.map σ *ᵥ (v.κ ∘ y) = φ σ := by
  have p (σ : IsIntegralAutomorph) : b.J'.map σ *ᵥ ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = φ σ := by
    obtain ⟨τ, ⟨m, e⟩, u⟩ := (b.rat.2.2.2.2.1 σ).2
    rw [mulVec_sum, Finset.sum_eq_single_of_mem τ m fun μ m' n => by
      rw [mulVec_mulVec, trace_zero_on_real_span b fun e' => n (u μ ⟨m', charactersAgreeOn_symm e'⟩), zero_mulVec], ← h1 σ τ e, ← map_eq_of_agree_on_entries b.rat.1 e, mulVec_mulVec, conj_mul_eq2, h3]
  generalize ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = Y at p
  have r (ρ : IsIntegralAutomorph) (h : v.IsProductDecomp ρ) : ρ ∘ Y = Y := vec_eq_of_conj_proj_eq b fun σ => by
    rw [p, ← relation_consequence_of_bounds σ ρ, ← modularAction, p, h2 _ _ (fixesField_symm h), comp_symm_apply_vec]
  choose y hy using fun i => v.fix (Y i) fun ρ h => congrFun (r ρ h) i
  exact ⟨y, fun σ => by rw [show v.κ ∘ y = Y from funext hy, p]⟩
theorem lift (F₀ : ComplexSubfield) (A : IsIntegralAutomorph → Prop) (le : F₀ ≤ F) (i : entriesInField F₀ ε) (a1 : ∀ σ τ, IsRelated2 F σ τ → (A σ ↔ A τ))
    (a2 : ∀ σ ρ, v.IsProductDecomp ρ → (A (σ.trans ρ) ↔ A σ)) (a3 : ∀ σ, A σ → On2 v F₀ σ) {y₀ : Vec2 D.n ℂ} (e : ε *ᵥ y₀ = y₀)
    (f : ∀ ρ, v.IsProductDecomp ρ → IsRelated2 F₀ ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : Vec2 D₁.n ℚ_[l], ∀ σ : IsIntegralAutomorph,
      (A σ → ∀ ρ, v.IsProductDecomp ρ → IsRelated2 F₀ σ ρ → b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀) ∧ (¬ A σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0) := by
  classical
  have : ∀ σ, ∃ z : Vec2 D.n ℂ, (A σ → ∀ ρ, v.IsProductDecomp ρ → IsRelated2 F₀ σ ρ → z = ρ ∘ y₀) ∧ (¬ A σ → z = 0) := fun σ => by
    by_cases h : A σ
    · obtain ⟨τ, p, r⟩ := a3 σ h
      refine ⟨τ ∘ y₀, fun _ ρ p' r' => ?_, fun n => absurd h n⟩
      conv_rhs => rw [← f _ (fixesField_trans p (fixesField_symm p')) (agree_trans_symm_refl_iff.2 (charactersAgreeOn_trans (charactersAgreeOn_symm r) r'))]
      exact (comp_symm_apply_vec ρ _).symm
    · exact ⟨0, fun n => absurd n h, fun _ => rfl⟩
  choose φ p r using this
  refine Exists.elim (dual_apply_sum_mul_eval b (v := v) φ (fun σ τ g => ?_) (fun σ ρ g => ?_) fun σ => ?_) fun y hy =>
    ⟨y, fun σ => by rw [hy σ]; exact ⟨p σ, r σ⟩⟩
  all_goals by_cases h : A σ
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, p τ ((a1 σ τ g).1 h) ρ s (charactersAgreeOn_trans (fun z m => (g z (le m)).symm) t)]
  · rw [r σ h, r τ (mt (a1 σ τ g).2 h)]
  · obtain ⟨τ, s, t⟩ := a3 σ h
    rw [p σ h τ s t, p _ ((a2 σ ρ g).2 h) (τ.trans ρ) (fixesField_trans s g) fun z m => congrArg ρ (t z m)]; rfl
  · rw [r σ h, r _ (mt (a2 σ ρ g).1 h), valuation_pointX_nonneg_of_torsion]
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, map_eq_of_agree_on_entries i t, ← modularAction, e]
  · rw [r σ h, mulVec_zero]
theorem exists_padic_lift_vec {y₀ : Vec2 D.n ℂ} (e : ε *ᵥ y₀ = y₀) (f : ∀ ρ, v.IsProductDecomp ρ → IsRelated2 F ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : Vec2 D₁.n ℚ_[l],
    b.J' *ᵥ (v.κ ∘ y) = y₀ ∧ ∀ σ, ¬ On2 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 := by
  obtain ⟨y, h⟩ := lift b F (On2 v F) le_rfl (b.conj_mul_eq2.1 ▸ definedOver_mul b.rat.2.1 b.rat.1) (fun _ _ => onOrbit_congr) (fun _ _ => onOrbit_trans_compatible_iff) (fun _ => id) e f
  exact ⟨y, (h _).1 ⟨_, compatible_refl2, agree_refl⟩ _ compatible_refl2 agree_refl, fun σ => (h σ).2⟩
theorem exists_padic_lift_matrix {A₀ : Matrix (Fin D.n) a ℂ} (e : ε * A₀ = A₀) (f : entriesInField F A₀) : ∃ A : Matrix (Fin D₁.n) a ℚ_[l],
    b.J' * A.map v.κ = A₀ ∧ ∀ σ, ¬ On2 v F σ → b.J'.map σ * A.map v.κ = 0 := by
  choose y p r using fun j => exists_padic_lift_vec b (v := v) (y₀ := fun i => A₀ i j) (funext fun i => congrFun (congrFun e i) j)
    fun ρ _ g => funext fun i => g _ (f i j)
  exact ⟨of fun i j => y j i, Matrix.ext fun i j => congrFun (p j) i, fun σ n => Matrix.ext fun i j => congrFun (r j σ n) i⟩

def IsCompatibleIdempotent (v : Place2 l) (e₁ : SquareMatrix D₁.n ℚ_[l]) : Prop := b.J' * e₁.map v.κ = b.J' ∧ ∀ σ, ¬ On2 v F σ → b.J'.map σ * e₁.map v.κ = 0
variable {b} {e₁ : SquareMatrix D₁.n ℚ_[l]} (t : IsCompatibleIdempotent b v e₁)
include t
theorem IsCompatibleIdempotent.on {σ : IsIntegralAutomorph} (h : On2 v F σ) : b.J'.map σ * e₁.map v.κ = b.J'.map σ := by
  obtain ⟨ρ, p, r⟩ := h
  rw [conj_mul_embed_eq_map b p r, t.1, map_eq_of_agree_on_entries b.rat.2.1 r]
theorem IsCompatibleIdempotent.idem_mul_eq_iff {A : Matrix (Fin D₁.n) a ℚ_[l]} : e₁ * A = A ↔ ∀ σ, ¬ On2 v F σ → b.J'.map σ * A.map v.κ = 0 :=
  ⟨fun h σ n => by rw [← h, mul_supported, ← Matrix.mul_assoc, t.2 σ n, Matrix.zero_mul], fun h => matrix_map_injective v.κ <| matrix_eq_of_conj_proj_eq b fun σ => by
    rw [mul_supported, ← Matrix.mul_assoc]
    by_cases n : On2 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, Matrix.zero_mul]⟩
theorem IsCompatibleIdempotent.idem_mulVec_eq_iff {y : Vec2 D₁.n ℚ_[l]} : e₁ *ᵥ y = y ↔ ∀ σ, ¬ On2 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 :=
  ⟨fun h σ n => by rw [← h, modularAction, mulVec_mulVec, t.2 σ n, zero_mulVec], fun h => comp_injective4 v.κ <| vec_eq_of_conj_proj_eq b fun σ => by
    rw [modularAction, mulVec_mulVec]
    by_cases n : On2 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, zero_mulVec]⟩
theorem IsCompatibleIdempotent.idem_mul_eq_of_proj_eq {A B : Matrix (Fin D₁.n) a ℚ_[l]} (h : b.J' * A.map v.κ = b.J' * B.map v.κ) : e₁ * A = e₁ * B :=
  matrix_map_injective v.κ <| matrix_eq_of_conj_proj_eq b fun σ => by
    rw [mul_supported, mul_supported, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    by_cases n : On2 v F σ
    · rw [t.on n]; obtain ⟨ρ, p, r⟩ := n; rw [conj_mul_embed_eq_map b p r, conj_mul_embed_eq_map b p r, h]
    · rw [t.2 σ n, Matrix.zero_mul, Matrix.zero_mul]
theorem IsCompatibleIdempotent.idem_mulVec_eq_of_proj_eq {x y : Vec2 D₁.n ℚ_[l]} (h : b.J' *ᵥ (v.κ ∘ x) = b.J' *ᵥ (v.κ ∘ y)) : e₁ *ᵥ x = e₁ *ᵥ y := funext fun i =>
  congrFun (congrFun (t.idem_mul_eq_of_proj_eq (A := of fun i (_ : Unit) => x i) (B := of fun i (_ : Unit) => y i)
    (Matrix.ext fun i _ => congrFun h i)) i) ()
theorem IsCompatibleIdempotent.dist_sq_le_of_segment (hε : ε ∈ lieCenter D.L ℂ) : e₁ ∈ lieCenter D₁.L ℚ_[l] := fun x => matrix_map_injective v.κ <| matrix_eq_of_conj_proj_eq b fun σ => by
  rw [mul_supported, mul_supported, scaleFilter, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hom b hε, Matrix.mul_assoc (ad _ _ _)]
  by_cases n : On2 v F σ
  · rw [t.on n, hom b hε]
  · rw [t.2 σ n, Matrix.zero_mul, Matrix.mul_zero]
theorem IsCompatibleIdempotent.cases {y : Vec2 D₁.n ℚ_[l]} (h : e₁ *ᵥ y = y) (σ : IsIntegralAutomorph) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.IsProductDecomp ρ ∧ IsRelated2 F σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) :=
  (em (On2 v F σ)).symm.imp (t.idem_mulVec_eq_iff.1 h σ) fun ⟨ρ, p, r⟩ => ⟨ρ, p, r, conj_mulVec_embed_eq_comp b p r y⟩
end PureShimura2.PadicLevelBounds.CellAssignment
