/- Reading edition
Develops transfer matrices over a number field descended to ℚ through real embeddings,
proving intertwining identities, trace-form sum decompositions, positivity transfer and
pair membership for representation combinations.
-/

import P.PureShimura.S.ScalarDescentControlData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ScalarDescent
open Matrix Finset SubmoduleModel PureShimura2.L PureShimura2.Top.U Polynomial
open NormedSpace (exp)
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum AdmissibleExtension Pair)
open SubdataAndModularForms (hPolar GaussianFiltrationData)
open E.Estimates31 (adCentralizer mem_centralizer_iff3 ad_mulVec_of_mem map_ad_intertwine ratVecCast_single_one)
variable {F : Type} [Field F] [NumberField F] {D₀ D : Datum2} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ω : F →+* SquareMatrix D.n ℚ} {ε : SquareMatrix D₀.n F}
  {G : Matrix (Fin D₀.n) (Fin D.n) F} {y₀ : Vec2 D₀.n ℝ} {y v : Vec2 D.n ℝ}
variable (ε G y₀) in
def point2 (τ : F →+* ℝ) (y : Vec2 D.n ℝ) : Vec2 D₀.n ℝ := G.map τ *ᵥ y + (1 - ε.map τ) *ᵥ y₀
section
variable (g : DescentData3 D₀ D ι ω ε G) (τ : F →+* ℝ)
include g
theorem DescentData3.slotOf : 1 - ε.map τ ∈ adCentralizer D₀.L ℝ := sub_mem (one_mem _) (mem_centralizer_iff3.2 fun x =>
  (scaleFactor5.SpanProjection.IsAdCompatible.map (D := D₀) (fun x => (mem_centralizer_iff3.1 g.c x).symm) τ x).symm)
theorem DescentData3.one_sub_map_mul_map_eq_zero : (1 - ε.map τ) * G.map τ = 0 := by rw [Matrix.sub_mul, ← Matrix.map_mul, g.g.fix, Matrix.one_mul, sub_self]
theorem DescentData3.exists_point5 : point2 ε G y₀ τ (reindexRat ι y₀) = y₀ := by
  rw [point2, reindexRat, mulVec_mulVec, show ι.map _ = _ from (ratMatrix_map_ringHom τ ι).symm, ← Matrix.map_mul, g.i, ← add_mulVec, add_sub_cancel, one_mulVec]
theorem DescentData3.ad : G.map τ * ad D.L ℝ y = ad D₀.L ℝ (point2 ε G y₀ τ y) * G.map τ := by
  rw [point2, ad_add, ad_mulVec_of_mem (g.slotOf τ), mem_centralizer_iff3.1 (g.slotOf τ), Matrix.add_mul, Matrix.mul_assoc, g.one_sub_map_mul_map_eq_zero, Matrix.mul_zero, add_zero, map_ad_intertwine τ g.l]
theorem DescentData3.pp (h : v ∈ D.pp y) : G.map τ *ᵥ v ∈ D₀.pp (point2 ε G y₀ τ y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨G.map τ *ᵥ w, by simp only [mulVecLin_apply, mulVec_mulVec, g.ad (y₀ := y₀)]⟩
theorem DescentData3.mem_hom_iff_intertwines (h₀ : y₀ ∈ D₀.X) (h₁ : reindexRat ι y₀ ∈ D.X) (h : y ∈ D.X) : point2 ε G y₀ τ y ∈ D₀.X := by
  obtain ⟨v, -, rfl, -⟩ := SubdataAndModularForms.A.exists_nonzero_coeff h₁ h
  have a := mem_intertwiner_iff.1 (exp_pair_mem (mem_intertwiner_iff.2 (map_ad_intertwine τ g.l v) :) :)
  have b := mem_intertwiner_iff.1 (exp_pair_mem (mem_intertwiner_iff.2 (show (1 - ε.map τ) * 0 = PureShimura2.ad D₀.L ℝ (G.map τ *ᵥ v) * (1 - ε.map τ) by
    rw [mul_zero, ← mem_centralizer_iff3.1 (g.slotOf τ), ← ad_mulVec_of_mem (g.slotOf τ), mulVec_mulVec, g.one_sub_map_mul_map_eq_zero, zero_mulVec, ad_zero]) :) :)
  rw [NormedSpace.exp_zero, mul_one] at b
  rw [point2, b, mulVec_mulVec, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  exact exp_ad_mem_hermitianDomain _ ((g.exists_point5 τ).symm ▸ h₀ : point2 ε G y₀ τ _ ∈ _)
omit g in
theorem fixed_by_involution_preserved {t₀ t} (h : (hqMem3 F t₀, t) ∈ UniformPowerComparison G ∧ Commute (hqMem3 F t₀) ε) (f₀ : reindexRat t₀ y₀ = y₀) (f : reindexRat t y = y) :
    reindexRat t₀ (G.map τ *ᵥ y) = G.map τ *ᵥ y ∧ reindexRat t₀ (point2 ε G y₀ τ y) = point2 ε G y₀ τ y := by
  have a : realSquareMatrix t₀ *ᵥ G.map τ *ᵥ y = G.map τ *ᵥ y := by
    rw [mulVec_mulVec, show realSquareMatrix t₀ = _ from (ratMatrix_map_ringHom τ t₀).symm, ← embedding_intertwines τ h.1, ← mulVec_mulVec]; exact congrArg _ f
  have b : Commute (realSquareMatrix t₀) (1 - ε.map τ) := (Commute.one_right _).sub_right (ratMatrix_map_ringHom τ t₀ ▸ h.2.map τ.mapMatrix : Commute (hqMem3 ℝ t₀) _)
  exact ⟨a, (mulVec_add _ _ _).trans (congrArg₂ _ a ((mulVec_mulVec _ _ _).trans
    ((congrArg (· *ᵥ y₀) b).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f₀)))))⟩
end
variable {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (hτ : ∀ x, (rationalTrace F x : ℝ) = ∑ i, τ i x)
section
variable {n m : ℕ} {P : Matrix (Fin n) (Fin m) F} {ψ : SquareMatrix n ℚ} {X : SquareMatrix m ℝ} {Y : κ → SquareMatrix n ℝ}
include hτ
theorem descended_form_mul_eq_sum (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) : realSquareMatrix (coordForm P ψ) * X = ∑ i, (P.map (τ i))ᵀ * (realSquareMatrix ψ * Y i) * P.map (τ i) := by
  simp only [coordForm_real_sum hτ, sum_mul, Matrix.mul_assoc, h]
theorem descended_form_apply_eq_sum (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) (u v) :
    u ⬝ᵥ (realSquareMatrix (coordForm P ψ) * X) *ᵥ v = ∑ i, (P.map (τ i) *ᵥ u) ⬝ᵥ (realSquareMatrix ψ * Y i) *ᵥ P.map (τ i) *ᵥ v := by
  simp only [descended_form_mul_eq_sum hτ h, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose]
variable (d : (coordForm P ψ).det ≠ 0)
include d
theorem eq_of_forall_map_mul_eq {X' : SquareMatrix m ℝ} (h : ∀ i, P.map (τ i) * X = P.map (τ i) * X') : X = X' :=
  (((isUnit_iff_isUnit_det _).2 d.isUnit).map ratMatrixToRealHom).mul_left_cancel (by simp only [← realSquareMatrix_eq_cast, coordForm_real_sum hτ, sum_mul, Matrix.mul_assoc, h])
theorem dotProduct_pos_of_forall_components (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) {v : Vec2 m ℝ} (n : v ≠ 0)
    (k : ∀ i, P.map (τ i) *ᵥ v ≠ 0 → 0 < (P.map (τ i) *ᵥ v) ⬝ᵥ (realSquareMatrix ψ * Y i) *ᵥ P.map (τ i) *ᵥ v) : 0 < v ⬝ᵥ (realSquareMatrix (coordForm P ψ) * X) *ᵥ v := by
  rw [descended_form_apply_eq_sum hτ h]
  refine sum_pos' (fun i _ => (em _).elim (fun e => by rw [e, zero_dotProduct]) fun e => (k i e).le) (by_contra fun z => n
    (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det _).2 d.isUnit).map ratMatrixToRealHom) ?_))
  simp only [← realSquareMatrix_eq_cast, coordForm_real_sum hτ, sum_mulVec, ← mulVec_mulVec, fun i => by_contra fun e => z ⟨i, mem_univ i, k i e⟩, mulVec_zero,
    sum_const_zero]
end
include hτ in
theorem DescentData3.hPolar (g : DescentData3 D₀ D ι ω ε G) : v ⬝ᵥ PureShimura2.killingMatrix2 D.L ℝ *ᵥ v = ∑ i, (G.map (τ i) *ᵥ v) ⬝ᵥ PureShimura2.killingMatrix2 D₀.L ℝ *ᵥ G.map (τ i) *ᵥ v ∧
    hPolar D (reindexRat ι y₀) v = ∑ i, hPolar D₀ y₀ (G.map (τ i) *ᵥ v) := by
  have k : ∀ D : Datum2, PureShimura2.killingMatrix2 D.L ℝ = realSquareMatrix (PureShimura2.killingMatrix2 D.L ℚ) := fun D => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨by simpa only [mul_one, k, g.killingMatrix2] using descended_form_apply_eq_sum hτ (X := 1) (Y := fun _ => 1) (by simp) v v, ?_⟩
  simp only [SubdataAndModularForms.hPolar, Datum2.twistedKillingForm, ← mul_neg, k, g.killingMatrix2]
  refine descended_form_apply_eq_sum hτ (fun i => ?_) v v
  have := mem_intertwiner_iff.2 (g.ad (y := reindexRat ι y₀) (y₀ := y₀) (τ i))
  rw [g.exists_point5] at this
  exact mem_intertwiner_iff.1 (neg_pair_mem (add_bound one_pair_mem (smul_mem9 (pow_mem5 this 2) 2)) :)
variable {m₀ m : ℕ} {ρ₀ : Fin D₀.n → SquareMatrix m₀ ℚ} {backMap a₀ : SquareMatrix m₀ ℚ} {z₀ : SquareMatrix m₀ ℝ} {t₀ : Fin 2 → SquareMatrix D₀.n ℚ} {e₀ : Fin 2 → SquareMatrix m₀ ℚ}
  {η : SquareMatrix m₀ F} {P : Matrix (Fin m₀) (Fin m) F} {s j : F} {ρ : Fin D.n → SquareMatrix m ℚ} {a : SquareMatrix m ℚ}
variable (ε G ρ₀ a₀ η P s j ρ a) in
structure SquareAdjoinWitness : Prop where
  v : EmbeddingData η P
  a2 : η ∈ Algebra.adjoin F {hqMem3 F a₀ * hqMem3 F a₀}
  h : (ε, η) ∈ weightedProductSum F ρ₀
  hSum8 : hqMem3 F a₀ * hqMem3 F a₀ * η = j • η
  r : ∀ k, (linearCombo2 F ρ₀ (Gᵀ k), ρ k) ∈ UniformPowerComparison P
  a : (s • hqMem3 F a₀, a) ∈ UniformPowerComparison P
  s : s ≠ 0 ∧ η ≠ 0 ∧ Algebra.adjoin ℚ {s ^ 2 * j} = ⊤
namespace SquareAdjoinWitness
variable (V : SquareAdjoinWitness ε G ρ₀ a₀ η P s j ρ a) {A : SquareMatrix m₀ F} {c : SquareMatrix m ℚ}
include V
theorem hCommute16 (h : Commute A (hqMem3 F a₀)) : Commute A η := commute_of_mem_adjoin h (mem_adjoin_of_mem_adjoin_mul_self V.a2)
theorem countable_algebraicClosure_rat {b : SquareMatrix m₀ ℚ} (h : a₀ * b = b * a₀) : Commute (hqMem3 F b) η := V.hCommute16 (Commute.map h.symm (ratMatrixAlgHom F))
theorem r' (x : Vec2 D.n ℚ) : (linearCombo2 F ρ₀ (G *ᵥ padicVal F x), ∑ k, x k • ρ k) ∈ UniformPowerComparison P := progression2.2 (by rw [ratMatrix_sum_smul_eq_repCombination]; exact ratio_scalar_descends (fun k => progression2.1 (V.r k)) _)
theorem intertwine_rep_map (τ : F →+* ℝ) (x) : P.map τ * rhoCombination ρ x = rhoCombination ρ₀ (G.map τ *ᵥ x) * P.map τ :=
  ratio_scalar_descends (R := ℝ) (fun k => (embedding_intertwines τ (V.r k)).trans (by rw [map_ringHom_repCombination]; rfl)) x
theorem sq_mul_eq_smul : hqMem3 F a₀ * hqMem3 F a₀ * P = j • P := by rw [← V.v.fix, ← Matrix.mul_assoc, V.hSum8, Matrix.smul_mul]
theorem A_comp_add : ((s ^ 2 * j) • 1, a * a) ∈ UniformPowerComparison P := progression2.2 <| (progression2.1 (mul_le_pow_add5 V.a V.a :)).trans (by
  rw [smul_mul_smul_comm, Matrix.smul_mul, V.sq_mul_eq_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_two])
theorem logDeriv2 (f : F) : ∃ Ω ∈ Algebra.adjoin ℚ {a}, (f • 1, Ω) ∈ UniformPowerComparison P := by
  obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
  have := aeval_pair_mem3 V.A_comp_add Q
  rw [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one] at this
  exact ⟨_, mem_adjoin_of_mem_adjoin_mul_self (aeval_mem_adjoin_singleton _ _), this⟩
theorem up (h : A ∈ Algebra.adjoin F {hqMem3 F a₀}) : ∃ B ∈ Algebra.adjoin ℚ {a}, (A, B) ∈ UniformPowerComparison P := by
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨Ω, u, w⟩ := V.logDeriv2 s⁻¹
    exact ⟨_, mul_mem u (Algebra.self_mem_adjoin_singleton _ _), progression2.2 <| (progression2.1 (mul_le_pow_add5 w V.a :)).trans (by
      rw [smul_mul_assoc, one_mul, inv_smul_smul₀ V.s.1, h])⟩
  | algebraMap r => exact Algebra.algebraMap_eq_smul_one (A := SquareMatrix m₀ F) r ▸ V.logDeriv2 r
  | add x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, add_mem a c, add_bound b d⟩
  | mul x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, mul_mem a c, mul_le_pow_add5 b d⟩
theorem exists_compatible_lift3 (h : c * a = a * c) : ∃ C, (C, c) ∈ UniformPowerComparison P ∧ C * hqMem3 F a₀ = hqMem3 F a₀ * C ∧
    ∀ b B, (hqMem3 F b, B) ∈ UniformPowerComparison P → a₀ * b = b * a₀ → c * B = B * c → ∀ φ : F →ₗ[ℚ] ℚ, C.map φ * b = b * C.map φ := by
  obtain ⟨C, u, w⟩ := V.v.exists_compatible_lift3 fun f => (V.logDeriv2 f).imp fun _ k => ⟨k.2, commute_of_mem_adjoin h k.1⟩
  obtain ⟨a', k, l⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  exact ⟨C, u, V.v.commute_of_descended_commute u l w (V.countable_algebraicClosure_rat rfl) (commute_of_mem_adjoin h k), fun b B p q r φ => map_commute_of_commute_cast φ (V.v.commute_of_descended_commute u p w (V.countable_algebraicClosure_rat q) r)⟩
theorem projector2 : P ≠ 0 := fun e => V.s.2.1 (by simpa using V.v.mul_eq_of_mul_projector_eq (A := 1) (B := 0) (by simp [e]))
variable (p : Pair D₀ m₀ ρ₀ backMap a₀ z₀ t₀ e₀)
include p
theorem haStep : ηᵀ * hqMem3 F backMap = hqMem3 F backMap * η := transpose_mul_eq_of_mem_adjoin_sq (cast_transpose_mul_eq_neg_of_skew p.cm.2.2.1) V.a2
theorem det : (coordForm P backMap).det ≠ 0 := V.v.det (V.haStep p) p.cm.2.1
theorem scaleParameter {σ : F →+* ℝ} (n : σ j < 0) : a ≠ 0 ∧ ∀ c ∈ Algebra.adjoin ℚ {a}, c ≠ 0 → IsUnit c := by
  refine ⟨fun e => smul_ne_zero (mul_ne_zero (pow_ne_zero 2 V.s.1) fun e : j = 0 => n.ne (by rw [e, map_zero])) V.projector2 (by
    simpa [e, ratCastMatrix_zero] using (progression2.1 V.A_comp_add).symm), fun c h c0 => ?_⟩
  have k : ∀ x y x' y' : F, (x • 1 + y • hqMem3 F a₀) * (x' • 1 + y' • hqMem3 F a₀) * P = ((x * x' + y * y' * j) • 1 + (x * y' + y * x') • hqMem3 F a₀) * P :=
    fun x y x' y' => by
      simp only [mul_add, add_mul, smul_mul_smul_comm, Matrix.add_mul, Matrix.smul_mul, V.sq_mul_eq_smul, mul_one, one_mul, Matrix.one_mul]; module
  obtain ⟨x, y, h⟩ : ∃ x y : F, (x • 1 + y • hqMem3 F a₀, c) ∈ UniformPowerComparison P := by
    clear c0
    induction h using Algebra.adjoin_induction with
    | mem x h => exact ⟨0, s, by rw [h, zero_smul, zero_add]; exact V.a⟩
    | algebraMap r => exact ⟨algebraMap ℚ F r, 0, by
        rw [zero_smul, add_zero, algebraMap_smul, ← Algebra.algebraMap_eq_smul_one]; exact algebraMap_mem (UniformPowerComparison P) r⟩
    | add _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨x + x', y + y', by
        rw [add_smul, add_smul, add_add_add_comm]; exact add_bound b d⟩
    | mul _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨_, _, progression2.2 ((progression2.1 (mul_le_pow_add5 b d :)).trans (k _ _ _ _))⟩
  have d : x ^ 2 - y ^ 2 * j ≠ 0 := fun e => c0 (V.v.huSpec3 h zero_mem4 (by
    have := congrArg σ e
    rw [map_sub, map_mul, map_pow, map_pow, map_zero] at this
    obtain rfl : y = 0 := by_contra fun k => by nlinarith [sq_nonneg (σ x), mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ((map_ne_zero σ).2 k)) n]
    obtain rfl : x = 0 := by simpa using e
    simp))
  obtain ⟨c', -, h'⟩ := V.up (add_mem (Subalgebra.smul_mem _ (one_mem _) (x / (x ^ 2 - y ^ 2 * j))) (Subalgebra.smul_mem _
    (Algebra.self_mem_adjoin_singleton _ _) (-y / (x ^ 2 - y ^ 2 * j))))
  refine .of_mul_eq_one c' (V.v.huSpec3 (progression2.2 ((progression2.1 (mul_le_pow_add5 h h' :)).trans (k _ _ _ _))) one_pair_mem ?_)
  rw [show x * _ + _ = 1 by field_simp; ring, show x * _ + _ = 0 by ring, one_smul, zero_smul, add_zero]
variable (g : DescentData3 D₀ D ι ω ε G)
include g
theorem rep_mul_eta_eq (x) : linearCombo2 F ρ₀ (G *ᵥ x) * η = linearCombo2 F ρ₀ (G *ᵥ x) := by rw [(V.hCommute16 (repCombination_commute_center p _)).eq, ← V.h, g.perm_apply_eq_of_fixes_torsion]
theorem relIndex_ne_zero3 (u : Vec2 D₀.n ℚ) : (hqMem3 F (∑ k, u k • ρ₀ k), ∑ k, (ι *ᵥ u) k • ρ k) ∈ UniformPowerComparison P := progression2.2 <| (progression2.1 (V.r' _)).trans (by
  rw [← ratCastMatrix_mulVec, mulVec_mulVec, g.i, V.h, ← (V.hCommute16 (repCombination_commute_center p _)).eq, Matrix.mul_assoc, V.v.fix, ratMatrix_sum_smul_eq_repCombination])
theorem rep_basis_mem_pairs (k) : (hqMem3 F (ρ₀ k), ∑ i, ι i k • ρ i) ∈ UniformPowerComparison P := by simpa [Pi.single_apply] using V.relIndex_ne_zero3 p g (Pi.single k 1)
omit g in
theorem J (τ : F →+* ℝ) {z} (h : P.map τ * z = z₀ * P.map τ) : P.map τ * doubledPeriodMatrix ρ z y = doubledPeriodMatrix ρ₀ z₀ (point2 ε G y₀ τ y) * P.map τ := by
  have a : linearCombo2 ℝ ρ₀ ((1 - ε.map τ) *ᵥ y₀) = (1 - η.map τ) * _ := sub_pair_mem one_pair_mem (map_ringHom_mem_intertwiner τ V.h) y₀
  have b : linearCombo2 ℝ ρ₀ y₀ * η.map τ = η.map τ * linearCombo2 ℝ ρ₀ y₀ := repCombination_apply ρ₀ y₀ ▸ Commute.sum_left univ _ _ fun k _ => Commute.smul_left
    (ratMatrix_map_ringHom τ (ρ₀ k) ▸ (V.countable_algebraicClosure_rat (p.lie k k).2.2).map τ.mapMatrix : Commute (hqMem3 ℝ (ρ₀ k)) (η.map τ)) _
  rw [doubledPeriodMatrix, doubledPeriodMatrix, Matrix.mul_add, Matrix.add_mul, h, Matrix.mul_smul, Matrix.smul_mul, V.intertwine_rep_map, point2, show rhoCombination ρ₀ (_ + _) = _ from map_add (linearCombo2 ℝ ρ₀) _ _,
    a, sub_mul, ← b, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc _ (η.map τ), ← Matrix.map_mul, V.v.fix, one_mul, sub_self, add_zero]
  rfl
include hτ in
theorem trace_power_relation {b B} (h : (hqMem3 F b, B) ∈ UniformPowerComparison P) (c : a₀ * b = b * a₀) (v) :
    (rhoCombination ρ v ^ 2 * realSquareMatrix B).trace = ∑ i, (rhoCombination ρ₀ (G.map (τ i) *ᵥ v) ^ 2 * realSquareMatrix b).trace := by
  have k : ∀ k l, (realSquareMatrix (ρ k) * realSquareMatrix (ρ l) * realSquareMatrix B).trace = ∑ i, (linearCombo2 ℝ ρ₀ ((G.map (τ i))ᵀ k) * linearCombo2 ℝ ρ₀ ((G.map (τ i))ᵀ l) * realSquareMatrix b).trace := fun k l => by
    have := V.rep_mul_eta_eq p g (Pi.single l 1)
    rw [mulVec_single_one] at this
    rw [realSquareMatrix_eq_cast, realSquareMatrix_eq_cast, realSquareMatrix_eq_cast, ← map_mul, ← map_mul, show (ratMatrixToRealHom _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm,
      V.v.translateWitt (mul_le_pow_add5 (mul_le_pow_add5 (V.r k) (V.r l)) h), mul_assoc, (V.countable_algebraicClosure_rat c).eq, ← mul_assoc, mul_assoc _ _ η, show linearCombo2 F ρ₀ (Gᵀ l) * η = _ from this]
    refine (hτ _).trans (sum_congr rfl fun i _ => ?_)
    rw [AddMonoidHom.map_trace (τ i), Matrix.map_mul, Matrix.map_mul, map_ringHom_repCombination, map_ringHom_repCombination, ratMatrix_map_ringHom]; rfl
  simp only [show ∀ x, rhoCombination ρ₀ x = linearCombo2 ℝ ρ₀ x from fun _ => rfl, repCombination_mulVec]
  simp only [rhoCombination, pow_two, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum,
    trace_smul, k, smul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
variable {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ} (he : ∀ i, (hqMem3 F (e₀ i), e i) ∈ UniformPowerComparison P)
  (ht : ∀ i, (hqMem3 F (t₀ i), t i) ∈ UniformPowerComparison G ∧ Commute (hqMem3 F (t₀ i)) ε) (f₀ : ∀ i, reindexRat (t₀ i) y₀ = y₀)
include hτ he ht f₀
theorem boundedCoannihilator {q : ℝ} {i} (h : ∀ k, ∀ u ∈ D₀.pp (point2 ε G y₀ (τ k) y), reindexRat (t₀ i) u = u →
    (rhoCombination ρ₀ u ^ 2 * realSquareMatrix (e₀ i)).trace = q * (u ⬝ᵥ killingMatrix2 D₀.L ℝ *ᵥ u)) (m : v ∈ D.pp y) (f : reindexRat (t i) v = v) :
    (rhoCombination ρ v ^ 2 * realSquareMatrix (e i)).trace = q * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := by
  rw [V.trace_power_relation hτ p g (he i) (p.inv i).2.2.2.2.2.1, (g.hPolar hτ (y₀ := y₀)).1, mul_sum]
  exact sum_congr rfl fun k _ => h k _ (g.pp _ m) (fixed_by_involution_preserved _ (ht i) (f₀ i) f).1
theorem pair2 {σ : F →+* ℝ} (n : σ j < 0) {z} (hz : ∀ i, P.map (τ i) * z = z₀ * P.map (τ i)) (hzAdjoin : z ∈ Algebra.adjoin ℝ {realSquareMatrix a})
    (h₀ : y₀ ∈ D₀.X) (h₁ : reindexRat ι y₀ ∈ D.X) (nonsing_inv_mul_eq_one : ∀ i, D.EquivariantBasisChanges D (t i) ∧ t i * t i = 1 ∧ (∀ w ∈ boundedIntegralGeneratorData D, w * t i = t i * w) ∧ reindexRat (t i) (reindexRat ι y₀) = reindexRat ι y₀)
    (totalVariationDistance : ∀ v ∈ D.pp (reindexRat ι y₀), (∀ i, reindexRat (t i) v = -v) → v = 0) (rk : (e 0).trace = (e 1).trace) : Pair D m ρ (coordForm P backMap) a z t e := by
  have sk : ∀ A B, (A, B) ∈ UniformPowerComparison P → Aᵀ * hqMem3 F backMap = -(hqMem3 F backMap * A) → Bᵀ * coordForm P backMap + coordForm P backMap * B = 0 := fun A B h k => by
    rw [adjoin_eq_ev h (neg_pair_mem h) (k.trans (mul_neg _ _).symm), mul_neg, neg_add_cancel]
  have hIdem : ∀ i, e i * e i = e i := fun i => V.v.huSpec3 (mul_le_pow_add5 (he i) (he i)) (he i) ((castMatrix_mul6 _ _).symm.trans (congrArg _ (p.inv i).2.2.2.1))
  have hInvProp := fun i => (p.inv i).2.2.2.2.2.1
  have hCommute : ∀ i k, P.map (τ k) * realSquareMatrix (e i) = realSquareMatrix (e₀ i) * P.map (τ k) := fun i k => (embedding_intertwines _ (he i)).trans (by rw [ratMatrix_map_ringHom]; rfl)
  have d := V.det p
  refine ⟨fun i k => ⟨V.v.huSpec3 (sub_pair_mem (mul_le_pow_add5 (V.r i) (V.r k)) (mul_le_pow_add5 (V.r k) (V.r i))) (V.r' fun l => D.L.c i l k) ?_,
    sk _ _ (V.r i) (repCombination_transpose_skew p _), V.v.stabilizer_proj_eq_of_cond_indep V.a (V.r i) ((repCombination_commute_center p _).symm.smul_left s)⟩, ⟨?_, d, sk _ _ V.a (by
      rw [transpose_smul, smul_mul_assoc, cast_transpose_mul_eq_neg_of_skew p.cm.2.2.1, mul_smul_comm, smul_neg]), irreducible_minpoly_of_isUnit_adjoin (V.scaleParameter p n).1 (V.scaleParameter p n).2, ?_, hzAdjoin, ω (s ^ 2 * j),
      (g.lieCenter _).2 ⟨_, rfl⟩, fun i => V.v.huSpec3 (V.r' _) (mul_le_pow_add5 V.A_comp_add (V.r i)) ?_, fun w m => ?_⟩, fun i => ⟨(nonsing_inv_mul_eq_one i).1, (nonsing_inv_mul_eq_one i).2.1, (nonsing_inv_mul_eq_one i).2.2.1,
      hIdem i, adjoin_eq_ev (he i) (he i) ((castMatrix_mul6 _ᵀ _).symm.trans ((congrArg _ (p.inv i).2.2.2.2.1).trans (castMatrix_mul6 _ _))),
      V.v.stabilizer_proj_eq_of_cond_indep V.a (he i) ((Commute.map (hInvProp i) (ratMatrixAlgHom F)).smul_left s), fun x => ?_⟩, fun i y hy f => ?_,
    p.prop.imp fun q h => ⟨h.1, fun i y hy f v => V.boundedCoannihilator hτ p g he ht f₀ fun k => h.2 i _ (g.mem_hom_iff_intertwines _ h₀ h₁ hy) (fixed_by_involution_preserved _ (ht i) (f₀ i) f).2⟩,
    Nat.cast_injective ((trace_eq_rank_of_idempotent4 (hIdem 0)).symm.trans (rk.trans (trace_eq_rank_of_idempotent4 (hIdem 1)))), ?_, _, h₁, fun i => (nonsing_inv_mul_eq_one i).2.2.2, totalVariationDistance⟩
  · rw [show padicVal F _ = ad D.L F (Pi.single i 1) *ᵥ Pi.single k 1 by ext; simp [ad, padicVal, Pi.single_apply], mulVec_mulVec, g.l, ← mulVec_mulVec,
      repCombination_bracket p, mulVec_single_one, mulVec_single_one]; rfl
  · rw [coordForm, ← transpose_map, transpose_mul, transpose_mul, transpose_transpose, show (hqMem3 F backMap)ᵀ = -hqMem3 F backMap from
      (congrArg (hqMem3 F) p.cm.1).trans (map_neg (ratMatrixAlgHom F) _), Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact Matrix.map_neg _ (map_neg _) _
  · rw [descended_form_mul_eq_sum hτ hz, coordForm_real_sum hτ, mul_sum, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hz, transpose_mul, Matrix.mul_assoc _ z₀ᵀ, ← Matrix.add_mul, ← Matrix.mul_add,
        p.cm.2.2.2.2.1, Matrix.mul_zero, Matrix.zero_mul]
  · rw [smul_mul_assoc, one_mul, ← map_smul]
    exact congrArg _ (funext fun k => congrFun₂ (g.o _) k i)
  · obtain ⟨f, rfl⟩ := (g.lieCenter w).1 m
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
    exact (aeval_algHom_apply ω.toRatAlgHom _ Q ▸ aeval_mem_adjoin_singleton ℚ _ : ω.toRatAlgHom _ ∈ Algebra.adjoin ℚ _)
  · have k : hqMem3 F (t₀ i) *ᵥ G *ᵥ padicVal F x = G *ᵥ padicVal F (t i *ᵥ x) := by rw [mulVec_mulVec, ← progression2.1 (ht i).1, ← ratCastMatrix_mulVec, mulVec_mulVec]
    exact ⟨fun h => V.v.stabilizer_proj_eq_of_cond_indep (V.r' x) (he i) ((fixed_iff_commute_idempotent p i _).1 (by rw [k,        h])), fun h => g.g.eq_of_proj_mulVec_eq (k.symm.trans ((fixed_iff_commute_idempotent p i _).2
      (V.v.commute_of_descended_commute (V.r' x) (he i) (V.rep_mul_eta_eq p g _) (V.countable_algebraicClosure_rat (hInvProp i)) h)))⟩
  · have k := fun k => p.two i _ (g.mem_hom_iff_intertwines (τ k) h₀ h₁ hy) (fixed_by_involution_preserved _ (ht i) (f₀ i) f).2
    have J := fun k => V.J (y := y) (y₀ := y₀) p (τ k) (hz k)
    exact ⟨eq_of_forall_map_mul_eq hτ d fun l => (mem_intertwiner_iff.1 (mul_le_pow_add5 (pow_mem5 (mem_intertwiner_iff.2 (J l) :) 2) (mem_intertwiner_iff.2 (hCommute i l) :) :)).trans
      ((congrArg (· * _) (k l).1).trans (by rw [Matrix.mul_neg, Matrix.neg_mul, hCommute])), fun v u n => dotProduct_pos_of_forall_components hτ d J n fun l =>
      (k l).2 _ (by rw [mulVec_mulVec, ← hCommute, ← mulVec_mulVec, u])⟩
  have e0 := (p.inv 0).2.2.2.1
  obtain ⟨w, -, hw⟩ := exists_cyclic_vector_of_finrank_le (fun _ => kerFixedField p.cm.2.2.2.1) (W := tensor2 (e₀ 1) (e₀ 0)) (fun c m v h => by
    rw [mem_kernelImage_iff e0] at h ⊢
    simp only [mulVec_mulVec, fun i => commute_of_mem_adjoin (hInvProp i).symm m]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, h.2]; exact ⟨rfl, mulVec_zero _⟩) (by have := rank_eq_rank_mul_add_finrank_meet (e₀ 1) (e₀ 0); have := p.cross.2.1; omega)
  obtain ⟨x₀, hx⟩ := V.v.jet_block_map_eq_top (padicVal F w)
  refine (rank_eq_rank_mul_add_finrank_meet (e 1) _).trans_le (Nat.add_le_add_left (finrank_le_natDegree2 (w := x₀) fun x h => ?_) _)
  rw [mem_kernelImage_iff (hIdem 0)] at h
  have k : ∀ A B x, (A, B) ∈ UniformPowerComparison P → A *ᵥ P *ᵥ padicVal F x = P *ᵥ padicVal F (B *ᵥ x) := fun A B x h => by
    rw [mulVec_mulVec, ← progression2.1 h, ← ratCastMatrix_mulVec, mulVec_mulVec]
  obtain ⟨A, m, u⟩ := evalRight (W := linearCombo (hqMem3 F a₀) (padicVal F w)) (x := P *ᵥ padicVal F x) fun φ => by
    obtain ⟨c, m, u⟩ := hw ((mem_kernelImage_iff e0).2 ⟨(functional_comp_ratMatrix_mulVec φ _ _).symm.trans (by rw [k _ _ x (he 0), h.1]), (functional_comp_ratMatrix_mulVec φ _ _).symm.trans (by
      rw [k _ _ x (he 1), h.2]; ext; simp [padicVal, mulVec, dotProduct])⟩)
    exact ⟨_, ratMatrix_mem_adjoin m, (ratCastMatrix_mulVec _ _).trans (congrArg (padicVal F) u)⟩
  obtain ⟨B, m', h'⟩ := V.up m
  refine ⟨B, m', V.v.eq_of_proj_mulVec_eq ((k _ _ _ h').symm.trans ?_)⟩
  rw [hx, mulVec_mulVec, (V.hCommute16 (commute_of_mem_adjoin rfl m).symm).eq, ← mulVec_mulVec, show A *ᵥ _ = _ from u, mulVec_mulVec, V.v.fix]
end SquareAdjoinWitness

end PureShimura2.ModularFunctionBounds.ScalarDescent
