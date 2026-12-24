/- Reading edition
Studies rational embeddings scaling Killing forms between Lie data, proving intertwining
with brackets, exponentials and fixed points, and transfers of trace vanishing and bounded
local boxes along the embedding.
-/

import P.PureShimura.L.LocalBoxesAndCommutingSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SameWeightHeightLe
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.SubdataAndModularForms.U PureShimura2.ModularFunctionBounds.GaloisTransferData Submodule
open scaleFactor5.SpanProjection (IsAdCompatible basePoint_mem restrictedStabilizer hxBound3)
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn FrameworkConditions approxClosure)
open N.A (cartanInnerProduct IsZeroWeightSupported cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm mk_eq_of_eventuallyEq)
open NormedSpace (exp)
open scoped N.NilpotentOrbitDegeneration
section
variable {D₀ D H : Datum2} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω A B : SquareMatrix D.n ℚ} {A₀ B₀ : SquareMatrix D₀.n ℚ}
theorem hqMem3 {R : Type} [CommRing R] {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem growthRate {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} : A.rank = b ↔ Function.Injective A.mulVec := by
  have := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact ⟨fun h => (LinearMap.ker_eq_bot (f := A.mulVecLin)).1 (finrank_eq_zero.1 (by unfold rank at h; omega)), fun h => by
    rwa [(LinearMap.ker_eq_bot (f := A.mulVecLin)).2 h, finrank_bot] at this⟩
theorem evaluation_eq_and_mem_of_height_bounds {R : Type} [CommRing R] {a b c : ℕ} {φ : Matrix (Fin a) (Fin b) R} (h : Function.Injective φ.mulVec)
    {A B : Matrix (Fin b) (Fin c) R} (e : φ * A = φ * B) : A = B := hqMem3 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])
theorem jacobian_det_ne_zero_of_relations {n : ℕ} {V : Submodule ℝ (Vec2 n ℝ)} {A : SquareMatrix n ℝ} {x : Vec2 n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l hl => (hxBound3 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((mem_dualAnnihilator l).1 hl _ (h t)))))
theorem derived_top_eq_top_of_irreducible (s : isIrreducibleDatum D) : D.shiftDerivation ⊤ = ⊤ := (s.2 (D.shiftDerivation ⊤) fun x y _ => subset_span ⟨x, trivial, y, trivial, rfl⟩).resolve_left fun e =>
  s.1 (eq_zero_of_ad_eq_zero D.mem (hqMem3 fun z => (ad_eq_zero_of_shift_bot e _ mem_realSpan_top z mem_realSpan_top).trans (zero_mulVec z).symm))
theorem embed2 (s : isIrreducibleDatum D) {K : RationalSubspace D.n} (h : ∀ y ∈ D.X, ∀ y' ∈ D.X, y - y' ∈ project2 K) (v : Vec2 D.n ℚ) : v ∈ K := by
  have a : ∀ Z, ∀ v ∈ scaleFactor5.SpanProjection.fourPermutations D, ad D.L ℝ Z *ᵥ v ∈ project2 K := fun Z => (span_le (p := (project2 K).comap (ad D.L ℝ Z).mulVecLin)).2
    fun y m => jacobian_det_ne_zero_of_relations fun t => h _ (by rw [← ad_smul]; exact exp_ad_mem_hermitianDomain _ m) y m
  have J := (s.2 (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ scaleFactor5.SpanProjection.fourPermutations D, φ ∘ v = u}) fun x y m => (span_le (p := comap (ad D.L ℚ x).mulVecLin
      (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ scaleFactor5.SpanProjection.fourPermutations D, φ ∘ v = u}))).2 (by
    rintro _ ⟨φ, v, m, rfl⟩
    exact subset_span ⟨φ, _, scaleFactor5.SpanProjection.ideal_bounded (countable_algebraicClosure_rat x) m, by rw [ad_rat_cast_real, functional_comp_realMatrix_mulVec]; rfl⟩) m).resolve_left fun e => s.1 (funext fun i =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (e.le (subset_span ⟨φ, _, subset_span basePoint_mem, rfl⟩)) i)
  refine span_le.2 ?_ ((derived_top_eq_top_of_irreducible s).ge (mem_top (x := v)))
  rintro _ ⟨x, -, u, -, rfl⟩
  refine (span_le (p := K.comap (ad D.L ℚ x).mulVecLin)).2 ?_ (J.ge (mem_top (x := u)))
  rintro _ ⟨φ, v, m, rfl⟩
  exact (functional_comp_realMatrix_mulVec φ _ v ▸ mem_real_span_iff_rho_add_central.1 (ad_rat_cast_real (L := D.L) x ▸ a _ v m) φ :)
theorem eq_zero_of_degenerate (s : isIrreducibleDatum D₀) (h : ∀ z, ∃ B : SquareMatrix D.n ℚ, ι * ad D₀.L ℚ z = B * ι) {v} (d : v ≠ 0) (e : ι *ᵥ v = 0) : ι = 0 :=
  hqMem3 fun u => ((s.2 (LinearMap.ker ι.mulVecLin) fun x y m => show ι *ᵥ _ = 0 by
    obtain ⟨B, q⟩ := h x
    rw [mulVec_mulVec, q, ← mulVec_mulVec, show ι *ᵥ y = 0 from m, mulVec_zero]).resolve_left (fun z => d (z.le e))).ge trivial |>.trans
      (zero_mulVec u).symm
theorem mulVec_injective_of_ne_zero (s : isIrreducibleDatum D) (w : ω ∈ boundedIntegralGeneratorData D) (d : ω ≠ 0) : Function.Injective ω.mulVec :=
  (injective_iff_map_eq_zero ω.mulVecLin).2 fun _ e => by_contra fun z => d (eq_zero_of_degenerate s (fun z => ⟨_, w z⟩) z e)
def adCentralizer2 (D : Datum2) : Subalgebra ℚ (SquareMatrix D.n ℚ) := Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ))
theorem degreeBlock : ω ∈ adCentralizer2 D ↔ ω ∈ boundedIntegralGeneratorData D := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
theorem computable_nat_mul (a : A ∈ boundedIntegralGeneratorData D) (b : B ∈ boundedIntegralGeneratorData D) : A * B ∈ boundedIntegralGeneratorData D := degreeBlock.1 (mul_mem (degreeBlock.2 a) (degreeBlock.2 b))
theorem sub_mem3 (a : A ∈ boundedIntegralGeneratorData D) (b : B ∈ boundedIntegralGeneratorData D) : A - B ∈ boundedIntegralGeneratorData D := degreeBlock.1 (sub_mem (degreeBlock.2 a) (degreeBlock.2 b))
theorem cone2 : 1 ∈ boundedIntegralGeneratorData D := degreeBlock.1 (one_mem _)
theorem consequence_of_common_and_shared {V : RationalSubspace D.n} (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) → w = 0) : ∃ π : SquareMatrix D.n ℚ, (∀ z, π *ᵥ z ∈ V) ∧
    (∀ z ∈ V, π *ᵥ z = z) ∧ ∀ A A' : SquareMatrix D.n ℚ, Aᵀ * killingMatrix2 D.L ℚ = killingMatrix2 D.L ℚ * A' → (∀ z ∈ V, A *ᵥ z ∈ V ∧ A' *ᵥ z ∈ V) → A * π = π * A := by
  choose b b1 b2 using fun i => exists_killing_orthogonal_projection V h (Pi.single i 1)
  have p : ∀ z, (of b)ᵀ *ᵥ z ∈ V ∧ ∀ x ∈ V, (z - (of b)ᵀ *ᵥ z) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 := fun z => by
    rw [mulVec_transpose, vecMul_eq_sum]
    refine ⟨sum_mem fun i _ => smul_mem _ _ (b1 i), fun x m => ?_⟩
    nth_rw 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (b2 i x m)
  refine ⟨_, fun z => (p z).1, fun z m => (sub_eq_zero.1 (h _ (sub_mem m (p z).1) (p z).2)).symm, fun A A' a c => hqMem3 fun z =>
    sub_eq_zero.1 (h _ (by simp only [← mulVec_mulVec]; exact sub_mem (c _ (p z).1).1 (p _).1) fun x m => ?_)⟩
  have := (p z).2 _ (c x m).2
  rw [mulVec_mulVec, ← a, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_sub] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_sub_sub_cancel_left _ _ (A *ᵥ z), sub_dotProduct, this, (p _).2 x m, sub_self]
theorem joinedRays (s : isIrreducibleDatum D) : ∃ (x : Vec2 D.n ℚ) (π : SquareMatrix D.n ℚ), x ≠ 0 ∧ (∀ ω ∈ boundedIntegralGeneratorData D, ω * π = π * ω) ∧ π *ᵥ x = x ∧
    ∀ z, ∃ ω ∈ boundedIntegralGeneratorData D, ω *ᵥ x = π *ᵥ z := by
  obtain ⟨x, d⟩ : ∃ x, x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x ≠ 0 := by
    by_contra! c
    exact killing_det_ne_zero (R := ℚ) D.mem ((congrArg det (matrix_ext_of_dot_mul_vec (B := 0) fun u v => by
      have := c (u + v)
      simp only [mulVec_add, add_dotProduct, dotProduct_add, c, killing_symm v u, zero_mulVec, dotProduct_zero] at this ⊢
      linarith)).trans (have : Nonempty (Fin D.n) := ⟨⟨0, hNormLeR s⟩⟩; det_zero))
  obtain ⟨π, p1, p2, hPi⟩ := consequence_of_common_and_shared (V := (adCentralizer2 D).toSubmodule.map (toLin'.toLinearMap.flip x)) (by
    rintro _ ⟨ω, w, rfl⟩ h
    by_contra z
    obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (mulVec_injective_of_ne_zero s (degreeBlock.1 w) fun e => z (by rw [e, map_zero]))
    have := h _ ⟨u⁻¹.1, degreeBlock.2 fun z => Commute.units_inv_left (degreeBlock.1 w z), rfl⟩
    change (u.1 *ᵥ x) ⬝ᵥ _ *ᵥ _ *ᵥ x = 0 at this
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, (GaloisTransferData.slotOf (degreeBlock.1 w)).killingMatrix2, mulVec_mulVec, mul_assoc, u.mul_inv, mul_one] at this
    exact d this)
  exact ⟨x, π, fun e => d (by simp [e]), fun ω w => hPi ω ω (GaloisTransferData.slotOf w).killingMatrix2 (by
    rintro _ ⟨ω', w', rfl⟩; exact and_self_iff.2 ⟨_, (adCentralizer2 D).mul_mem (degreeBlock.2 w) w', (mulVec_mulVec x ω ω').symm⟩), p2 x ⟨1, (adCentralizer2 D).one_mem, one_mulVec x⟩,
    fun z => (p1 z).imp fun _ a => ⟨degreeBlock.1 a.1, a.2⟩⟩
theorem induction_on_exp_ad {P : SquareMatrix D.n ℝ → Prop} (o : P 1) (s : ∀ g x, P g → P (g * exp (ad D.L ℝ x))) : ∀ g ∈ FrameworkConditions D, P g := fun g m =>
  isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a p => by
    have i := nonsing_inv_mul a (isAut_of_mem_component p).1.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' a 1 i).eventually
      (controlled_approx_of_same_point (D := D) Filter.univ_mem))] with b q r
    obtain ⟨x, -, e⟩ := r (isAut_of_mem_component (mul_mem_component (inv_mem_component p) q)).1
    obtain rfl : b = a * exp (ad D.L ℝ x) := by rw [e, id, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
    exact ⟨s a x, fun k => by simpa only [mul_assoc, ad_neg, exp_mul_exp_neg2, mul_one] using s _ (-x) k⟩) (fun _ _ _ _ _ _ u v => v ∘ u) one_mem_component m o
theorem cast_injective3 {a b : ℕ} : Function.Injective (realMatrix : Matrix (Fin a) (Fin b) ℚ → _) := map_injective Rat.cast_injective
theorem commute_of_mem_framework {g P : SquareMatrix D.n ℝ} (m : g ∈ FrameworkConditions D) (p : IsAdCompatible D P) : P * g = g * P :=
  induction_on_exp_ad (P := (Commute P ·)) (.one_right _) (fun _ x k => k.mul_right (Commute.exp_right (p x).symm)) g m
theorem commute_of_cast_mem (m : realSquareMatrix A ∈ FrameworkConditions D) : ∀ ω ∈ boundedIntegralGeneratorData D, ω * A = A * ω := fun _ w => cast_injective3 (by rw [ratMatrixToReal_mul, ratMatrixToReal_mul]; exact commute_of_mem_framework m (centralizer_cast_slot w))
variable (ι A₀ A) in
def Intertwines3 : Prop := A * ι = ι * A₀ ∧ ∀ ω ∈ boundedIntegralGeneratorData D, ω * A = A * ω
theorem Intertwines3.one2 : Intertwines3 ι 1 1 := ⟨by simp, by simp⟩
theorem Intertwines3.mul (a : Intertwines3 ι A A₀) (b : Intertwines3 ι B B₀) : Intertwines3 ι (A * B) (A₀ * B₀) :=
  ⟨by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, Matrix.mul_assoc], fun ω w => Commute.mul_right (a.2 ω w) (b.2 ω w)⟩
theorem Intertwines3.add (a : Intertwines3 ι A A₀) (b : Intertwines3 ι B B₀) : Intertwines3 ι (A + B) (A₀ + B₀) :=
  ⟨by rw [Matrix.add_mul, a.1, b.1, Matrix.mul_add], fun ω w => Commute.add_right (a.2 ω w) (b.2 ω w)⟩
theorem Intertwines3.sub2 (a : Intertwines3 ι A A₀) (b : Intertwines3 ι B B₀) : Intertwines3 ι (A - B) (A₀ - B₀) :=
  ⟨by rw [Matrix.sub_mul, a.1, b.1, Matrix.mul_sub], fun ω w => Commute.sub_right (a.2 ω w) (b.2 ω w)⟩
theorem Intertwines3.smul (a : Intertwines3 ι A A₀) (c : ℚ) : Intertwines3 ι (c • A) (c • A₀) :=
  ⟨by rw [Matrix.smul_mul, a.1, Matrix.mul_smul], fun ω w => Commute.smul_right (a.2 ω w) c⟩
theorem Intertwines3.modularAction (a : Intertwines3 ι A A₀) (w : ω ∈ boundedIntegralGeneratorData D) (x) : A *ᵥ ω *ᵥ ι *ᵥ x = ω *ᵥ ι *ᵥ A₀ *ᵥ x := by
  simp only [mulVec_mulVec, ← a.1, ← Matrix.mul_assoc, a.2 ω w]
variable (b : AdmissibleExtension D₀ D ι N X)
include b
theorem Intertwines3.ad (x) : Intertwines3 ι (ad D.L ℚ (ι *ᵥ x)) (ad D₀.L ℚ x) := ⟨(b.2.2.1 x).symm, fun _ w => w _⟩
theorem Intertwines3.eq (a : Intertwines3 ι A A₀) (c : Intertwines3 ι B B₀) (e : A₀ = B₀) : A = B := unique_of_compatible b a.2 c.2 (by rw [a.1, c.1, e])
theorem Intertwines3.stabilizer_proj_eq_of_cond_indep (s₀ : isIrreducibleDatum D₀) (a : Intertwines3 ι A A₀) : ∀ ω ∈ boundedIntegralGeneratorData D₀, ω * A₀ = A₀ * ω := fun _ w => let ⟨ω, w, e⟩ := exists_centralizer_transport s₀ b w
  evaluation_eq_and_mem_of_height_bounds (growthRate.1 b.2.1) (by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, ← a.1, ← Matrix.mul_assoc, a.2 ω w, Matrix.mul_assoc, ← e,
    ← Matrix.mul_assoc,          a.1, Matrix.mul_assoc])
theorem Intertwines3.ad_sandwich_eq_of_intertwine {C A' B' C' : SquareMatrix D.n ℚ} {C₀ A₀' matB C₀' : SquareMatrix D₀.n ℚ} (a : Intertwines3 ι A A₀) (c : Intertwines3 ι B B₀) (d : Intertwines3 ι C C₀) (a' : Intertwines3 ι A' A₀')
    (c' : Intertwines3 ι B' matB) (d' : Intertwines3 ι C' C₀') (h : ∀ x, A₀ * PureShimura2.ad D₀.L ℚ (B₀ *ᵥ x) * C₀ = A₀' * PureShimura2.ad D₀.L ℚ (matB *ᵥ x) * C₀') (x) :
    A * PureShimura2.ad D.L ℚ (B *ᵥ x) * C = A' * PureShimura2.ad D.L ℚ (B' *ᵥ x) * C' := gen b (P := LinearMap.eqLocus
      (LinearMap.mulRight ℚ C ∘ₗ LinearMap.mulLeft ℚ A ∘ₗ adLinear D.L ℚ ∘ₗ B.mulVecLin)
      (LinearMap.mulRight ℚ C' ∘ₗ LinearMap.mulLeft ℚ A' ∘ₗ adLinear D.L ℚ ∘ₗ B'.mulVecLin)) (fun ω w x => by
    change A * PureShimura2.ad D.L ℚ (B *ᵥ _) * C = A' * PureShimura2.ad D.L ℚ (B' *ᵥ _) * C'
    rw [c.modularAction w, c'.modularAction w, (GaloisTransferData.slotOf w).ad, (GaloisTransferData.slotOf w).ad, ← mul_assoc, ← mul_assoc, ← a.2 ω w, ← a'.2 ω w, mul_assoc ω, mul_assoc ω, mul_assoc ω,
      mul_assoc ω, Intertwines3.eq b ((a.mul (.ad b _)).mul d) ((a'.mul (.ad b _)).mul d') (h x)]) x
theorem eq_zero_of_posDef_adjoint_trace (s₀ : isIrreducibleDatum D₀) (s : isIrreducibleDatum D) (a : Intertwines3 ι A A₀) (h : ∀ ω ∈ boundedIntegralGeneratorData D₀, (ω * A₀).trace = 0) (w : ω ∈ boundedIntegralGeneratorData D) : (ω * A).trace = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, -⟩ := transportModel s₀ s b
  have tr : ∀ {k} (A : SquareMatrix k ℚ), (realMatrix A).trace = A.trace := fun A => by simp [realMatrix, trace]
  rw [← Rat.cast_eq_zero (α := ℝ), ← tr, ratMatrixToReal_mul, ← mul_one (realMatrix ω), ← e1, Finset.mul_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, q⟩ := (p i).2.2.2 _ (centralizer_cast_slot w)
  rw [q, smul_mul_assoc, trace_smul, ← (S i).hOrderAux, Matrix.mul_assoc, section_intertwine (p i) (S i) (t₀ := realMatrix A₀) (by rw [← ratMatrixToReal_mul, a.1, ratMatrixToReal_mul])
    (fun _ => slot_commute_rat a.2) (fun _ => slot_commute_rat (a.stabilizer_proj_eq_of_cond_indep b s₀)), ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact smul_eq_zero_of_right _ ((span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (realMatrix A₀)))).2 (by
    rintro _ ⟨ω, w, rfl⟩
    exact (congrArg trace (ratMatrixToReal_mul ω A₀).symm).trans ((tr _).trans (Rat.cast_eq_zero.2 (h ω w)))) (mem_span_rational_commutant (S i).pm.1))
theorem trace_triple_ad_transfer (s₀ : isIrreducibleDatum D₀) (s : isIrreducibleDatum D) {C : SquareMatrix D.n ℚ} {C₀ : SquareMatrix D₀.n ℚ} (a : Intertwines3 ι A A₀) (c : Intertwines3 ι B B₀) (d : Intertwines3 ι C C₀)
    (h : ∀ x y, (A₀ * ad D₀.L ℚ (B₀ *ᵥ x) * ad D₀.L ℚ (C₀ *ᵥ y)).trace = 0) (x y) :
    (A * ad D.L ℚ (B *ᵥ x) * ad D.L ℚ (C *ᵥ y)).trace = 0 := map_mem_of_mem_span_span (V := ⊥) (((LinearMap.mul ℚ _).compl₁₂
      (LinearMap.mulLeft ℚ A ∘ₗ adLinear D.L ℚ ∘ₗ B.mulVecLin) (adLinear D.L ℚ ∘ₗ C.mulVecLin)).compr₂ (traceLinearMap _ ℚ ℚ)) (by
    rintro _ ⟨ω, x, w, rfl⟩ _ ⟨ω', y, w', rfl⟩
    change (A * ad D.L ℚ (B *ᵥ _) * ad D.L ℚ (C *ᵥ _)).trace = 0
    have k := a.mul (Intertwines3.ad b (B₀ *ᵥ x))
    rw [c.modularAction w, d.modularAction w', (GaloisTransferData.slotOf w).ad, (GaloisTransferData.slotOf w').ad, ← mul_assoc A, ← a.2 ω w, mul_assoc ω, mul_assoc ω, ← mul_assoc _ ω', ← k.2 ω' w',
      mul_assoc ω', ← mul_assoc ω]
    exact eq_zero_of_posDef_adjoint_trace b s₀ s (k.mul (.ad b _)) (fun ω w => by
      rw [← mul_assoc, ← mul_assoc, a.stabilizer_proj_eq_of_cond_indep b s₀ ω w, mul_assoc A₀, ← (GaloisTransferData.slotOf w).ad, mulVec_mulVec, c.stabilizer_proj_eq_of_cond_indep b s₀ ω w, ← mulVec_mulVec, h])
      (computable_nat_mul w w')) x (b.2.2.2.2.2 trivial) y (b.2.2.2.2.2 trivial)
end
variable {D H : Datum2} {l : SquareMatrix D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : Vec2 D.n ℝ} {q : ℚ}
  {y : Vec2 H.n ℝ} {n W : ℕ}
theorem cast_smul6 {a b : ℕ} (q : ℚ) (A : Matrix (Fin a) (Fin b) ℚ) : realMatrix (q • A) = (q : ℝ) • realMatrix A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem cast_add7 {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℚ) : realMatrix (A + B) = realMatrix A + realMatrix B := Matrix.ext fun _ _ => Rat.cast_add _ _
theorem realMatrix_killingMatrix (D : Datum2) : realMatrix (killingMatrix2 D.L ℚ) = killingMatrix2 D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem cancel_scaled_killing_left {R : Type} [Field R] [CharZero R] {m : ℕ} {q : R} (d : q ≠ 0) {A B : Matrix (Fin H.n) (Fin m) R}
    (e : q • killingMatrix2 H.L R * A = q • killingMatrix2 H.L R * B) : A = B := evaluation_eq_and_mem_of_height_bounds (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ d) (killing_det_ne_zero H.mem)).isUnit))) e
theorem adjoin_eq_ev {R : Type} [Field R] [CharZero R] {q : R} (d : q ≠ 0) {φ : Matrix (Fin D.n) (Fin H.n) R} {ψ : Matrix (Fin H.n) (Fin D.n) R}
    (p : q • killingMatrix2 H.L R * ψ = φᵀ * killingMatrix2 D.L R) {A A' : SquareMatrix D.n R} {B B' : SquareMatrix H.n R} (a : A'ᵀ * killingMatrix2 D.L R = killingMatrix2 D.L R * A)
    (b : B'ᵀ * killingMatrix2 H.L R = killingMatrix2 H.L R * B) (e : A' * φ = φ * B') : ψ * A = B * ψ := cancel_scaled_killing_left d (by
  rw [← Matrix.mul_assoc, p, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc, ← p,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_smul_comm, b, smul_mul_assoc])
theorem mulVec_exp_intertwine {a b : ℕ} {α : Matrix (Fin a) (Fin b) ℝ} {A : SquareMatrix b ℝ} {A' : SquareMatrix a ℝ} (h : α * A = A' * α) (y) :
    α *ᵥ exp A *ᵥ y = exp A' *ᵥ α *ᵥ y := sub_left_injective (b := α *ᵥ y) ((mulVec_sub _ _ _).symm.trans (LinearGroup.DomainOrbitGeometry.intertwine_exp_sub (V := ⊤)
  (fun _ _ => trivial) trivial (fun v _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (by rw [mulVec_mulVec, h, mulVec_mulVec])))
theorem mem_eqLocus_of_mulVec_eq {v : Vec2 D.n ℝ} (h : realMatrix l *ᵥ v = v) : v ∈ project2 (LinearMap.eqLocus l.mulVecLin .id) :=
  mem_real_span_iff_rho_add_central.2 fun f => (functional_comp_realMatrix_mulVec f l v).symm.trans (congrArg _ h)
theorem mem_realSpan_range_iff {v : Vec2 D.n ℝ} : v ∈ project2 (LinearMap.range φ.mulVecLin) ↔ ∃ u, realMatrix φ *ᵥ u = v := by
  rw [LinearMap.range_eq_map, map_real_span_mem]; exact ⟨fun ⟨u, _, e⟩ => ⟨u, e⟩, fun ⟨u, e⟩ => ⟨u, mem_realSpan_top, e⟩⟩
theorem realMatrix_ad_intertwine (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x) : realMatrix φ * ad H.L ℝ x = ad D.L ℝ (realMatrix φ *ᵥ x) * realMatrix φ :=
  (realSpan_le_iff (W := LinearMap.eqLocus (mulLinearMap ℝ (realMatrix φ) ∘ₗ adLinear H.L ℝ) ((mulLinearMap ℝ).flip (realMatrix φ) ∘ₗ adLinear D.L ℝ ∘ₗ (realMatrix φ).mulVecLin))).2
    (fun x _ => show realMatrix φ * ad H.L ℝ _ = ad D.L ℝ (realMatrix φ *ᵥ _) * realMatrix φ by rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, h]) mem_realSpan_top
variable (D H l φ ψ c q) in
structure EmbeddingData : Prop where
  S : FixedLocusEmbedding D l H φ c
  i : D.EquivariantBasisChanges D l
  q0 : 0 < q
  k : φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ
  p : q • killingMatrix2 H.L ℚ * ψ = φᵀ * killingMatrix2 D.L ℚ
namespace EmbeddingData
variable (Y : EmbeddingData D H l φ ψ c q)
include Y
theorem paired_row_product_of_base_input : ψ * φ = 1 := cancel_scaled_killing_left Y.q0.ne' (by rw [← Matrix.mul_assoc, Y.p, Y.k, mul_one])
theorem trace_duality_and_real_span (u) : realMatrix ψ *ᵥ realMatrix φ *ᵥ u = u := by rw [mulVec_mulVec, ← ratMatrixToReal_mul, Y.paired_row_product_of_base_input, realMatrix_one, one_mulVec]
theorem cast_ne_zero4 : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.2 Y.q0.ne'
theorem shifted_power_root_bound : (q : ℝ) • killingMatrix2 H.L ℝ * realMatrix ψ = (realMatrix φ)ᵀ * killingMatrix2 D.L ℝ := by rw [← realMatrix_killingMatrix, ← realMatrix_killingMatrix, ← cast_smul6, ← ratMatrixToReal_mul, Y.p, ratMatrixToReal_mul]; rfl
theorem killing_adjoint_eq (u v) : killingBilin D (realMatrix φ *ᵥ u) v = q * killingBilin H u (realMatrix ψ *ᵥ v) := by
  change (realMatrix φ *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v = q * (u ⬝ᵥ killingMatrix2 H.L ℝ *ᵥ realMatrix ψ *ᵥ v)
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Y.shifted_power_root_bound, ← mulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem real_ad_intertwine (u v) : realMatrix φ *ᵥ ⁅u, v⁆ = ⁅realMatrix φ *ᵥ u, realMatrix φ *ᵥ v⁆ :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (realMatrix_ad_intertwine (fun x => (Y.S.hom.2.2 x).1) u)).trans (mulVec_mulVec _ _ _).symm)
theorem realPeriodCoords (u) : ⁅c, realMatrix φ *ᵥ u⁆ = 0 := (realSpan_le_iff (W := LinearMap.ker (N.A.ad c ∘ₗ (realMatrix φ).mulVecLin))).2
  (fun x _ => (congrArg (⁅c, ·⁆) (realMatrix_mulVec_cast φ x)).trans (Y.S.hom.2.2 x).2) mem_realSpan_top
theorem mem_hom_iff_intertwines (m : y ∈ H.X) : realMatrix φ *ᵥ y + c ∈ D.X ∧ realMatrix l *ᵥ (realMatrix φ *ᵥ y + c) = realMatrix φ *ᵥ y + c := Y.S.commutant_bound_of_pow_sub.le ⟨y, m, rfl⟩
theorem exists_preimage_of_fixed {x} (m : x ∈ D.X) (e : realMatrix l *ᵥ x = x) : ∃ y ∈ H.X, realMatrix φ *ᵥ y + c = x := Y.S.commutant_bound_of_pow_sub.ge ⟨m, e⟩
theorem all {A : SquareMatrix D.n ℚ} {K : RationalSubspace D.n} (h : ∀ x ∈ IsTrivialOn D (realSquareMatrix l), ∀ x' ∈ IsTrivialOn D (realSquareMatrix l), realMatrix A *ᵥ x - realMatrix A *ᵥ x' ∈ project2 K) (u) : A *ᵥ φ *ᵥ u ∈ K :=
  embed2 Y.S.hom.1 (K := (K.comap A.mulVecLin).comap φ.mulVecLin) (fun y m y' m' => mem_realSpan_comap_iff.2 (mem_realSpan_comap_iff.2 (by
    rw [mulVec_sub, ← add_sub_add_right_eq_sub _ _ c, mulVec_sub]; exact h _ (Y.mem_hom_iff_intertwines m) _ (Y.mem_hom_iff_intertwines m')))) u
theorem norm_lower_bound_of_conjugate_bounds : l * φ = φ := hqMem3 fun u => by
  simpa using Y.all (A := 1) (fun x m x' m' => mem_eqLocus_of_mulVec_eq (by rw [realMatrix_one, one_mulVec, one_mulVec, mulVec_sub]; exact congrArg₂ _ m.2 m'.2)) u
theorem conditional_main (u) : realMatrix l *ᵥ realMatrix φ *ᵥ u = realMatrix φ *ᵥ u := by rw [mulVec_mulVec, ← ratMatrixToReal_mul, Y.norm_lower_bound_of_conjugate_bounds]
theorem hCombined3 : realMatrix l *ᵥ c = c := by simpa only [mulVec_add, Y.conditional_main, add_right_inj] using (Y.mem_hom_iff_intertwines basePoint_mem).2
theorem selectCoordinateBlock {x x'} (m : x ∈ IsTrivialOn D (realSquareMatrix l)) (m' : x' ∈ IsTrivialOn D (realSquareMatrix l)) : x - x' ∈ project2 (LinearMap.range φ.mulVecLin) := by
  obtain ⟨y, -, rfl⟩ := Y.exists_preimage_of_fixed m.1 m.2
  obtain ⟨y', -, rfl⟩ := Y.exists_preimage_of_fixed m'.1 m'.2
  exact mem_realSpan_range_iff.2 ⟨y - y', by rw [mulVec_sub, add_sub_add_right_eq_sub]⟩
theorem lie_mem_range {a x} (e : realMatrix l *ᵥ a = a) (m : x ∈ IsTrivialOn D (realSquareMatrix l)) : ⁅a, x⁆ ∈ project2 (LinearMap.range φ.mulVecLin) := jacobian_det_ne_zero_of_relations fun t => Y.selectCoordinateBlock ⟨by
  rw [← ad_smul]; exact exp_ad_mem_hermitianDomain _ m.1, (mulVec_exp_intertwine (by rw [mul_smul_comm, smul_mul_assoc, (rational_aut_has_family_property Y.i).1.2]; exact (congrArg
    (fun v => t • (ad D.L ℝ v * realSquareMatrix l)) e)) x).trans (congrArg _ m.2)⟩ m
theorem eq_zero_of_killing_orthogonal {v} (m : v ∈ project2 (LinearMap.range φ.mulVecLin)) (h : ∀ u, killingBilin D (realMatrix φ *ᵥ u) v = 0) : v = 0 := by
  obtain ⟨b, rfl⟩ := mem_realSpan_range_iff.1 m
  rw [(height_bound_of_offdiag basePoint_mem).auxNode (x := b) fun u => by simpa [Y.killing_adjoint_eq, Y.trace_duality_and_real_span, Y.q0.ne'] using h u, mulVec_zero]
theorem hConstraint {a} (e : realMatrix l *ᵥ a = a) (u) : ⁅a, realMatrix φ *ᵥ u⁆ = realMatrix φ *ᵥ ⁅realMatrix ψ *ᵥ a, u⁆ := sub_eq_zero.1 (Y.eq_zero_of_killing_orthogonal (sub_mem (bracket_mem_of_generators (by
    rintro a e _ ⟨u, rfl⟩
    have e : realMatrix l *ᵥ countable_algebraicClosure_rat a = countable_algebraicClosure_rat a := (realMatrix_mulVec_cast l a).trans (congrArg countable_algebraicClosure_rat e)
    exact cast_mem_realSpan (Y.all (fun x m x' m' => ad_rat_cast_real (L := D.L) a ▸ sub_mem (Y.lie_mem_range e m) (Y.lie_mem_range e m')) u)) a (mem_eqLocus_of_mulVec_eq e) _ (mem_realSpan_range_iff.2 ⟨u, rfl⟩))
    (mem_realSpan_range_iff.2 ⟨_, rfl⟩)) fun v => by
  rw [Y.real_ad_intertwine, ← sub_lie, ← lie_skew, map_neg, ← (height_bound_of_offdiag basePoint_mem).inv2, ← Y.real_ad_intertwine, Y.killing_adjoint_eq, mulVec_sub, Y.trace_duality_and_real_span, sub_self, map_zero, mul_zero])
theorem hSpec12 {a} (e : realMatrix l *ᵥ a = a) : ⁅c, a⁆ = 0 := Y.eq_zero_of_killing_orthogonal (by
    have := sub_mem (mem_realSpan_range_iff.2 ⟨_, (Y.hConstraint e H.y₀).symm⟩) (Y.lie_mem_range e (Y.mem_hom_iff_intertwines basePoint_mem))
    rwa [lie_add, sub_add_cancel_left, lie_skew] at this) fun u => by
  rw [← neg_eq_zero, ← (height_bound_of_offdiag basePoint_mem).inv2, Y.realPeriodCoords, map_zero, LinearMap.zero_apply]
theorem hWeight4 {a} (e : realMatrix l *ᵥ a = a) (v) : realMatrix ψ *ᵥ ⁅a, v⁆ = ⁅realMatrix ψ *ᵥ a, realMatrix ψ *ᵥ v⁆ := sub_eq_zero.1 ((height_bound_of_offdiag basePoint_mem).auxNode fun u =>
  mul_left_cancel₀ Y.cast_ne_zero4 (by
    rw [map_sub, mul_sub, ← Y.killing_adjoint_eq, ← neg_neg (killingBilin D _ _), ← (height_bound_of_offdiag basePoint_mem).inv2, Y.hConstraint e, Y.killing_adjoint_eq, (height_bound_of_offdiag basePoint_mem).inv2]; ring))
theorem mulVec_offset_eq_zero : realMatrix ψ *ᵥ c = 0 := (height_bound_of_offdiag basePoint_mem).eq_zero_of_degenerate fun u => by rw [← Y.trace_duality_and_real_span u, ← Y.hWeight4 Y.hCombined3, Y.realPeriodCoords, mulVec_zero]
theorem form_pullback_eq (v u) : 𝐐[D, realMatrix φ *ᵥ y + c] v (realMatrix φ *ᵥ u) = q * 𝐐[H, y] (realMatrix ψ *ᵥ v) u := by
  rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, IsZeroWeightSupported.mk_eq_of_eventuallyEq, (all_domains D).exceptionRateNNReal, add_lie, add_lie, Y.realPeriodCoords, add_zero, ← Y.real_ad_intertwine, Y.realPeriodCoords, add_zero, ← Y.real_ad_intertwine, ← mulVec_smul, ← mulVec_add,
    ← (all_domains H).exceptionRateNNReal, (height_bound_of_offdiag basePoint_mem).symm, Y.killing_adjoint_eq, (height_bound_of_offdiag basePoint_mem).symm, mul_neg]
theorem up (d : hasBoundedDenominator 1 φ) (w : q ≤ W) {T : ℝ} {u} (m : u ∈ BoxRow H y T) (m' : y ∈ H.X) : realMatrix φ *ᵥ u ∈ BoxRow D (realMatrix φ *ᵥ y + c) (W * T) := by
  obtain ⟨⟨a, rfl⟩, b⟩ := m
  obtain ⟨k, hK6, k1_2, e⟩ := denomBound_exists_scaled_lift d
  obtain rfl : k = 1 := by omega
  exact ⟨(e a).imp fun z e => (congrArg countable_algebraicClosure_rat (by simpa using e)).trans (realMatrix_mulVec_cast φ _).symm, by
    rw [Y.form_pullback_eq, Y.trace_duality_and_real_span]; exact mul_le_mul (by exact_mod_cast w) b ((height_bound_of_offdiag m').nonneg8 _) W.cast_nonneg⟩
theorem down2 (d : hasBoundedDenominator W ψ) (w : 1 ≤ W * q) (m' : y ∈ H.X) : ∃ k : ℝ, k ≠ 0 ∧ ∀ T, ∀ v ∈ BoxRow D (realMatrix φ *ᵥ y + c) T,
    k • realMatrix ψ *ᵥ v ∈ BoxRow H y (W ^ 3 * T) := by
  obtain ⟨k, hK6, k1_2, e⟩ := denomBound_exists_scaled_lift d
  refine ⟨k, Nat.cast_ne_zero.2 hK6.ne', ?_⟩
  rintro T _ ⟨⟨a, rfl⟩, b⟩
  have p := (localForm_le_of_orthogonal (Y.mem_hom_iff_intertwines m').1 (v := realMatrix φ *ᵥ realMatrix ψ *ᵥ castIntVecHom _ a) (by rw [Y.form_pullback_eq, mulVec_sub, Y.trace_duality_and_real_span, sub_self]; simp)).trans b
  have z := (height_bound_of_offdiag m').nonneg8 (realMatrix ψ *ᵥ castIntVecHom _ a)
  rw [Y.form_pullback_eq, Y.trace_duality_and_real_span] at p
  refine ⟨(e a).imp fun z e => (congrArg countable_algebraicClosure_rat e).trans ((ratCast_smul _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (realMatrix_mulVec_cast ψ _).symm)),
    (cartanForm_smul _ _).trans_le ?_⟩
  rw [pow_succ _ 2, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ k.cast_nonneg (Nat.cast_le.2 k1_2) 2) ((le_mul_of_one_le_left z (by exact_mod_cast w)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left p W.cast_nonneg))) z (by positivity)
end EmbeddingData

end PureShimura2.ModularFunctionBounds.SameWeightHeightLe
