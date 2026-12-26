/- Reading edition
Shows the adjoint representation is injective over ℚ-algebras and studies idempotents
commuting with the adjoint algebra, giving multiplicativity, commutation and the
construction of intertwining automorphisms.
-/

import P.PureShimura.A.AnalyticAndGaloisHypotheses
import P.PureShimura.S.StructureConstantAdjointAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ProjectionAlgebra
open Matrix Filter Topology PureShimura2.L Polynomial

theorem mem_span_bounded_products_of_mem_adjoin {F A ι : Type} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A] (f : ι → A) (T : Set ι) {a : A}
    (h : a ∈ Algebra.adjoin F (f '' T)) : a ∈ Submodule.span F
      {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ Module.finrank F A ∧ b = (w.map f).prod} := by
  let W := fun m => Submodule.span F {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ m ∧ b = (w.map f).prod}
  have hWLeSucc : ∀ m, W m ≤ W (m + 1) := fun m => Submodule.span_mono fun _ ⟨w, a, b, c⟩ => ⟨w, a, b.trans m.le_succ, c⟩
  have st : ∀ m, ∀ x ∈ T, ∀ b ∈ W m, f x * b ∈ W (m + 1) := fun m x hx =>
    (Submodule.span_le (p := (W (m + 1)).comap (LinearMap.mulLeft F (f x)))).2 fun _ ⟨w, a, b, c⟩ =>
      Submodule.subset_span ⟨x :: w, List.forall_mem_cons.2 ⟨hx, a⟩, Nat.succ_le_succ b, by rw [c]; simp⟩
  have o : ∀ m, 1 ∈ W m := fun m => Submodule.subset_span ⟨[], by simp, m.zero_le, rfl⟩
  have all : ∀ m, W (m + 1) ≤ W m → ∀ w : List ι, (∀ x ∈ w, x ∈ T) → (w.map f).prod ∈ W m := fun m s w => by
    induction w with
    | nil => exact fun _ => o m
    | cons x w ih => exact fun a => s (st m x (a x List.mem_cons_self) _ (ih fun y hy => a y (List.mem_cons_of_mem _ hy)))
  have P : ∀ m, W (m + 1) ≤ W m ∨ m < Module.finrank F (W (m + 1)) := fun m => by
    induction m with
    | zero => exact (em _).imp_right fun n => (Nat.zero_le _).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (hWLeSucc 0) n))
    | succ m ih =>
      rcases ih with s | s
      · exact .inl (Submodule.span_le.2 fun _ ⟨w, a, _, c⟩ => c ▸ hWLeSucc m (all m s w a))
      · exact (em _).imp_right fun n => (Nat.succ_le_of_lt s).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (hWLeSucc _) n))
  have s := (P _).resolve_right (Submodule.finrank_le _).not_gt
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h
  refine Submodule.span_le.2 (fun b hb => ?_) h
  induction hb using Submonoid.closure_induction_left with
  | one => exact o _
  | mul_left _ hx _ _ ih => obtain ⟨x, hx, rfl⟩ := hx; exact s (st _ x hx _ ih)

variable {D : Datum2} {R S : Type} [CommRing R] [CommRing S]
theorem ad_map_ringHom (f : R →+* S) (x : Vec2 D.n R) : f.mapMatrix (ad D.L R x) = ad D.L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem mapMatrix_mulVec_comp {n : ℕ} (f : R →+* S) (A : SquareMatrix n R) (x : Vec2 n R) : f.mapMatrix A *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) :=
  funext fun i => (f.map_mulVec A x i).symm
theorem comp_single_one2 {n : ℕ} (f : R →+* S) (i : Fin n) : f ∘ (Pi.single i 1 : Vec2 n R) = Pi.single i 1 :=
  funext fun k => by by_cases e : k = i <;> simp [e]
theorem top {n : ℕ} (W : Submodule S (Vec2 n S)) (f : R →+* S) (h : ∀ x, f ∘ x ∈ W) (x : Vec2 n S) : x ∈ W := by
  rw [pi_eq_sum_univ' x]
  exact sum_mem fun i _ => W.smul_mem _ (comp_single_one2 f i ▸ h _)
theorem ad_injective2 [Algebra ℚ R] : Function.Injective (ad D.L R) := (injective_iff_map_eq_zero (adLinear D.L R)).2 fun x e => by
  have u : IsUnit (killingMatrix2 D.L R) := by
    rw [show killingMatrix2 D.L R = (algebraMap ℚ R).mapMatrix (killingMatrix2 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm]
    exact ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).map _
  obtain ⟨v, hWitness⟩ := u.exists_left_inv
  rw [← one_mulVec x, ← hWitness, ← mulVec_mulVec, show killingMatrix2 D.L R *ᵥ x = 0 from funext fun i => by
    rw [← single_one_dotProduct i (_ *ᵥ x), killing_eq_trace_ad_mul, show ad D.L R x = 0 from e, mul_zero, trace_zero]; rfl, mulVec_zero]
variable (D R) in
abbrev FinalAssembly : Subalgebra R (SquareMatrix D.n R) := Algebra.adjoin R (Set.range (ad D.L R))
theorem ad_mem_adjoin (x : Vec2 D.n R) : ad D.L R x ∈ FinalAssembly D R := Algebra.subset_adjoin ⟨x, rfl⟩
abbrev ratMatrixMap (R : Type) [CommRing R] [Algebra ℚ R] {n : ℕ} : SquareMatrix n ℚ →ₐ[ℚ] SquareMatrix n R := (Algebra.ofId ℚ R).mapMatrix
theorem ratMap_ad_eq_ad_map [Algebra ℚ R] (x : Vec2 D.n ℚ) : ratMatrixMap R (ad D.L ℚ x) = ad D.L R (algebraMap ℚ R ∘ x) := ad_map_ringHom (algebraMap ℚ R) x
theorem ratMap_mem_of_mem_adjoin [Algebra ℚ R] {T : Set (SquareMatrix D.n ℚ)} (B : Subalgebra R (SquareMatrix D.n R)) (h : ∀ a ∈ T, ratMatrixMap R a ∈ B) {a}
    (ha : a ∈ Algebra.adjoin ℚ T) : ratMatrixMap R a ∈ B := Algebra.adjoin_le (S := (B.restrictScalars ℚ).comap (ratMatrixMap R)) h ha
structure IsAdCompatible (p : SquareMatrix D.n R) : Prop where
  id : p * p = p
  l : ∀ x, p * ad D.L R x = ad D.L R (p *ᵥ x)
  r : ∀ x, ad D.L R x * p = ad D.L R (p *ᵥ x)
variable {p : SquareMatrix D.n R}
theorem IsAdCompatible.map (h : IsAdCompatible p) (f : R →+* S) : IsAdCompatible (f.mapMatrix p) := ⟨by rw [← map_mul, h.id],
  top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ adLinear D.L S) (adLinear D.L S ∘ₗ mulVecLin _)) f fun x => by
    show f.mapMatrix p * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [mapMatrix_mulVec_comp, ← ad_map_ringHom, ← ad_map_ringHom, ← map_mul, h.l],
  top (LinearMap.eqLocus (LinearMap.mulRight S _ ∘ₗ adLinear D.L S) (adLinear D.L S ∘ₗ mulVecLin _)) f fun x => by
    show ad D.L S (f ∘ x) * f.mapMatrix p = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [mapMatrix_mulVec_comp, ← ad_map_ringHom, ← ad_map_ringHom, ← map_mul, h.r]⟩
theorem IsAdCompatible.stabilizer_proj_eq_of_cond_indep (h : IsAdCompatible p) {c} (hc : c ∈ FinalAssembly D R) : p * c = c * p :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute hc (by rintro _ ⟨x, rfl⟩; exact (h.l x).trans (h.r x).symm)
theorem IsAdCompatible.mul (h : IsAdCompatible p) {c} (hc : c ∈ FinalAssembly D R) (d) : p * (c * d) = p * c * (p * d) := by
  rw [← mul_assoc (p * c), mul_assoc p c p, ← h.stabilizer_proj_eq_of_cond_indep hc, ← mul_assoc p p, h.id, mul_assoc]
theorem IsAdCompatible.monoElt (h : IsAdCompatible p) (x y) : p *ᵥ ad D.L R x *ᵥ y = ad D.L R (p *ᵥ x) *ᵥ p *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, h.r, mulVec_mulVec, h.id, h.l]
theorem IsAdCompatible.indicator2 (h : IsAdCompatible p) (W : Submodule R (SquareMatrix D.n R)) (h1 : p ∈ W) (h2 : ∀ x, p * ad D.L R x ∈ W)
    (h3 : ∀ c ∈ FinalAssembly D R, ∀ d ∈ FinalAssembly D R, p * c ∈ W → p * d ∈ W → p * c * (p * d) ∈ W) {c} (hc : c ∈ FinalAssembly D R) : p * c ∈ W := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact h2 x
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact W.smul_mem _ h1
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | mul x y a b hx hy => rw [h.mul a]; exact h3 x a y b hx hy

theorem isAut_unipotent_real [Algebra ℚ R] (h : IsAdCompatible p) (ψ : SquareMatrix D.n R ≃ₗ[R] SquareMatrix D.n R) (h1 : ψ p = p)
    (h2 : ∀ c ∈ FinalAssembly D R, ∀ d ∈ FinalAssembly D R, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d))
    (h3 : ∀ x, ∃ x', ψ (ad D.L R (p *ᵥ x)) = ad D.L R (p *ᵥ x')) :
    ∃ u, N.isAutomorphismMatrix D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ c ∈ FinalAssembly D R, ψ (p * c) * u = u * (p * c) := by
  choose v hWitness using h3
  obtain ⟨m, hm⟩ : ∃ m : SquareMatrix D.n R, ∀ i, m *ᵥ Pi.single i 1 = v (Pi.single i 1) :=
    ⟨(of fun i => v (Pi.single i 1))ᵀ, fun i => mulVec_single_one _ i⟩
  obtain ⟨w, hPMulWEq, hPsiAdEq⟩ : ∃ w : SquareMatrix D.n R, p * w = w ∧ ∀ x, ψ (ad D.L R (p *ᵥ x)) = ad D.L R (w *ᵥ x) :=
    ⟨p * m, by rw [← mul_assoc, h.id], fun x => by
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, ad_sum, ad_smul, map_sum, map_smul, hWitness, ← mulVec_mulVec, hm]⟩
  have hWMulPEq : w * p = w := mulVec_injective (funext fun x => ad_injective2 (by
    rw [← mulVec_mulVec, ← hPsiAdEq, ← hPsiAdEq, mulVec_mulVec, h.id]))
  have hWAdIntertwine : ∀ x, w * ad D.L R x = ad D.L R (w *ᵥ x) * w := fun x => mulVec_injective (funext fun y => ad_injective2 (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_bracket_eq_commutator, ← hPsiAdEq, ← hPsiAdEq, ← hPsiAdEq, h.monoElt, ad_bracket_eq_commutator, map_sub, ← h.l, ← h.l,
      h2 _ (ad_mem_adjoin x) _ (ad_mem_adjoin y), h2 _ (ad_mem_adjoin y) _ (ad_mem_adjoin x)]))
  have u1 : (w + (1 - p)) * p = w := by rw [add_mul, sub_mul, hWMulPEq, one_mul, h.id, sub_self, add_zero]
  have hPMulExtension : p * (w + (1 - p)) = w := by rw [mul_add, mul_sub, hPMulWEq, mul_one, h.id, sub_self, add_zero]
  have hExtensionFixesComplement : (w + (1 - p)) * (1 - p) = 1 - p := by rw [mul_sub, u1, mul_one, add_sub_cancel_left]
  have hAdMulExtension : ∀ x, ad D.L R (w *ᵥ x) * (w + (1 - p)) = w * ad D.L R x := fun x => by
    rw [hWAdIntertwine, ← hPMulWEq, ← mulVec_mulVec, ← h.r, hPMulWEq, mul_assoc, hPMulExtension, mul_assoc, hPMulWEq]
  refine ⟨w + (1 - p), ⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun x => ?_), fun x => ?_⟩,
    u1.trans hPMulExtension.symm, hExtensionFixesComplement, fun c hc => ?_⟩
  · let W := LinearMap.range (adLinear D.L R ∘ₗ mulVecLin p)
    have a : W ≤ W.comap ψ.toLinearMap := by rintro _ ⟨x, rfl⟩; exact ⟨_, (hWitness x).symm⟩
    have b := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W _ a) fun z => by
      obtain ⟨z, rfl⟩ := W.mkQ_surjective z
      exact ⟨W.mkQ (ψ.symm z), congrArg W.mkQ (ψ.apply_symm_apply z)⟩
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero W).1 ((injective_iff_map_eq_zero _).1 b
      (W.mkQ (ψ.symm (ad D.L R (p *ᵥ x)))) ((Submodule.Quotient.mk_eq_zero W).2 ⟨x, (ψ.apply_symm_apply _).symm⟩))
    have c := ad_injective2 ((hPsiAdEq z).symm.trans (ψ.eq_symm_apply.1 hz))
    exact ⟨p *ᵥ z + (1 - p) *ᵥ x, by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, u1, hExtensionFixesComplement, c, sub_mulVec, one_mulVec, add_sub_cancel]⟩
  · rw [add_mulVec, ad_add, add_mul (ad _ _ _), hAdMulExtension, add_mul, sub_mulVec, one_mulVec, ad_sub, ← h.r, ← mul_one_sub, mul_assoc,
      one_sub_mul p (w + _), hPMulExtension, add_sub_cancel_left, mul_one_sub, one_sub_mul, h.l, h.r]
  · refine h.indicator2 (LinearMap.eqLocus (LinearMap.mulRight R _ ∘ₗ ψ.toLinearMap) (LinearMap.mulLeft R _)) ?_ (fun x => ?_)
      (fun c a d b e f => ?_) hc
    · show ψ p * _ = _ * p
      rw [h1, u1, hPMulExtension]
    · show ψ _ * _ = _ * (p * _)
      rw [← mul_assoc, u1, h.l, hPsiAdEq, hAdMulExtension]
    · have e : ψ _ * _ = _ * _ := e
      have f : ψ _ * _ = _ * _ := f
      show ψ _ * _ = _ * _
      rw [h2 c a d b, mul_assoc, f, ← mul_assoc, e, mul_assoc]

theorem gen (el : SpecialPointStructure2) [Algebra ℚ R] {U c S O} (t : D.IsMinimalLie U D.y₀) (s : D.subspaceSlice U D.y₀ = D.X) (hc : c ∈ D.X) (hS : S ∈ 𝓝[D.X] c)
    (hO : O ∈ 𝓝 (1 : SquareMatrix D.n ℝ)) (W : Submodule R (Vec2 D.n R)) (b : ∀ x ∈ W, ∀ y ∈ W, ad D.L R x *ᵥ y ∈ W)
    (h : ∀ α, ∀ y ∈ S, ∀ x, SubmoduleReindexing D α y x → realMatrix α ∈ O → algebraMap ℚ R ∘ x ∈ W) : ∀ x ∈ U, algebraMap ℚ R ∘ x ∈ W :=
  ((el D).2.2.2.2 U t s c hc).2 S hS ((W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ R).compLeft _))
    (fun x hx y hy => by
      have := b _ hx _ hy
      rwa [show ((Algebra.linearMap ℚ R).compLeft _) x = algebraMap ℚ R ∘ x from rfl, ← ad_map_ringHom,
        show ((Algebra.linearMap ℚ R).compLeft _) y = algebraMap ℚ R ∘ y from rfl, mapMatrix_mulVec_comp] at this)
    fun y hy cm x hx => (((el D).1 y cm).2.1 x hx O hO).elim fun α a => h α y hy x a.1 a.2

end PureShimura2.scaleFactor5.ProjectionAlgebra
