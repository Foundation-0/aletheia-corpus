/- Reading edition
Constructs integral Lie lattices from bases of bracket-closed finitely generated
submodules and descends a full frame through an equivariant projection to an integral
model with the same weights.
-/

import P.PureShimura.E.EquivariantProjectionLatticeLift

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
variable {n m r : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : Vec2 m ℝ}
theorem exists_full_frame_of_generation {e f : Fin r → Vec2 n ℂ} {c : Fin r → ℂ} (t : IsSplitGadget L E A e f c) (cm : IsSpecialPoint E) (isActiveSlot : eligible A ∧ 0 < r) (F : GaloisCompatibility L E e f) {J : Vec2 n ℝ} {μ : IsIntegralAutomorph → Fin r → ℤ}
    (h : ∀ σ i, B L (permutationTags J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ generatedLieSubmodule L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : RationalSlTwoFrame L J E A ⊤, P.IsGaloisCompatible2 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have hMemTop : ∀ x, x ∈ degreeBlock (⊤ : RationalSubspace n) := fun x => mem_rationalSpan_iff_forall_functional.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, isActiveSlot, fun i => ⟨t.e0 i, fun k => ⟨t.hMemSmul i k, t.hMem54 i k⟩, t.isFormula_set_eq i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.hEq6 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => hMemTop _, fun _ _ => hMemTop _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => galoisMap_mem_of_generators w.1 (fun i => ⟨w.2 σ i, by
      rw [t.IsBoundedIntegral]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W hWidthBound hDistLe σ i j => (F σ).elim
    (fun p => standard_le hWidthBound hDistLe (bracket_mem_generated (t.galoisMap_mem_generated cm p (e_mem_generated i)) (e_mem_generated j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : Place2 E σ (.refl ℂ)
  · rcases Place2.eq_zero_of_zsmul_eq_zero cm p.symm with k | k
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).congr k]; exact t.logHeight2 i j
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).conj k, show S powAct (S (.refl ℂ) (B L (e i) (f i))) = _ from t.shift2 i, map_neg, LinearMap.neg_apply, t.logHeight2, neg_zero]
  · exact t.stabilizer_proj_eq_of_cond_indep F p (bracket_mem_generated (e_mem_generated i) (f_mem_generated i)) (bracket_mem_generated (e_mem_generated j) (f_mem_generated j))
theorem lie_lattice_of_basis {Λ : Submodule ℤ (Vec2 m ℂ)} (b : Module.Basis (Fin n) ℤ Λ) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (L : LieLattice2 n) (Θ : Matrix (Fin m) (Fin n) ℂ), (∀ i j, Θ i j = (b j).1 i) ∧ (Function.Injective fun x => Θ *ᵥ domainActionMatrix x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ domainActionMatrix x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ domainActionMatrix x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, domainActionMatrix, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ domainActionMatrix x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ domainActionMatrix x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → SquareMatrix n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * intToComplex (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have hAdjointEq : ∀ x : Vec2 n ℂ, Θ * ∑ i, x i • intToComplex (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [ad_sum, ad_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : SquareMatrix n ℤ, Θ * intToComplex M = Θ * intToComplex N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, fun _ _ => rfl, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ domainActionMatrix (w i j) = Θ *ᵥ domainActionMatrix (-w j i) by
      rw [show domainActionMatrix (-w j i) = -domainActionMatrix (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, bracket_antisymm])) k
  · rw [show intToComplex (∑ k, c i k j • c k) = ∑ k, domainActionMatrix (w i j) k • intToComplex (c k) from Matrix.ext fun p q => by
      simp only [intToComplex, domainActionMatrix, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show intToComplex (c i * c j - c j * c i) = intToComplex (c i) * intToComplex (c j) - intToComplex (c j) * intToComplex (c i) from
      Matrix.ext fun p q => by simp [intToComplex, mul_apply], hAdjointEq, hw, bracket_apply, ad_bracket_eq_commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [bracket_apply, bracket_apply, mulVec_mulVec y, mulVec_mulVec y, ← hAdjointEq]; rfl
def BoundedRepresentation (π : Vec2 m ℂ →ₗ[ℂ] Vec2 m ℂ) (θ : ℂ) (N : ℕ) : Set (Vec2 m ℂ) := {v | ∃ k ≤ N, ∃ j, v = θ ^ k • π (Pi.single j 1)}
theorem lattice_of_power_span_basis {π : Vec2 m ℂ →ₗ[ℂ] Vec2 m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) {N : ℕ}
    (l : (minpoly ℤ θ).natDegree ≤ N) (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (BoundedRepresentation π θ N))) :
    ∃ (L : LieLattice2 n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : SquareMatrix n ℤ), (∀ i j, Θ i j = (β j).1 i) ∧
      (Function.Injective fun x => Θ *ᵥ domainActionMatrix x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ intToComplex φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ intToComplex Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (Vec2 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (domainActionMatrix x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  have le : ∀ M : AddSubgroup (Vec2 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (domainActionMatrix x) ∈ M) → ∀ v ∈ Submodule.span ℤ (BoundedRepresentation π θ N), v ∈ M := fun M a v u => by
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨k, -, j, rfl⟩ := b; exact domainActionMatrix_single j ▸ a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have g : ∀ (k : ℕ) x, θ ^ k • π (domainActionMatrix x) ∈ Submodule.span ℤ (BoundedRepresentation π θ N) := fun k x => by
    rw [pi_eq_sum_univ' (domainActionMatrix x), map_sum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, smul_comm, domainActionMatrix, Int.cast_smul_eq_zsmul, ← Polynomial.aeval_X_pow (R := ℤ), ← minpoly.aeval_modByMonic_minpoly,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le _ (minpoly.monic i)).trans l)), Finset.sum_smul]
    refine zsmul_mem (sum_mem fun t u => ?_) _
    rw [smul_assoc]
    exact zsmul_mem (Submodule.subset_span (s := BoundedRepresentation π θ N) ⟨t, Finset.mem_range_succ_iff.1 u, j, rfl⟩) _
  generalize Submodule.span ℤ (BoundedRepresentation π θ N) = Λ at β le g
  have cl : ∀ ψ : Vec2 m ℂ →ₗ[ℂ] Vec2 m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (domainActionMatrix x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (domainActionMatrix x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← int_cast_ad_mulVec]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨L, Θ, z, a, b, c⟩ := lie_lattice_of_basis (L' := L') β fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (domainActionMatrix_single j)⟩
  obtain ⟨φ, hφ⟩ := ofEntries π fun j => (b _).1 (by simpa only [pow_zero, one_smul, domainActionMatrix_single] using g 0 (Pi.single j 1))
  obtain ⟨Ω, hEigen17⟩ := ofEntries (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨L, Θ, φ, Ω, z, a, c, hφ, hEigen17, fun N e j => le N e _ (d j)⟩
open scoped Classical in
theorem descend_frame_to_integral_lattice (a2 : Siegel2.F.GaloisTransitivity) (h : J ∈ periodPoints2 L') (P : RationalSlTwoFrame L' J E' A ⊤) (cm : IsSpecialPoint E) (t : IsSplitGadget L' E A P.e P.f P.c) {π : Vec2 m ℂ →ₗ[ℂ] Vec2 m ℂ}
    (p1 : ∀ x, π x ∈ generatedLieSubmodule L' P.e P.f) (p2 : ∀ w ∈ generatedLieSubmodule L' P.e P.f, π w = w) (hStep16 : ∀ x y, B L' (π x) (π y) = B L' x (π y))
    (hPiBilinear : ∀ x y, π (B L' x y) = B L' (π x) (π y)) (hPiCommutes : ∀ σ, Place2 E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x)) {θ : ℂ} (hThetaMem20 : θ ∈ E)
    (hIntegral65 : IsIntegral ℤ θ) (hStarFixed2 : star θ = θ) (hRankDist : ∀ σ ρ : IsIntegralAutomorph, σ θ = ρ θ → Place2 E σ ρ) {T : Finset IsIntegralAutomorph} (T1 : ∀ ρ : IsIntegralAutomorph, ∃ σ ∈ T, σ θ = ρ θ)
    (hMulLe17 : ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ) {N : ℕ} (l : (minpoly ℤ θ).natDegree ≤ N)
    (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (BoundedRepresentation π θ N))) :
    ∃ (L : LieLattice2 n) (φ : Matrix (Fin n) (Fin m) ℤ) (Θ : Matrix (Fin m) (Fin n) ℂ) (ι : Vec2 m ℂ → Vec2 n ℂ), ((∀ i j, Θ i j = (β j).1 i) ∧
      (∀ v, (∀ σ, Θ *ᵥ S σ v = 0) → v = 0) ∧ (∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y)) ∧
      (∀ σ x, Θ *ᵥ S σ (intToComplex φ *ᵥ x) = π (S σ x)) ∧ ∀ (σ : IsIntegralAutomorph) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0) ∧
    CoordinateRankEmbedding L L' φ ∧ graphPoint φ *ᵥ J ∈ periodPoints2 L ∧ (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : SquareMatrix n ℚ) (x : Vec2 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P' : RationalSlTwoFrame L (graphPoint φ *ᵥ J) E A ⊤, P'.IsGaloisCompatible2 ∧ P'.μ = P.μ ∧ P'.e = ι ∘ P.e ∧ P'.f = ι ∘ P.f := by
  obtain ⟨L, Θ, φ, Ω, hβ, inj, hm, hφ, hEigen17, ind⟩ := lattice_of_power_span_basis hPiBilinear hIntegral65 l β
  have ex : ∀ u v, (∀ σ, Θ *ᵥ S σ u = Θ *ᵥ S σ v) → u = v := fun u v a =>
    sub_eq_zero.1 (dual_apply_sum_mul_eval a2 inj _ fun σ => by rw [map_sub, mulVec_sub, a, sub_self])
  have hInj := dual_apply_sum_mul_eval a2 inj
  have hProjFix : ∀ v, π (Θ *ᵥ v) = Θ *ᵥ v := fun v => p2 _
    (col_mem (ind (generatedLieSubmodule L' P.e P.f).toAddSubgroup fun k x => Submodule.smul_mem _ _ (p1 _)) v)
  have fx : ∀ σ : IsIntegralAutomorph, σ θ = θ → ∀ i j, σ (Θ i j) = Θ i j := fun σ a i j => by
    have := ind ((S σ).toAddMonoidHom.eqLocus (.id _)) (fun k x => show S σ _ = θ ^ k • π (domainActionMatrix x) by
      rw [galoisMap_smul, map_pow, a, ← hPiCommutes σ (hRankDist _ _ a), galois_fixes_int_cast]) j
    rw [mulVec_single_one] at this
    exact congrFun this i
  have fx' : ∀ σ : IsIntegralAutomorph, σ θ = θ → ∀ v, S σ (Θ *ᵥ v) = Θ *ᵥ S σ v := fun σ a v =>
    (galoisMap_mulVec σ v Θ).trans (congrArg (· *ᵥ _) (Matrix.ext (fx σ a)))
  have pl : ∀ σ ρ : IsIntegralAutomorph, σ θ = ρ θ → ∀ i j, σ (Θ i j) = ρ (Θ i j) := fun σ ρ a i j =>
    ρ.symm_apply_eq.1 (fx (σ.trans ρ.symm) (ρ.symm_apply_eq.2 a) i j)
  have hSIntertwine : ∀ σ x, Θ *ᵥ S σ (intToComplex φ *ᵥ x) = π (S σ x) := fun σ x => by rw [galois_comm_int_matrix_mulVec, hφ]
  have hBracketMap : ∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y) := fun σ x y => by rw [galoisMap_bracket, hm]
  have hBracketPhi : ∀ σ x y, Θ *ᵥ S σ (B L (intToComplex φ *ᵥ x) y) = B L' (S σ x) (Θ *ᵥ S σ y) := fun σ x y => by
    rw [hBracketMap, hSIntertwine, ← hProjFix, hStep16]
  obtain ⟨ι, hIotaPres, ι2⟩ : ∃ ι : Vec2 m ℂ →ₗ[ℂ] Vec2 n ℂ, (∀ x, Support2 E x → Support2 E (ι x)) ∧
      ∀ (σ : IsIntegralAutomorph) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0 := by
    obtain ⟨Q, hQPrime, hQSpec⟩ := exists_lagrange_projector hEigen17 hThetaMem20 ((T.image fun τ => τ θ).erase θ) fun z a => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase a)
      exact (cm.2.2 τ θ hThetaMem20).1
    refine ⟨Q ∘ₗ (intToComplex φ).mulVecLin, fun x a => hQPrime _ (a.intToComplex φ), fun σ x => (hQSpec σ (intToComplex φ *ᵥ x)).trans ?_⟩
    rw [hSIntertwine]
    split_ifs with a
    · rw [Finset.prod_eq_one fun z b => by
        rw [a]; exact div_self (sub_ne_zero.2 (a.symm.trans_ne (σ.injective.ne (Finset.ne_of_mem_erase b).symm))), one_smul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun b => a (σ.symm_apply_eq.1 b).symm, Finset.mem_image.2 (T1 σ.symm)⟩)
        (by simp), zero_smul]
  have ιB : ∀ x y, ι (B L' x y) = B L (ι x) (ι y) := fun x y => ex _ _ fun σ => by
    rw [hBracketMap, ι2, ι2, ι2]
    split_ifs
    exacts [by rw [galoisMap_bracket, hPiBilinear], by simp]
  have t' : IsSplitGadget L E A (ι ∘ P.e) (ι ∘ P.f) P.c := ⟨t.two, fun i z => t.e0 i (by
      have := ι2 (.refl ℂ) (P.e i)
      rw [show ι _ = 0 from z, map_zero, mulVec_zero, if_pos (RingEquiv.refl_apply _ θ)] at this
      exact (this.trans (p2 _ (e_mem_generated i))).symm), fun i => hIotaPres _ (t.hMemSmul i), fun i => hIotaPres _ (t.hMem54 i), fun i => ex _ _ fun σ => by
      simp only [Function.comp, ← map_smul, ← t.isFormula_set_eq, galoisMap_galoisMap, ι2, RingEquiv.trans_apply, sq_sub_mem_ideal, hStarFixed2],
    fun i j => by simp only [Function.comp, ← ιB, t.he, map_smul], fun i j d => by simp only [Function.comp, ← ιB, t.hEq6 i j d, map_zero]⟩
  have F : ∀ σ, ¬ Place2 E σ (.refl ℂ) → ∀ x y, B L (S σ (ι x)) (ι y) = 0 := fun σ p x y => hInj _ fun ρ => by
    rw [hBracketMap, galoisMap_galoisMap, ι2, ι2]
    split_ifs with a b
    exacts [(p (hRankDist _ _ (ρ.injective (a.trans b.symm)))).elim, map_zero _, by simp, by simp]
  have hMapConj : ∀ (σ : IsIntegralAutomorph) v, Θ.map σ *ᵥ v = S σ (Θ *ᵥ S σ.symm v) := fun σ v => by rw [galoisMap_mulVec, galoisMap_galoisMap_symm]
  refine ⟨L, φ, Θ, ι, ⟨hβ, hInj, hBracketMap, hSIntertwine, ι2⟩, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, mem_periods_of_map T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans powAct) σ ((cm.2.2 σ θ hThetaMem20).2.symm.trans (congrArg σ hStarFixed2))) (fun σ x y => by rw [hMapConj, hMapConj, hMapConj, hBracketMap, galoisMap_bracket])
    (fun σ y => by rw [hMapConj, hMapConj, real_cast_int_matrix_mulVec, hBracketPhi, galoisMap_bracket, galoisMap_galoisMap_symm σ (permutationTags J)]) (fun x a => hInj x fun ρ => ?_) fun x a => hInj x fun σ => eq_zero_of_bracket_left_zero h fun y => ?_,
    ?_, exists_full_frame_of_generation t' cm P.isActiveSlot (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
      fun W s a v _ => ?_⟩
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ.mulVecLin).2 fun x (z : φ *ᵥ x = 0) => ?_)).trans
      (Module.finrank_fin_fun ℤ)
    have a : π (domainActionMatrix x) = 0 := by
      rw [← hφ, ← action_mul6, z, show domainActionMatrix 0 = (0 : Vec2 n ℂ) from funext fun _ => Int.cast_zero, mulVec_zero]
    have b := eq_zero_of_bracket_left_zero h fun y => (gen P (shiftDerivation (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) bracket_mem_bot
      (domainActionMatrix x)) (fun σ i => ⟨trivial, show B L' (domainActionMatrix x) (S σ (P.e i)) = 0 by
        rw [← galois_fixes_int_cast σ x, ← galoisMap_bracket, ← p2 _ (e_mem_generated i), ← hStep16, a, map_zero, LinearMap.zero_apply, map_zero]⟩) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial : y ∈ degreeBlock ⊤)).2
    exact funext fun i => Int.cast_eq_zero.1 (congrFun b i)
  · simp only [← mulVec_mulVec, int_cast_ad_mulVec, action_mul6 φ, hm, hφ, hPiBilinear]
  · obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have := a σ b
    rw [show Θ.map σ = Θ.map ρ.symm from Matrix.ext (pl _ _ c), hMapConj] at this
    exact by_contra fun d => galoisMap_ne_zero d this
  · rw [bracket_antisymm, ← galoisMap_galoisMap_symm σ y, ← hBracketPhi, bracket_antisymm, a, neg_zero, map_zero, mulVec_zero, neg_zero]
  · have c : ∀ z, Commute (Ω.map (Int.cast : ℤ → ℚ)) (ad L ℚ z) := fun z => ext_iff_mulVec.2 fun y => ratCast_matrix_injective (ex _ _ fun σ => by
      simp only [← mulVec_mulVec, rat_cast_ad_mulVec, rat_cast_int_matrix_mulVec, galois_comm_int_matrix_mulVec, hEigen17, hBracketMap, map_smul])
    rw [← (Pi.basisFun ℚ _).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, hyMem, y2⟩ := ind (AddSubgroup.map (AddMonoidHom.mk' (fun y => Θ *ᵥ ratVecToComplex y) fun x y =>
      (congrArg _ (funext fun _ => Rat.cast_add _ _)).trans (mulVec_add _ _ _)) (Submodule.span ℚ _).toAddSubgroup) (fun k x =>
      ⟨_, Submodule.subset_span (s := {v | ∃ (ω : SquareMatrix n ℚ) (x : Vec2 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
        v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ⟨_, matrixCentralizer x, fun z => (c z).pow_left k, rfl⟩, show Θ *ᵥ ratVecToComplex _ = _ by
        induction k with
        | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul, rat_cast_int_matrix_mulVec, hφ]; exact congrArg π (funext fun _ => Rat.cast_intCast _)
        | succ k ih => rw [pow_succ', ← mulVec_mulVec, rat_cast_int_matrix_mulVec, hEigen17, ih, pow_succ', mul_smul]⟩) j
    rwa [Pi.basisFun_apply, ← ratCast_matrix_injective (ex _ _ fun σ => by rw [galois_fixes_rat_cast, galois_fixes_rat_cast, rat_cast_single_one]; exact y2 : ratVecToComplex y = ratVecToComplex (Pi.single j 1))]
  · rw [real_cast_int_matrix_mulVec, hBracketPhi, galoisMap_smul, mulVec_smul, galoisMap_galoisMap, Function.comp, ι2]
    split_ifs
    exacts [by rw [← hStep16, ← hPiBilinear, ← galoisMap_galoisMap, ← galoisMap_bracket, third_joint_of_generation_and_bounds, galoisMap_smul, map_smul], by simp]
  · rw [ex v (∑ τ ∈ T, S τ (ι (Θ *ᵥ S τ.symm v))) fun ρ => ?_]
    · exact sum_mem fun τ _ => a τ _ (standard_le (comap_hom_subalgebra ιB generated_isSubalgebra) (fun i => ⟨e_mem_generated i, f_mem_generated i⟩) (Set.mem_of_eq_of_mem (hProjFix _).symm (p1 _)))
    obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have d : (σ.trans ρ) θ = θ := ρ.eq_symm_apply.1 c
    rw [map_sum, mulVec_sum, Finset.sum_eq_single_of_mem σ b fun τ u w => by
      rw [galoisMap_galoisMap, ι2, if_neg fun e => w (hMulLe17 τ u σ b (ρ.injective (e.trans d.symm)))], galoisMap_galoisMap, ι2, if_pos d, fx' _ d, hProjFix, ← galoisMap_galoisMap, galoisMap_galoisMap_symm]
theorem exists_projection3 (h : J ∈ periodPoints2 L') {e f : Fin r → Vec2 m ℂ} {π : Vec2 m ℂ →ₗ[ℂ] Vec2 m ℂ} (p1 : ∀ x, π x ∈ generatedLieSubmodule L' e f) (p2 : ∀ w ∈ generatedLieSubmodule L' e f, π w = w)
    (hStep16 : ∀ x y, B L' (π x) (π y) = B L' x (π y)) : (∀ x y, B L' x (π y) = B L' (π x) y) ∧
      ∀ y, (∀ i, B L' (Sum.elim e f i) y = 0) ↔ π y = 0 := by
  have a : ∀ x y, B L' x (π y) = B L' (π x) y := fun x y => by rw [← hStep16, bracket_antisymm, hStep16, ← bracket_antisymm]
  refine ⟨a, fun y => ⟨fun k => eq_zero_of_bracket_left_zero h fun z => (a y z).symm.trans (standard_le (shiftDerivation (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) bracket_mem_bot y) (fun i =>
    ⟨⟨trivial, (bracket_antisymm _ _).trans (neg_eq_zero.2 (k (.inl i)))⟩, trivial, (bracket_antisymm _ _).trans (neg_eq_zero.2 (k (.inr i)))⟩) (p1 z)).2, fun k i => ?_⟩⟩
  rw [← p2 (Sum.elim e f i) (by cases i; exacts [e_mem_generated _, f_mem_generated _]), ← a, k, map_zero]
end PureShimura2.LT.A
