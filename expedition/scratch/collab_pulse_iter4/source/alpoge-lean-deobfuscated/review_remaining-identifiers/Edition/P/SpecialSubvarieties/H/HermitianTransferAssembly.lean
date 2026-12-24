/- Reading edition
Assembles reductions, period-point lifts, Lie slices and related inputs into the main
hermitian transfer finiteness statement for representations admitting a rational period
datum.
-/

import P.SpecialSubvarieties.F.FrameTransportUnderAutomorphisms
import P.SpecialSubvarieties.Z.ZilberPinkTransferProof

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.FrameTransport
open Matrix Complex Siegel4 Siegel4.Uniformity2 HermitianTransfer.B
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod project2 anticommutingSubmodule IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization extendModuli TorsionMatrixCompatibility lieLocus)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

theorem hermitian_zilber_pink_reduction (l1 : coefficientNorm2) : HermitianZilberPinkReduction := by
  intro hInitialInput main bas pt hExistsPhi hFrameData nu transfer_statement_of_inputs lower_comparison_of_hypotheses lie_slices_of_reduction_inputs n L J₀ Γ h ⟨g, m, ⟨c⟩⟩ ar
  obtain ⟨basisData, baseData, hd, -⟩ := bas g n m L J₀ c h
  replace pt := pt g n m L J₀ c h
  obtain ⟨B, T, d, hBSpec, t1, d1, hFrameSpec⟩ := hFrameData g n m L J₀ c h
  replace hFrameSpec : ∀ τ x, c.Corresponds τ x → IsAdaptedFrame2 L J₀ x (B τ) ∧
      (of (B c.τ₀))ᴴ * killingMatrix2 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * killingMatrix2 L ℂ * of (B c.τ₀) ∧ ∀ F, IsAdaptedFrame2 L J₀ x F → of (T F) = τ ∧
        ∃ u : Matrix (Fin (complexDimension2 L J₀)) (Fin (complexDimension2 L J₀)) ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det := hFrameSpec
  obtain ⟨s1, s2, hSliceSpec⟩ := lie_slices_of_reduction_inputs g n m L J₀ c h
  choose! φ hφ using hExistsPhi g n m L J₀ c h
  have hGammaProperty := fun γ : Γ => ar.1 γ.1 γ.2
  have hTauUnique : ∀ {τ τ' x}, c.Corresponds τ x → c.Corresponds τ' x → τ = τ' := fun a b => (l1 g).2.1 a.1.1 b.1.1 (a.2.trans b.2.symm)
  have hXUnique : ∀ {τ x x'}, c.Corresponds τ x → c.Corresponds τ x' → x = x' := fun a b => affine_representation_injective c (a.2.symm.trans b.2)
  have hFrameChange : ∀ {τ x} {u : Matrix (Fin (complexDimension2 L J₀)) (Fin (complexDimension2 L J₀)) ℂ}, c.Corresponds τ x → ∀ F : Frame2 L J₀, u.det ≠ 0 → of F = of (B τ) * u → of (T F) = τ ∧ d F = u.det :=
    fun {τ x u} o F hu e => by
      obtain ⟨a, v, -, v2, v3⟩ := (hFrameSpec τ x o).2.2 F ((show F = (of (B τ) * u :) from e) ▸ mul_right3 (hFrameSpec τ x o).1 hu)
      exact ⟨a, by rw [v3, cancel_left_of_full_rank (hFrameSpec τ x o).1.2.2 (v2.symm.trans e)]⟩
  obtain ⟨a, j, ha, hj, hActionFactorSpec⟩ : ∃ (a : Γ → CoordinateFamily g → CoordinateFamily g) (j : Γ → CoordinateFamily g → ℂ), c.GroupAction2 a ∧
      (∀ γ, ∀ τ ∈ domain2 c.logHeight2, ∃ u : Matrix (Fin (complexDimension2 L J₀)) (Fin (complexDimension2 L J₀)) ℂ, u.det ≠ 0 ∧
        hgZero2 ℂ γ.1 * of (B τ) = of (B (a γ τ)) * u ∧ j γ τ = u.det) ∧
      ∀ γ, IsHolomorphicAtIdentity (domain2 c.logHeight2) (j γ) ∧ ∀ p q, IsHolomorphicAtIdentity (domain2 c.logHeight2) fun τ => a γ τ p q := by
    have k : ∀ (γ : Γ) τ x, c.Corresponds τ x → _ := fun γ τ x o => (hFrameSpec _ _ (hφ _ (frame_of_aut (hGammaProperty γ) (hFrameSpec τ x o).1).1)).2.2 _
      (frame_of_aut (hGammaProperty γ) (hFrameSpec τ x o).1)
    refine ⟨fun γ τ => of (T (hgZero2 ℂ γ.1 * of (B τ) :)), fun γ τ => d (hgZero2 ℂ γ.1 * of (B τ) :), fun γ τ x o => ?_,
      fun γ τ hτ => ?_, fun γ => ?_⟩
    · beta_reduce
      rw [(k γ τ x o).1]
      exact hφ _ (frame_of_aut (hGammaProperty γ) (hFrameSpec τ x o).1).1
    · obtain ⟨x, -, o⟩ := pt τ hτ
      obtain ⟨e, u, u1, hMatEq3, hSecondProp2⟩ := k γ τ x o
      exact ⟨u, u1, hMatEq3.trans (congrArg (fun s => of (B s) * u) e.symm), hSecondProp2⟩
    have hTransformedFrameDiff : DifferentiableOn ℂ (fun (τ : Fin g → Fin g → ℂ) => ((hgZero2 ℂ γ.1 * of (B (of τ)) :) : Frame2 L J₀))
        {τ | of τ ∈ domain2 c.logHeight2} := differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q =>
      DifferentiableOn.fun_sum (u := Finset.univ) fun r _ => DifferentiableOn.const_mul (hBSpec r q) (hgZero2 ℂ γ.1 p r)
    have hTransformedFrameMapsTo : Set.MapsTo (fun (τ : Fin g → Fin g → ℂ) => ((hgZero2 ℂ γ.1 * of (B (of τ)) :) : Frame2 L J₀))
        {τ | of τ ∈ domain2 c.logHeight2} {F | ∃ x, IsAdaptedFrame2 L J₀ x F} := fun τ hτ =>
      (pt _ hτ).elim fun x o => ⟨_, frame_of_aut (hGammaProperty γ) (hFrameSpec _ x o.2).1⟩
    exact ⟨d1.differentiableOn.comp hTransformedFrameDiff hTransformedFrameMapsTo, fun p q =>
      differentiableOn_pi.1 (differentiableOn_pi.1 (t1.differentiableOn.comp hTransformedFrameDiff hTransformedFrameMapsTo) p) q⟩
  have hPhiEquivariant : ∀ (γ : Γ), ∀ x ∈ hermitianDomain2 L J₀, PureShimura2.act2 γ.1 x ∈ hermitianDomain2 L J₀ ∧ φ (PureShimura2.act2 γ.1 x) = a γ (φ x) := fun γ x hx =>
    ⟨(hGammaProperty γ).2.subset ⟨x, hx, rfl⟩, hTauUnique (hφ _ ((hGammaProperty γ).2.subset ⟨x, hx, rfl⟩)) (ha γ _ x (hφ x hx))⟩
  have D : GaussianFiltrationData c.logHeight2 a j fun τ => ‖((of (B τ))ᴴ * killingMatrix2 L ℂ * of (B τ)).det‖ := by
    refine ⟨basisData.2.1, ⟨_, baseData.1⟩, fun τ hτ => ?_, hActionFactorSpec, fun γ => ?_, fun γ τ hτ => ?_,
      nu g n m L J₀ c h B fun τ x o => ⟨(hFrameSpec τ x o).1, (hFrameSpec τ x o).2.1⟩, (transfer_statement_of_inputs g n m L J₀ c h Γ a ar.1 ha).2,
      (transfer_statement_of_inputs g n m L J₀ c h Γ a ar.1 ha).1⟩
    · obtain ⟨x, -, o⟩ := pt τ hτ
      refine ⟨hTauUnique (ha 1 τ x o) ((show PureShimura2.act2 1 x = x from (congrArg (· *ᵥ x) cast_integral_matrix_one).trans (one_mulVec x)).symm ▸ o),
        fun γ => ⟨(ha γ τ x o).1, fun δ => ?_⟩⟩
      have e : a (δ * γ) τ = a δ (a γ τ) := hTauUnique (ha _ τ x o) ((show PureShimura2.act2 (δ.1 * γ.1) x = PureShimura2.act2 δ.1 (PureShimura2.act2 γ.1 x) from
        (congrArg (· *ᵥ x) (cast_integral_matrix_mul δ.1 γ.1)).trans (mulVec_mulVec _ _ _).symm).symm ▸ ha δ _ _ (ha γ τ x o))
      obtain ⟨u, -, hMatEq3, hSecondProp2⟩ := hj γ τ hτ
      obtain ⟨v, -, v2, v3⟩ := hj δ _ (ha γ τ x o).1
      obtain ⟨w, -, hMulEq14, hNormLe26⟩ := hj (δ * γ) τ hτ
      rw [show hgZero2 ℂ (δ * γ).1 = _ from cast_integral_matrix_mul δ.1 γ.1, Matrix.mul_assoc, hMatEq3, ← Matrix.mul_assoc, v2, Matrix.mul_assoc,
        ← e] at hMulEq14
      exact ⟨e, by rw [hNormLe26, hSecondProp2, v3, ← cancel_left_of_full_rank (hFrameSpec _ _ (ha _ τ x o)).1.2.2 hMulEq14, det_mul]⟩
    · obtain ⟨f, ψ, u, v⟩ := hSliceSpec γ.1 (hGammaProperty γ)
      exact ⟨f, ψ, u, fun τ hτ => (pt τ hτ).elim fun x o => by rw [(ha γ τ x o.2).2, v, o.2.2]⟩
    · obtain ⟨u, -, hMatEq3, hSecondProp2⟩ := hj γ τ hτ
      rw [hSecondProp2, ← blockMinGram, ← hMatEq3, killing_form_invariant (hGammaProperty γ)]
  have hVanishIffAllFrames : ∀ {k f}, PureShimura2.IsForm2 L J₀ Γ k f → ∀ x ∈ hermitianDomain2 L J₀, f (B (φ x)) = 0 ↔ ∀ F, IsAdaptedFrame2 L J₀ x F → f F = 0 :=
    fun {k f} hf x hx => ⟨fun e F u => by
      obtain ⟨-, v, v1, v2, -⟩ := (hFrameSpec _ x (hφ x hx)).2.2 F u
      have := hf.wt x _ (hFrameSpec _ x (hφ x hx)).1 v v1
      rw [← v2, e] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero k v1), fun e => e _ (hFrameSpec _ x (hφ x hx)).1⟩
  let 𝓕 : Set ((Fin n → ℝ) → ℂ) := {f' | ∃ f k, PureShimura2.IsForm2 L J₀ Γ k f ∧ f' = fun x => f (B (φ x))}
  have ce : PureShimura2.Closed2 L J₀ Γ = Closed2 (hermitianDomain2 L J₀) 𝓕 := funext fun W => propext
    ⟨fun ⟨S, u, e⟩ => ⟨(fun f x => f (B (φ x))) '' S, fun _ ⟨f, v, w⟩ => (u f v).elim fun k y => ⟨f, k, y, w.symm⟩,
      e.trans (Set.ext fun x => and_congr_right fun hx => (forall₂_congr fun f v => (u f v).elim fun k y =>
        (hVanishIffAllFrames y x hx).symm).trans (Set.forall_mem_image (f := fun (f : Frame2 L J₀ → ℂ) x => f (B (φ x)))
          (p := fun f' => f' x = 0)).symm)⟩,
    fun ⟨S, u, e⟩ => ⟨{f | (∃ k, PureShimura2.IsForm2 L J₀ Γ k f) ∧ (fun x => f (B (φ x))) ∈ S}, fun _ v => v.1,
      e.trans (Set.ext fun x => and_congr_right fun hx => ⟨fun v f w => w.1.elim fun k y => (hVanishIffAllFrames y x hx).1 (v _ w.2),
        fun v f' w => by
          obtain ⟨f, k, y, rfl⟩ := u w
          exact (hVanishIffAllFrames y x hx).2 (v f ⟨⟨k, y⟩, w⟩)⟩)⟩⟩
  have sp : ∀ (𝔨 : Lie g) U, 𝔨 ≤ c.logHeight2 → (∀ τ x, c.Corresponds τ x → (τ ∈ domain2 𝔨 ↔ x ∈ PureShimura2.domain2 L J₀ U)) →
      ((domain2 𝔨).Nonempty ↔ (PureShimura2.domain2 L J₀ U).Nonempty) ∧ {x | ∃ γ ∈ Γ, ∃ y ∈ PureShimura2.domain2 L J₀ U, x = PureShimura2.act2 γ y} =
        hermitianDomain2 L J₀ ∩ φ ⁻¹' hom_isSaturated a ⊤ (domain2 𝔨) := fun 𝔨 U le e => by
    have up : ∀ τ ∈ domain2 𝔨, ∃ y ∈ PureShimura2.domain2 L J₀ U, c.Corresponds τ y := fun τ ⟨u, Y, v, w⟩ =>
      (pt τ ⟨u, Y, Submodule.span_mono (Set.image_mono le) v, w⟩).imp fun y o => ⟨(e τ y o.2).1 ⟨u, Y, v, w⟩, o.2⟩
    refine ⟨⟨fun ⟨τ, u⟩ => (up τ u).imp fun _ o => o.1, fun ⟨x, u⟩ => ⟨_, (e _ x (hφ x u.1)).2 u⟩⟩, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨γ, u, y, v, rfl⟩
      exact ⟨(hPhiEquivariant ⟨γ, u⟩ y v.1).1, ⟨γ, u⟩, trivial, _, (e _ y (hφ y v.1)).2 v, (hPhiEquivariant ⟨γ, u⟩ y v.1).2⟩
    · rintro ⟨hx, γ, -, τ, u, v⟩
      obtain ⟨y, hyMem13, y2⟩ := up τ u
      exact ⟨γ.1, γ.2, y, hyMem13, hXUnique (hφ x hx) (v.symm ▸ ha γ τ y y2)⟩
  have z := Siegel4.Determinant3.zilber_pink_transfer_holds _ _ (hermitianDomain2 L J₀) (domain2 c.logHeight2) φ 𝓕
    (boundedAutomorphicForms c.logHeight2 a j (fun τ => ‖((of (B τ))ᴴ * killingMatrix2 L ℂ * of (B τ)).det‖) ⊤) (PureShimura2.IsSpecialSet L J₀ Γ) (IsSpecialSet c.logHeight2 a ⊤)
    (fun p q => ∃ γ ∈ Γ, q = PureShimura2.act2 γ p) (fun p q => ∃ γ, q = a γ p) _
    (Set.Subset.antisymm (fun _ ⟨x, u, e⟩ => e ▸ (hφ x u).1) fun τ u => (pt τ u).imp fun x o => ⟨o.1, hTauUnique (hφ x o.1) o.2⟩)
    (by
      rintro _ ⟨f, k, hf, rfl⟩
      obtain ⟨C, hC⟩ := hf.bdd
      refine ⟨fun τ => f (B τ), ⟨k, hf.holo.differentiableOn.comp (differentiableOn_pi.2 fun p => differentiableOn_pi.2
        fun q => hBSpec p q) fun τ u => (pt _ u).imp fun x o => (hFrameSpec _ x o.2).1, fun γ _ τ u => ?_, C, fun τ u =>
          (pt τ u).elim fun x o => hC x _ (hFrameSpec τ x o.2).1⟩, fun _ _ => Iff.rfl⟩
      obtain ⟨x, -, o⟩ := pt τ u
      obtain ⟨v, v1, v2, v3⟩ := hj γ τ u
      have := hf.wt _ _ (hFrameSpec _ _ (ha γ τ x o)).1 v v1
      rw [← v2, hf.inv γ.1 γ.2 x _ (hFrameSpec τ x o).1, ← v3, mul_comm] at this
      exact this.symm)
    (by
      rintro f ⟨k, f1, f2, C, hCBound⟩
      have fr : ∀ x F, IsAdaptedFrame2 L J₀ x F → _ := fun x F u => (hFrameSpec _ x (hφ x u.1)).2.2 F u
      refine ⟨_, ⟨fun F => f (of (T F)) * (d F ^ k)⁻¹, k, ⟨(((hInitialInput g _ _ basisData).1 f f1).comp t1 fun F ⟨x, u⟩ =>
        show of (T F) ∈ domain2 c.logHeight2 from (fr x F u).1.symm ▸ (hφ x u.1).1).mul ((d1.pow k).inv fun F ⟨x, u⟩ =>
          pow_ne_zero k ((fr x F u).2.elim fun v w => w.2.2.symm ▸ w.1)), fun x F u v v1 => ?_, fun γ hγ x F u => ?_,
        C, fun x F u => ?_⟩, rfl⟩, fun x hx => ?_⟩
      · obtain ⟨e, w, hDetNe23, hMulEq14, hNormLe26⟩ := fr x F u
        obtain ⟨hyMem13, y2⟩ := hFrameChange (hφ x u.1) (of F * v :) ((det_mul w v).symm ▸ mul_ne_zero hDetNe23 v1)
          ((congrArg (· * v) hMulEq14).trans (Matrix.mul_assoc _ _ _))
        rw [hyMem13, y2, e, hNormLe26, det_mul, mul_pow]
        field_simp
      · obtain ⟨e, w, hDetNe23, hMulEq14, hNormLe26⟩ := fr x F u
        obtain ⟨v, v1, v2, v3⟩ := hj ⟨γ, hγ⟩ _ (hφ x u.1).1
        obtain ⟨hyMem13, y2⟩ := hFrameChange (ha ⟨γ, hγ⟩ _ x (hφ x u.1)) (hgZero2 ℂ γ * of F :) ((det_mul v w).symm ▸ mul_ne_zero v1 hDetNe23)
          ((congrArg (hgZero2 ℂ γ * ·) hMulEq14).trans (((Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * w) v2)).trans
            (Matrix.mul_assoc _ _ _)))
        rw [hyMem13, y2, e, hNormLe26, det_mul, mul_pow, f2 _ trivial _ (hφ x u.1).1, v3]
        field_simp
      · obtain ⟨e, w, hDetNe23, hMulEq14, hNormLe26⟩ := fr x F u
        refine le_trans (le_of_eq ?_) (hCBound _ (hφ x u.1).1)
        have := norm_ne_zero_iff.2 hDetNe23
        rw [e, hNormLe26, hMulEq14, blockMinGram, norm_mul, norm_inv, norm_pow, mul_pow (‖w.det‖ ^ 2), ← pow_mul, mul_comm 2 k, pow_mul]
        field_simp
      · obtain ⟨hyMem13, y2⟩ := hFrameChange (hφ x hx) (B (φ x)) (det_one.trans_ne one_ne_zero) (Matrix.mul_one _).symm
        beta_reduce
        rw [hyMem13, y2, det_one, one_pow, inv_one, mul_one])
    (fun W => ⟨fun ⟨U, u, v, e⟩ => (s1 U u).elim fun 𝔨 k => ⟨_, ⟨𝔨, k.1, (sp 𝔨 U k.1 k.2).1.2 v, rfl⟩,
      e.trans (sp 𝔨 U k.1 k.2).2⟩, fun ⟨_, ⟨𝔨, hSubalgebraCondition, hSubalgebraAux, e⟩, e'⟩ => (s2 𝔨 hSubalgebraCondition hSubalgebraAux).elim fun U u =>
        ⟨U, u.1, (sp 𝔨 U hSubalgebraCondition u.2).1.1 hSubalgebraAux, (e'.trans (by rw [e])).trans (sp 𝔨 U hSubalgebraCondition u.2).2.symm⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, u, e⟩ => e ▸ ⟨(hPhiEquivariant ⟨γ, u⟩ p hp).1, ⟨γ, u⟩, (hPhiEquivariant ⟨γ, u⟩ p hp).2⟩, fun ⟨u, γ, e⟩ =>
      ⟨γ.1, γ.2, hXUnique (hφ q u) (e.symm ▸ ha γ _ p (hφ p hp))⟩⟩)
    (main g _ _ a j _ D (lower_comparison_of_hypotheses g n m L J₀ c h Γ a ar ha) _ baseData.1)
  rw [← hd] at z
  unfold PureShimura2.FinitenessConditions PureShimura2.AtypFinite2 PureShimura2.Atypical2 PureShimura2.Optimal2 PureShimura2.sectionMassDefect PureShimura2.dim PureShimura2.chains2 PureShimura2.Subvariety2
  rw [ce]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show hull2 (fun p q => ∃ γ ∈ Γ, q = PureShimura2.act2 γ p) {x} = {q | ∃ γ ∈ Γ, q = PureShimura2.act2 γ x} from
    Set.ext fun _ => exists_eq_left] at this

end HermitianTransfer.FrameTransport
