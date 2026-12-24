/- Reading edition
Builds nonzero Lie representations carrying a complex structure X with X² = −1 whose
commutators equal 2i times the adjoint action, and shows exponentials of real adjoint
actions preserve real spans.
-/

import P.PureShimura.T.TransportOfFlatSubspacesAlongHoms
import P.PureShimura.T.ToolkitAndPeriodRepresentations
import P.PureShimura.S.SimpleSubalgebraNormalizerComparison

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Complex PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.LT PureShimura2.LT.M
open NormedSpace (exp)
open SubdataAndModularForms (hMem8)
open Lie (Ab IsInvariantFamily IsSpecialPoint)
variable {n : ℕ} (L : LieLattice2 n) {ι : Type} [Fintype ι] [DecidableEq ι] (R : Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (S : Submodule ℂ (Vec2 n ℂ))

def IsLieRepresentation : Prop := ∀ a ∈ S, ∀ b ∈ S, R (monoElt L a b) = R a * R b - R b * R a
def AuxiliaryBounds (y : Vec2 n ℝ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ X, X * X = -1 ∧ ∀ b ∈ S, X * R b - R b * X = (2 * I) • R (monoElt L (σ ∘ (-I • permutationTags y)) b)
variable {L R S}
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem abelian_of_rep {r J E} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.RationalSlTwoFrame L J E A ⊤) (hIndexJ : J ∈ periodPoints2 L) (cm : IsSpecialPoint E) (z : J ≠ 0) (h : IsLieRepresentation L R (degreeBlock ⊤))
    (d : R ≠ 0) (t : AuxiliaryBounds L R (degreeBlock ⊤) J) : Ab A (Set.range P.μ) := by
  have lie : ∀ x y, ⁅R x, R y⁆ = R (ad L ℂ x *ᵥ y) := fun x y => (h x (Top.U.mem_degreeBlock_top x) y (Top.U.mem_degreeBlock_top y)).symm
  obtain ⟨σ, i₀, n0⟩ : ∃ (σ : ℂ ≃+* ℂ) (i : _), R (σ ∘ P.e i) ≠ 0 := by
    by_contra! k
    exact d (LinearMap.ext (EndomorphismLevelData.gen P (LinearMap.ker R) (fun x (u : R x = 0) y _ => (lie x y).symm.trans (by rw [u, zero_lie])) k))
  have progression2 : IsTranslationBound A (fun i => R (σ ∘ P.e i)) fun i => R (σ ∘ P.f i) :=
    have r := (EndomorphismLevelData.progression2 P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg R (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg R (r.hf i j), fun i j d => by rw [lie, ← R.map_zero]; exact congrArg R (r.hEq6 i j d)⟩
  have ne : ∀ i, R (σ ∘ P.e i) ≠ 0 := fun i => (P.isActiveSlot.1.con {i | R (σ ∘ P.e i) ≠ 0} ⟨i₀, n0⟩ fun i u j v w =>
    smul_ne_zero (Int.cast_ne_zero.2 v) u ((Int.cast_smul_eq_zsmul ℂ _ _).trans ((progression2.he i j).symm.trans
      (by simp only [w, zero_lie])))).ge (Set.mem_univ i)
  obtain ⟨l, hWeightSpec, v, v0, q⟩ := progression2.wt (V := ι → ℂ) P.isActiveSlot.1.two ne i₀ fun q =>
    n0 (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  have hWeightMu : ∀ τ, Lie.ExplicitAbc A l (P.μ τ) := fun τ => by
    obtain ⟨x, sq, e⟩ := t (τ.symm.trans σ)
    have hBracketOfEigen : ∀ (y : Vec2 n ℂ) (m : ℤ), ad L ℂ (permutationTags J) *ᵥ τ ∘ y = (I * m) • τ ∘ y → ⁅x, R (σ ∘ y)⁆ = (m * (2 * I)) • R (σ ∘ y) :=
      fun y m u => (e _ (Top.U.mem_degreeBlock_top _)).trans (by
        rw [show σ ∘ y = τ.symm.trans σ ∘ τ ∘ y from congrArg (σ ∘ ·) (symm_comp_comp τ y).symm, monoElt, ← comp_ad_mulVec, ad_smul, smul_mulVec, u, smul_smul,
          comp_smul2, map_smul, smul_smul, show -I * (I * m) = m by rw [← mul_assoc, neg_mul, I_mul_I]; ring, map_intCast, mul_comm])
    have a := fun i => And.intro (hBracketOfEigen _ _ (P.third_joint_of_generation_and_bounds τ i)) ((hBracketOfEigen _ (-P.μ τ i) (by simpa using EndomorphismLevelData.basisThreePointLimit P cm τ i)).trans
      (congrArg (· • _) (by push_cast; ring : _ = -(P.μ τ i * (2 * I)))))
    obtain ⟨c, w⟩ := HasShiftedWeightVector.z (A := A) a v0 q
    have k : ∀ m, IsInvariantFamily A l m → HasShiftedWeightVector (ι → ℂ) x c A _ _ (P.μ τ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s progression2 P.isActiveSlot.1.two ne a i
    exact fun m m' o o' => (k m o).eq_zero_of_zsmul_eq_zero (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨τ, u⟩ := Top.U.exists_weight_coord_ne_zero P hIndexJ z
  exact ⟨l, ⟨hWeightSpec, minuscule_of_explicit P.isActiveSlot.1 u (hWeightMu τ)⟩, Set.forall_mem_range.2 hWeightMu⟩
theorem exists_rep_with_complex_structure (hFinMod : Lie.DefiningMatrixHeightBound) {𝔰 : Type} [LieRing 𝔰] [LieAlgebra ℂ 𝔰] [FiniteDimensional ℂ 𝔰] [LieAlgebra.IsSimple ℂ 𝔰]
    {H : LieSubalgebra ℂ 𝔰} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) {𝓥} (a : Ab b.A 𝓥) : ∃ (s : Finset (Fin r → ℤ))
    (ρ : 𝔰 →ₗ[ℂ] Matrix s s ℂ), ρ ≠ 0 ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ x : H, ∀ μ ∈ 𝓥, HasBaseSupport b x μ →
      ∃ X, X * X = -1 ∧ ∀ y, X * ρ y - ρ y * X = (2 * I) • ρ ⁅x.1, y⁆ := by
  obtain ⟨ϖ, w, a⟩ := a
  obtain ⟨s, ρ, s1, s2, hRhoSpec⟩ := hFinMod 𝔰 H r b ϖ w
  refine ⟨s, ρ, fun z => w.1 (funext fun i => by_contra fun d => ?_), s2, fun x μ m v => ?_⟩
  · have k : ∀ m m' : s, m'.1 ≠ m.1 + Pi.single i 1 := fun m m' e => by simpa [z, e] using congrFun₂ (hRhoSpec i).1 m m'
    have := abs_le.1 (abs_coord_le_one_of_minuscule w.2 i)
    have o := (s1 _).2 (.s 0 i .z)
    rw [Pi.zero_apply] at d
    obtain e | e : ϖ i = 1 ∨ ϖ i = -1 := by omega
    exacts [k ⟨0, (s1 0).2 .z⟩ ⟨_, o⟩ (by simp [e]), k ⟨_, o⟩ ⟨0, (s1 0).2 .z⟩ (by simp [e, Pi.single_neg])]
  obtain ⟨k, hk⟩ := exists_two_values_of_diff_le_one (ν := fun m : s => m.1 ⬝ᵥ μ) fun p q => sub_dotProduct p.1 q.1 μ ▸ a μ m _ _ ((s1 _).1 p.2) ((s1 _).1 q.2)
  refine ⟨diagonal fun m => I * (2 * k + 1 - 2 * (m.1 ⬝ᵥ μ : ℤ)), ?_, fun y => ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_neg]
    exact congrArg _ (funext fun m => by rcases hk m with e | e <;> rw [e] <;> push_cast <;> linear_combination I_mul_I)
  have := (IntertwinesBracket.hEq6 (b' := b) (f := LieHom.id) (x := x.1) (z := x) fun _ => rfl)
  simp only [LieHom.id_apply, v _] at this
  induction b.span_ef.ge (LieSubalgebra.mem_top y) using LieSubalgebra.lieSpan_induction with
  | zero => simp
  | add _ _ _ _ u v => rw [lie_add, map_add, map_add, smul_add, ← u, ← v]; noncomm_ring
  | smul _ _ _ u => rw [lie_smul, map_smul, map_smul, smul_comm, ← u, mul_smul_comm, smul_mul_assoc, smul_sub]
  | lie _ _ _ _ u v =>
    rw [leibniz_lie, map_add, s2 _ ⁅_, _⁆, s2 ⁅_, _⁆, smul_add, smul_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm,
      ← smul_mul_assoc, ← u, ← v, s2]
    noncomm_ring
  | mem y u =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := u <;> ext m m' <;>
      simp only [this, map_smul, hRhoSpec, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, transpose_apply, of_apply,
        smul_eq_mul] <;> split_ifs with e <;> simp [e] <;> ring

variable {D : Datum2} {R : Vec2 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {U V : RationalSubspace D.n} {x y Y : Vec2 D.n ℝ}
theorem exp_ad_mulVec_mem_real_span (s : D.Sub V) (m : Y ∈ project2 V) (u : y ∈ project2 V) : exp (ad D.L ℝ Y) *ᵥ y ∈ project2 V :=
  sub_add_cancel (_ *ᵥ y) y ▸ add_mem (DomainOrbitGeometry.exp_sub_mem (realSpan_isSub s Y m) (realSpan_isSub s Y m y u)) u
open scoped Matrix.Norms.Operator in
theorem exists_conj_intertwining_exp_ad (s : D.Sub V) (m : Y ∈ project2 V) (h : IsLieRepresentation D.L R (degreeBlock V)) : ∃ G G', G' * G = 1 ∧
    ∀ b ∈ degreeBlock V, G' * R ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b) * G = R b := by
  have k : ∀ G G' A, (∀ b ∈ V, G' * R (A *ᵥ hLowBound3 D.n b) * G = R (hLowBound3 D.n b)) → ∀ b ∈ degreeBlock V, G' * R (A *ᵥ b) * G = R b := fun G G' A =>
    (span_le_of_real_mem (S := LinearMap.eqLocus ((LinearMap.mulLeftRight ℂ (G', G)).comp (R.comp A.mulVecLin)) R)).2
  refine ⟨exp (R (permutationTags Y)), exp (-R (permutationTags Y)), exp_neg_mul_exp ℝ _, k _ _ _ fun b u => ?_⟩
  let Φ : SquareMatrix D.n ℝ →ₗ[ℝ] Matrix ι ι ℂ := (R.restrictScalars ℝ).comp ((ofRealCLM.toLinearMap.compLeft _).comp
    ((mulVecBilin ℝ ℝ).flip (countable_algebraicClosure_rat b)))
  have e : ∀ A, Φ A = R (permutationTags (A *ᵥ countable_algebraicClosure_rat b)) := fun _ => rfl
  have := ode_mem_invariant (R (permutationTags Y)) (φ := fun t : ℝ => Φ (exp (t • ad D.L ℝ Y))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' _ t)).congr_deriv ((e _).trans (by
      rw [e, ← mulVec_mulVec, complexify_mulVec2, ← ad_complexify, ← ad_smul]
      exact h _ (complexify_mem_iff_mem_real m) _ (complexify_mem_iff_mem_real (exp_ad_mulVec_mem_real_span s (Submodule.smul_mem _ t m) (cast_mem_realSpan u)))))
  rw [ratToComplex_eq_ofReal, ← complexify_mulVec2]
  simp only [e, one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  exact this
theorem AuxiliaryBounds.move (a : D.IsAdmissibleExtension V y) (m : x ∈ D.subspaceSlice V y) (h : IsLieRepresentation D.L R (degreeBlock V)) (t : AuxiliaryBounds D.L R (degreeBlock V) x) : AuxiliaryBounds D.L R (degreeBlock V) y := fun σ => by
  obtain ⟨Y, o, rfl⟩ := (DomainOrbitGeometry.orbit_eq_exp_image D V y (compatible_of_admissible a) x).1 m
  obtain ⟨X, sq, e⟩ := t σ
  obtain ⟨G, G', g1, g2⟩ : ∃ G G', G' * G = 1 ∧ ∀ b ∈ degreeBlock V, G' * R (σ ∘ ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b)) * G = R (σ ∘ b) := by
    let φ : Matrix ι ι ℂ ≃+* Matrix ι ι ℂ := σ.mapMatrix
    obtain ⟨G, G', g1, g2⟩ := exists_conj_intertwining_exp_ad (R := ⟨⟨fun b => φ.symm (R (σ ∘ b)), fun b c => by
      rw [← map_add, ← map_add]; exact congrArg (fun z => φ.symm (R z)) (funext fun _ => map_add σ _ _)⟩, fun c b =>
      show φ.symm (R (σ ∘ (c • b))) = c • φ.symm (R (σ ∘ b)) by rw [comp_smul2, map_smul]; ext; simp [φ]⟩)
      a.2.1 o fun b u c v => show φ.symm _ = φ.symm _ * φ.symm _ - φ.symm _ * φ.symm _ by
        rw [monoElt, comp_ad_mulVec, h _ (ringEquiv_mem_complexSpan σ u) _ (ringEquiv_mem_complexSpan σ v), map_sub, map_mul, map_mul]
    exact ⟨φ G, φ G', by rw [← map_mul, g1, map_one], fun b u => by simpa using congrArg φ (g2 b u)⟩
  have hMulOneRev := mul_eq_one_comm.1 g1
  refine ⟨G' * X * G, by rw [← g1]; linear_combination (norm := noncomm_ring) G' * X * hMulOneRev * X * G + G' * sq * G,
    forall_of_forall_conj σ fun b u => ?_⟩
  replace u : b ∈ degreeBlock V := symm_comp_comp σ b ▸ ringEquiv_mem_complexSpan σ.symm u
  have k := e _ (ringEquiv_mem_complexSpan σ (conj_mem_degreeBlock (A := (exp (ad D.L ℝ Y)).map ofReal) (fun c v => by
    rw [ratToComplex_eq_ofReal, ← complexify_mulVec2]; exact complexify_mem_iff_mem_real (exp_ad_mulVec_mem_real_span a.2.1 o (cast_mem_realSpan v))) b u))
  have l : Matrix.map _ ofReal * Matrix.map _ ofReal = Matrix.map _ ofReal * Matrix.map _ ofReal := (Matrix.map_mul
    (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (exp_ad_intertwines_ad (L := D.L) Y y)).trans (Matrix.map_mul (f := ofRealHom)))
  rw [monoElt, ← comp_ad_mulVec, ad_smul, smul_mulVec, ad_complexify, mulVec_mulVec, ← l, ← mulVec_mulVec, ← mulVec_smul] at k
  rw [monoElt, ← comp_ad_mulVec, ← g2 b u, ← g2 _ (bracket_mem_complexSpan a.2.1 _ (Submodule.smul_mem _ _ (complexify_mem_iff_mem_real a.2.2)) b u), ← smul_mul_assoc, ← mul_smul_comm,
    monoElt, ad_smul, smul_mulVec, ad_complexify, show (2 * I) • R _ = _ from k.symm]
  generalize R _ = Z
  linear_combination (norm := noncomm_ring) G' * X * hMulOneRev * Z * G - G' * Z * hMulOneRev * X * G
theorem exists_minimal_flat_not_le (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) : ∀ U, D.IsMinimalLie U y → U ≤ D.partner y → ¬ U ≤ V → ∃ U' ≤ U, IsMinimalFlat2 D y U' ∧ ¬ U' ≤ V :=
  fun U => by
    induction U using WellFoundedLT.induction with | _ U ih =>
    intro t l d
    obtain ⟨A, B, a1, a2, -, rfl, hSplitSpec⟩ := split overflow_le_bucket_capacity energyBounds minLie t l fun e => d (e.le.trans bot_le)
    by_cases c : A ≤ V
    · exact (ih B hSplitSpec a2 (hSplitSpec.le.trans l) fun e => d (sup_le c e)).imp fun _ u => ⟨u.1.trans hSplitSpec.le, u.2⟩
    · exact ⟨A, le_sup_left, a1, c⟩
theorem rep_eq_zero_of_le {S : Scheme2} (X : Ext S) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (e : IsMinimalFlat D U y) (l : U ≤ V)
    (h : IsLieRepresentation D.L R (degreeBlock V)) (t : AuxiliaryBounds D.L R (degreeBlock V) y) : ∀ a ∈ degreeBlock U, R a = 0 := by
  refine (span_le_of_real_mem (S := LinearMap.ker R)).2 (by_contra fun d => ?_)
  obtain ⟨U', u1, hSubspaceCond, hSubspaceSpec⟩ := exists_minimal_flat_not_le overflow_le_bucket_capacity energyBounds minLie (V := ((LinearMap.ker R).restrictScalars ℚ).comap (hLowBound3 D.n)) U e.1 e.2.1 d
  obtain ⟨D₁, φ, s, em, f1, f2, -⟩ := X.selectionMatrix.2.2.1 D U' y hSubspaceCond
  obtain rfl := Top.KernelBound.eq_map_of_mem_iff f1
  have o := DomainOrbitGeometry.top_compatible (D := D₁) (mem_connectedComponentIn D₁.mem)
  rw [ad_sub, Matrix.sub_mul, sub_eq_zero, Lie.graphPoint, ← Top.KernelBound.lieHom_cast em.2, ← Top.KernelBound.realCast_intToRat] at f2
  have w : IsIntertwiner D₁ D ⊤ (queryKey φ) D₁.y₀ y := ⟨e.1.1.1, fun a _ => ⟨fun b _ => by
    rw [mulVec_mulVec, mulVec_mulVec, Top.KernelBound.lieHom_cast em.2], by rw [← realMatrix_mulVec_cast, mulVec_mulVec, mulVec_mulVec, f2]⟩⟩
  have c1 : ∀ a b, hMem8 (queryKey φ) *ᵥ monoElt D₁.L a b = monoElt D.L (hMem8 (queryKey φ) *ᵥ a) (hMem8 (queryKey φ) *ᵥ b) := fun a b => by
    rw [show hMem8 (queryKey φ) = φ.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _, monoElt, monoElt, mulVec_mulVec b, mulVec_mulVec b,
      Top.KernelBound.lieHom_cast em.2]
  have c2 : ∀ a ∈ degreeBlock ⊤, hMem8 (queryKey φ) *ᵥ a ∈ degreeBlock V := conj_mem_degreeBlock fun a _ => complexMatrix_mulVec_ratToComplex _ a ▸ mem_degreeBlock2 (l (u1 ⟨a, trivial, rfl⟩))
  have h' : IsLieRepresentation D₁.L (R.comp (hMem8 (queryKey φ)).mulVecLin) (degreeBlock ⊤) := fun a u b v => (congrArg R (c1 a b)).trans (h _ (c2 a u) _ (c2 b v))
  have t' : AuxiliaryBounds D₁.L (R.comp (hMem8 (queryKey φ)).mulVecLin) (degreeBlock ⊤) D₁.y₀ := fun σ => (t σ).imp fun X k => ⟨k.1, forall_of_forall_conj σ fun b u =>
    (k.2 _ (c2 _ u)).trans (congrArg (fun z => (2 * I) • R z) (by
      have := congrArg (·.map ofRealHom) f2
      simp only [Matrix.map_mul] at this
      rw [mulVecLin_apply, monoElt, monoElt, ← comp_ad_mulVec, ← complexMatrix_map_ringEquiv σ, ← map_mulVec2, ← map_mulVec2, ← comp_ad_mulVec, ad_smul, ad_smul, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_mulVec, mulVec_mulVec, ad_complexify, ad_complexify]
      exact congrArg (fun A => σ ∘ (-I • A *ᵥ b)) this))⟩
  obtain ⟨J, hJSpec, E, r, A, cm, P, -⟩ := X.lie.1 _ _ _ D₁.mem ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  obtain ⟨g, m, ⟨C⟩⟩ := (X.lie.2.1 _ _ J (PrimeFiltrationFamily.mem_period_points_of_mem_domain hJSpec) E r A P cm).1 (or_iff_not_imp_left.2 fun z => abelian_of_rep P (PrimeFiltrationFamily.mem_period_points_of_mem_domain hJSpec) cm z h'
    (fun k => hSubspaceSpec (Submodule.map_le_iff_le_comap.2 fun a _ => (congrArg R (complexMatrix_mulVec_ratToComplex _ a).symm).trans (LinearMap.congr_fun k _)))
    (t'.move ⟨hJSpec, o.2.1, mem_realSpan_top⟩ ⟨o.1, mem_realSpan_top⟩ h'))
  obtain ⟨β, hBetaCond, hBetaSpec⟩ := w.symm o fun a _ k => ((s.2 (LinearMap.ker (queryKey φ).mulVecLin) fun b c (v : _ *ᵥ c = 0) =>
    ((w.2 b trivial).1 c trivial).trans (by rw [v, mulVec_zero])).resolve_right fun z => hSubspaceCond.1.2 (by
      rw [LinearMap.ker_eq_top.1 z, Submodule.map_zero])).le k
  exact (diagonalIntertwinerBounds_iff.1 e).2.2 _ u1 hSubspaceCond.1.2 hSubspaceCond.1.1 (hBetaSpec.sum_inclusion_projection (U' := ⊤) (forall_mem_map_of_forall fun a _ k => by
    rw [(hBetaCond a trivial).symm.trans k, map_zero]) (fun _ _ => trivial) (boundedWeightRep_top_of_hermitian on C ((connectedComponentIn_eq hJSpec).le o.1)))

end PureShimura2.GeometricPointStabilizers.R
