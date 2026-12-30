import ZilberPink.Siegel.GenusDoubling.Doubling
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelGenusDoubling
open Matrix Complex Filter Topology Metric SiegelZilberPink.SiegelHeightBound
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov polM entrywiseDirectionalDeriv)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem hodgeRepTensorSquareOfParts_holds : HodgeRepTensorSquareOfParts := by
  intro _ j3 g p _ _ R
  have e : ∀ J, polM (fun a b : p × p => R.Hp a.1 b.1 * R.Hp a.2 b.2) J = polM R.Hp J ⊗ₖ polM R.Hp J := fun J => by
    ext a b; simp [polM]
  refine ⟨⟨⟨⟨fun γ => R.ρ γ ⊗ₖ R.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩,
    ⟨⟨fun a => R.dρ a ⊗ₖ 1 + 1 ⊗ₖ R.dρ a, fun a b => by rw [map_add, add_kronecker, kronecker_add]; abel⟩,
      fun c a => by simp [smul_kronecker, kronecker_smul]⟩, fun a b => R.Hp a.1 b.1 * R.Hp a.2 b.2,
    fun v h => e _ ▸ (R.pos v h).kronecker (R.pos v h), fun γ v h => ?_, fun v h w => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have : (R.ρ γ ⊗ₖ R.ρ γ).map (Int.cast : ℤ → ℝ) = (R.ρ γ).map Int.cast ⊗ₖ (R.ρ γ).map Int.cast := by ext; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, this, ← kroneckerMap_transpose, ← mul_kronecker_mul, R.inv γ v h]
  · have d : ∀ i j, DifferentiableAt ℝ (fun y => polM R.Hp (SiegelComplexStructureOfCoords y) i j) v := fun i j =>
      (AnalyticAt.aeval_mvPolynomial (fun e : NN g × NN g => (j3 g).2.1 e.1 e.2 v h) (R.Hp i j)).differentiableAt
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, mul_add, ← mul_kronecker_mul, mul_one, ← R.der v h w]
    ext a b
    simp only [entrywiseDirectionalDeriv, of_apply, kroneckerMap_apply, Matrix.add_apply, fderiv_fun_mul (d _ _) (d _ _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem span_map {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    {s : Set M} {p : Submodule R N} {y : M} (hy : y ∈ Submodule.span R s) (h : ∀ x ∈ s, f x ∈ p) : f y ∈ p :=
  (Submodule.span_le (p := p.comap f)).2 h hy

theorem kv {p R : Type} [Fintype p] [CommRing R] (s : p ≃ p) (A B y : Matrix p p R) :
    (A ⊗ₖ Bᵀ.submatrix s s) *ᵥ (fun e => y e.1 (s e.2)) = fun e => (A * y * B) e.1 (s e.2) := by
  funext e
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
  rw [← s.sum_comp fun i => ∑ j, A e.1 j * y j i * B i (s e.2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem tensorSquareKey_implication_holds : TensorSquareKeyImplication := by
  intro had ht k4 g d e _ _ h S Γ hc hH cn Λ hΛ p hp q hq
  obtain ⟨R, r1, r2⟩ := had g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (NN g) (NN g)
  replace r1 : ∀ γ, R.ρ γ = AdjointTensor γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (kv (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.dρ a = adT a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := kv (.refl _) a 1 (of (Function.curry x))
    have v := kv (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((NN g × NN g) × NN g × NN g → ℝ) →ₗ[ℝ] MatrixTensorSquare₂ g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => span_map _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := k4 g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩ _ R'
    (.span ℤ ((fun (y : MatrixTensorSquare₂ g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => span_map (mulVecLin (R'.ρ γ.1)) hb (by
      rintro _ ⟨y, hy, rfl⟩
      refine Submodule.subset_span ⟨_, hΛ γ γ.2 y hy, (kv s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [AdjointTensor, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  replace k := span_map (p := realSpanTensor Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ realSpanTensor Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  simp only [id] at k
  generalize SiegelComplexStructureOfCoords p.2.1 - SiegelComplexStructureOfCoords q.2.1 = a at k ⊢
  have u := kv s (adT a) 1 (tR y)
  have v := kv s 1 (-adT a) (tR y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-adT a)ᵀ.submatrix s s = adT a by ext x z; simp [adT, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (adT a * tR y) (tR y * adT a)).symm.subst (motive := (· ∈ realSpanTensor Λ)) k

section
variable (R : Type) [CommRing R]
theorem spR_mul (γ δ : Sp g) : spR R (γ * δ) = spR R γ * spR R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem spR_one : spR R (1 : Sp g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem spR_inv_mul_cancel (γ : Sp g) : spR R γ⁻¹ * spR R γ = 1 := by rw [← spR_mul, inv_mul_cancel, spR_one]
def adA (γ : Sp g) : Mat g R →ₐ[R] Mat g R :=
  .ofLinearMap (LinearMap.mulRight R (spR R γ⁻¹) ∘ₗ LinearMap.mulLeft R (spR R γ)) (by simpa using spR_inv_mul_cancel R γ⁻¹)
    fun a b => by simp [mul_assoc, ← mul_assoc (spR R γ⁻¹), spR_inv_mul_cancel]
theorem ad_inv (γ : Sp g) (a : Mat g R) : adA R γ⁻¹ (adA R γ a) = a := by
  simp [adA, mul_assoc, ← mul_assoc (spR R γ⁻¹), spR_inv_mul_cancel]
end
theorem ad_push (γ : Sp g) {U U' : Set (Mat g ℚ)} (h : ∀ a ∈ U, adA ℚ γ a ∈ U') {Y : Mat g ℝ} (hY : Y ∈ realSpan U) :
    adA ℝ γ Y ∈ realSpan U' := span_map (adA ℝ γ).toLinearMap hY (by
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨_, h a ha, by ext; simp [adA, spR, Matrix.mul_apply]⟩)

theorem ad_trace (γ : Sp g) (a b : Mat g ℝ) : (adA ℝ γ a * b).trace = (a * adA ℝ γ⁻¹ b).trace := by
  change (spR ℝ γ * a * spR ℝ γ⁻¹ * b).trace = (a * (spR ℝ γ⁻¹ * b * spR ℝ γ⁻¹⁻¹)).trace
  rw [inv_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
theorem comb {Γ : Subgroup (Sp g)} {U : Set (Mat g ℚ)} (h : ∀ a ∈ U, AxSchanuelOnArc.AdSpan ℝ Γ a) {Y : Mat g ℝ} (hY : Y ∈ realSpan U) :
    AxSchanuelOnArc.AdComb Γ Y := by
  let Ψ : Mat g ℝ →ₗ[ℝ] Mat g ℝ → Mat g ℝ := .pi fun b => LinearMap.mulRight ℝ b - LinearMap.mulLeft ℝ b
  obtain ⟨l, l1, l2⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (span_map (p := .span ℝ (AdR ℝ '' (Γ : Set (Sp g)))) Ψ hY (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, c, u, v⟩ := h a ha
      have : Ψ (a.map Rat.cast) = ∑ γ ∈ s, (c γ : ℝ) • (AdR ℝ γ - AdR ℝ 1) := funext fun b =>
        (v b).trans (by simp [AdR, spR_one, Finset.sum_apply])
      beta_reduce
      rw [this]
      exact sum_mem fun γ x => Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span ⟨γ, u γ x, rfl⟩) (Submodule.subset_span ⟨1, Γ.one_mem, rfl⟩))))
  exact ⟨l.support, l, l1, fun b => (congrFun l2 b).symm.trans (by simp [Finsupp.linearCombination_apply, Finsupp.sum])⟩

theorem spl_of_parts_holds : MonodromySplittingOfParts := by
  intro j3 mon a1c l5 g d e _ _ h S Γ hc hH cn
  obtain ⟨𝔫, n1, n2, n3, n4, n5⟩ := mon g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := l5 g 𝔫 (sym p.2.1)
    ⟨hH p hp, n1, fun a ha => n4 p.2.1 ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show cx (sym p.2.1) = SiegelComplexStructureOfCoords p.2.1 from rfl] at a2
  simp only [Subgroup.range_subtype] at n5
  replace n2 : ∀ q ∈ S, ∀ q' ∈ S, SiegelComplexStructureOfCoords q.2.1 - SiegelComplexStructureOfCoords q'.2.1 ∈ rs 𝔫 := fun q a q' b => n2 q.2.1 ⟨q, a, rfl⟩ q'.2.1 ⟨q', b, rfl⟩
  have mv : ∀ γ, ∀ q ∈ S, SiegelComplexStructureOfCoords (actF γ q.2).1 = adA ℝ γ (SiegelComplexStructureOfCoords q.2.1) := fun γ q a => ((j3 g).2.2 γ).2 _ (hH q a)
  have st : ∀ γ ∈ Γ, ∀ Y ∈ rs 𝔫, adA ℝ γ Y ∈ rs 𝔫 := fun γ a Y => ad_push γ fun x hx => by
    refine n3 (𝔫.comap (adA ℚ γ).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := ad_push γ⁻¹ (U' := {x | adA ℚ γ x ∈ 𝔫}) (fun x hx => by
      have := ad_inv ℚ γ⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (n2 _ (hc.stable γ a q b) _ (hc.stable γ a q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, ad_inv] at this
    exact this
  refine ⟨SiegelComplexStructureOfCoords p.2.1 - A, fun γ a => sub_eq_zero.1 (nd (adA ℝ γ (SiegelComplexStructureOfCoords p.2.1 - A) - (SiegelComplexStructureOfCoords p.2.1 - A)) ?_ fun W w => ?_),
    fun q hq => comb (fun a ha => ((a1c g Γ).2 a (n5 a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (n2 _ (hc.stable γ a p hp) p hp) (sub_mem (st γ a A a1) a1)
  · rw [sub_mul, trace_sub, ad_trace, (a2 W w).2, (a2 _ (st γ⁻¹ (Γ.inv_mem a) W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (n2 q hq p hp) a1

def HasDiagonalBlockAt {m n R : Type} [Zero R] (f : m → n) (A : Matrix n n R) (a : Matrix m m R) : Prop :=
  A.submatrix f f = a ∧ ∀ p r, r ∉ Set.range f → A (f p) r = 0 ∧ A r (f p) = 0
section
variable {m n k k' R : Type} [CommRing R] {f : m → n} {A B : Matrix n n R} {a b : Matrix m m R}
theorem HasDiagonalBlockAt.l [Fintype m] [Fintype n] (h : HasDiagonalBlockAt f A a) (hf : Function.Injective f) (Y : Matrix n k R) (t : k' → k) :
    (A * Y).submatrix f t = a * Y.submatrix f t := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_left (h.2 p r x).1 _) fun _ => h.1 ▸ rfl).symm
theorem HasDiagonalBlockAt.r [Fintype m] [Fintype n] (h : HasDiagonalBlockAt f A a) (hf : Function.Injective f) (Y : Matrix k n R) (t : k' → k) :
    (Y * A).submatrix t f = Y.submatrix t f * a := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_right _ (h.2 q r x).2) fun _ => h.1 ▸ rfl).symm
theorem HasDiagonalBlockAt.T (h : HasDiagonalBlockAt f A a) : HasDiagonalBlockAt f Aᵀ aᵀ := ⟨congrArg transpose h.1, fun p r x => (h.2 p r x).symm⟩
theorem HasDiagonalBlockAt.sub (h : HasDiagonalBlockAt f A a) (h' : HasDiagonalBlockAt f B b) : HasDiagonalBlockAt f (A - B) (a - b) :=
  ⟨congrArg₂ (· - ·) h.1 h'.1, fun p r x => by simp [h.2 p r x, h'.2 p r x]⟩
theorem HasDiagonalBlockAt.kr (h : HasDiagonalBlockAt f A a) (h' : HasDiagonalBlockAt f B b) : HasDiagonalBlockAt (Prod.map f f) (A ⊗ₖ B) (a ⊗ₖ b) :=
  ⟨h.1 ▸ h'.1 ▸ rfl, fun p r x => by
    rw [Set.range_prodMap, Set.mem_prod, not_and_or] at x
    rcases x with x | x
    exacts [by simp [h.2 p.1 _ x], by simp [h'.2 p.2 _ x]]⟩
theorem hasDiagonalBlockAt_dblM (c : Bool → Mat g R) (j : Bool) : HasDiagonalBlockAt (io j) (doublingMatrix c) (c j) :=
  ⟨by ext; simp [dblM_io_io], fun p r x => by
    obtain ⟨i, q, rfl⟩ := exists_eq_io r
    have : i ≠ j := fun e => x ⟨q, e ▸ rfl⟩
    simp [dblM_io_io, this, this.symm]⟩
end

theorem act_sym (j2 : AxSchanuelOnArc.J2) (γ : Sp g) {v : SymmetricCoordinateSpace g} (h : v ∈ HS g) : act γ.1 (sym v) = sym (actV γ v) := by
  obtain ⟨a, -, b, -⟩ := (j2 g).2.2.2 γ v h
  rw [← fromBlocks_toBlocks (spR ℂ γ), fromBlocks_mul_fromRows, fromRows_mul, mul_one] at b
  exact (congrArg (· * _) (fromRows_inj b).1).trans (mul_nonsing_inv_cancel_right _ _ a.isUnit)

theorem familyOfParts_holds : FamilyOfParts := by
  intro j2 _ db k1 spl g d e _ _ h S Γ ρ hc hH cn bl f4
  obtain ⟨b1, -, b2, b⟩ := db g
  choose π hπ using b1
  have ij : ∀ j, Function.Injective (io j : NN g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (emb_inj.1 e).2, fun _ _ e => (emb_inj.1 e).2⟩
  have pv : ∀ p ∈ S, p.2.1 = doublingVector fun j => prV j p.2.1 := fun p a => by
    obtain ⟨v, x⟩ := bl.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => b2 j (hH p a)
  have bJ : ∀ p ∈ S, ∀ j, HasDiagonalBlockAt (io j) (SiegelComplexStructureOfCoords p.2.1) (cx (sym (prV j p.2.1))) := fun p a j =>
    ((congrArg SiegelComplexStructureOfCoords (pv p a)).trans (B p a).2.1).symm ▸ hasDiagonalBlockAt_dblM (fun j => SiegelComplexStructureOfCoords (prV j p.2.1)) j
  have bγ : ∀ (γ : Γ) j, HasDiagonalBlockAt (io j) γ.1.1 (ρ j γ).1 := fun γ j => (bl.2 γ).symm ▸ hasDiagonalBlockAt_dblM _ j
  have bi : ∀ (γ : Γ) j, HasDiagonalBlockAt (io j) (γ.1⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => map_inv (ρ j) γ ▸ bγ γ⁻¹ j
  have bR : ∀ (γ : Γ) j, HasDiagonalBlockAt (io j) (spR ℝ γ.1) (spR ℝ (ρ j γ)) := fun γ j => by
    rw [spR, bl.2 γ, dbl_map Int.cast Int.cast_zero]; exact hasDiagonalBlockAt_dblM _ j
  have bA : ∀ (γ : Γ) j Z, (AdR ℝ γ.1 Z).submatrix (io j) (io j) = AdR ℝ (ρ j γ) (Z.submatrix (io j) (io j)) := fun γ j Z => by
    rw [AdR, AdR, ← map_inv, ← (bR γ j).l (ij j), ← (bR γ⁻¹ j).r (ij j)]; rfl
  have b1 : ∀ j, HasDiagonalBlockAt (io j) (1 : Mat (g + g) ℝ) 1 := fun j => (genusDoublingAlgHom g ℝ).map_one ▸ hasDiagonalBlockAt_dblM 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuous_pi fun j => ?_).continuousOn, fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact b2 j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.stable γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (act_sym j2 _ (b2 j (hH p a))).symm⟩
    exact (congrArg (prV j) ((congrArg _ (pv p a)).trans ((B p a).2.2.1 _ _ (bl.2 γ)))).trans ((b _).1 j)
  · simp only [← hπ]
    exact (symmetricMatrixLinearMap g).continuous_of_finiteDimensional.comp (by fun_prop)
  · simpa [← (bγ γ j).1, Matrix.one_apply, (ij j).eq_iff] using f4 γ γ.2 (io j p) (io j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have i2 := fun j => (ij j).prodMap (ij j)
    have ba := fun j => ((((bJ p hp j).sub (bJ q hq j)).kr (b1 j)).sub ((b1 j).kr ((bJ p hp j).sub (bJ q hq j)).T))
    let Ψ : MatrixTensorSquare₂ (g + g) ℝ →ₗ[ℝ] MatrixTensorSquare₂ g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (io j) (io j)) (Prod.map (io i) (io i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => span_map _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : MatrixTensorSquare₂ (g + g) ℤ, y'.submatrix (Prod.map (io j) (io j)) (Prod.map (io i) (io i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (io j) (io j)) (Prod.map (io i) (io i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((i2 j).prodMap (i2 i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (realSpanTensor Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (k1 _ d e h S Γ hc hH cn {y | y.submatrix (Prod.map (io j) (io j)) (Prod.map (io i) (io i)) ∈ Λ} (fun γ a y c => by
        have := hΛ ⟨γ, a⟩ _ c
        rw [← map_inv, AdjointTensor, AdjointTensor, ← ((bγ _ j).kr (bi _ j).T).l (i2 j), ← ((bγ _ i).kr (bi _ i).T).r (i2 i)] at this
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((ba j).l (i2 j) _ _) ((ba i).r (i2 i) _ _)).subst (motive := (· ∈ realSpanTensor Λ)) k
  · obtain ⟨Z, z1, z2⟩ := spl _ d e h S Γ hc hH cn
    refine ⟨Z.submatrix (io j) (io j), fun γ => by rw [← bA, z1 _ γ.2], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := z2 p hp
    let Ψ : Mat (g + g) ℝ →ₗ[ℝ] Mat g ℝ := ⟨⟨fun t => t.submatrix (io j) (io j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := hasDiagonalBlockAt_dblM (fun _ => x) j
    have k : Ψ _ ∈ U := (v (doublingMatrix fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _
      (((bA ⟨γ, u γ a⟩ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (bJ p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (ij j) _ _) (t.l (ij j) _ _)).subst (motive := (· ∈ U)) k

end SiegelZilberPink.SiegelGenusDoubling
