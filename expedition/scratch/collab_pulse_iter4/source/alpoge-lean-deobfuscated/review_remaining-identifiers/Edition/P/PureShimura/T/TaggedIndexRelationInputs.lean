/- Reading edition
Defines units integral at a valuation and preserving a three-step filtration, coordinate
matrices of ring points, and relation inputs between charts, proving composition and
uniqueness properties.
-/

import P.PureShimura.P.PointCountSetupAndIntegralLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Finset Datum2 PureShimura2.L Complex
open normProduct (Frame GaussianRayAgreement Over IsBoundedIsogeny translateWitt ratMatrixToComplex)
open LatticeModel (Environment IsLiftedFrobeniusMatrix EnvironmentMatrix)

variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D C p) {R : Type} [CommRing R] {M M' M'' d : ℕ} {y : Vec2 D.n ℝ}
abbrev hcLe2 (x : R →+* e.w.V) : R →+* ℂ := e.w.V.subtype.comp x
abbrev sigmaHom : ℂ →+* ℂ := e.v.σ.toRingHom
def IsIntegralFiltrationUnit (k : SquareMatrix e.s.N ℂ) : Prop := Filtration2 e.s.w k ∧ PortIndex e.v k ∧ ∃ k', PortIndex e.v k' ∧ k' * k = 1
def profileFamily (a : GaussianRayAgreement e.w C e.s M) (x : a.R →+* e.w.V) : SquareMatrix e.s.m ℂ := (of fun i j => a.A i (e.s.low j).1).map (hcLe2 e x)
def derivationMatrix2 (a : GaussianRayAgreement e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R) : SquareMatrix e.s.m ℂ := (of fun i j => a.d i (f j)).map (hcLe2 e x)
structure IsCompatibleIntertwiner (a : GaussianRayAgreement e.w C e.s M) (b : GaussianRayAgreement e.w C e.s M') (x : a.R →+* e.w.V) (η : b.R →+* a.R) (k : SquareMatrix e.s.N ℂ) : Prop where
  matrixRel : IsIntegralFiltrationUnit e k
  profileEq : derivationMatrix2 e a x (fun j => η (b.t j)) * profileFamily e b (x.comp η) = profileFamily e a x * (matrixBlock e.s.low k)ᵀ
  fr : ∀ ξ G G', e.ι.comp ξ = x → IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing ξ G → IsLiftedFrobeniusMatrix e b e.frobeniusOnValuationRing (ξ.comp η) G' →
    G'.map (hcLe2 e e.ι) * k = k.map (sigmaHom e) * G.map (hcLe2 e e.ι)
variable {e} {a : GaussianRayAgreement e.w C e.s M} {b : GaussianRayAgreement e.w C e.s M'} {c : GaussianRayAgreement e.w C e.s M''} {x : a.R →+* e.w.V} {η : b.R →+* a.R}
  {k k' : SquareMatrix e.s.N ℂ} {E E' : EnvironmentMatrix e} {α : SquareMatrix D.n ℚ}
theorem IsIntegralFiltrationUnit.mul (h : IsIntegralFiltrationUnit e k) (h' : IsIntegralFiltrationUnit e k') : IsIntegralFiltrationUnit e (k * k') :=
  let ⟨u, i, l⟩ := h.2.2; let ⟨u', i', l'⟩ := h'.2.2
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, u' * u, i'.mul i, by rw [mul_assoc, ← mul_assoc u, l, one_mul, l']⟩
theorem IsIntegralFiltrationUnit.inv2 (h : IsIntegralFiltrationUnit e k) : ∃ u, IsIntegralFiltrationUnit e u ∧ u * k = 1 :=
  let ⟨u, i, l⟩ := h.2.2; ⟨u, ⟨h.1.inv2 l, i, k, h.2.1, mul_eq_one_comm.1 l⟩, l⟩
theorem IsIntegralFiltrationUnit.norm_charpoly_root_le (h : IsIntegralFiltrationUnit e k) {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // e.s.w a = j}) (l : ℂ) (z : κ → ℂ)
    (z0 : z ≠ 0) (s : matrixBlock q k *ᵥ z = l • z) : e.v.ν l = 1 :=
  let ⟨u, g, i⟩ := h.inv2
  PortIndex.scaleParameter (U := matrixBlock q k) (U' := matrixBlock q u) (fun _ _ => h.2.1 _ _) (fun _ _ => g.2.1 _ _)
    (by rw [← matrixBlock_mul q g.1 h.1, i, matrixBlock_one]) z0 s
theorem isIntegralFiltrationUnit_map (x : R →+* e.w.V) {g : SquareMatrix e.s.N R} (u : IsUnit g) (f : Filtration2 e.s.w (g.map (hcLe2 e x))) : IsIntegralFiltrationUnit e (g.map (hcLe2 e x)) :=
  let ⟨g', i⟩ := u.exists_left_inv
  ⟨f, fun _ _ => (e.hMemIff14 _).1 (x _).2, g'.map (hcLe2 e x), fun _ _ => (e.hMemIff14 _).1 (x _).2,
    Matrix.map_mul.symm.trans (i ▸ Matrix.map_one _ (map_zero _) (map_one _))⟩
theorem mem_domain_of_on (o : a.On2 x y E) : y ∈ D.X := (a.fr x y E o).1.choose_spec.1
theorem translateWitt_one : translateWitt (D' := D) 1 y = y := (congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y)
theorem on_translate_one (o : a.On2 x y E) : a.On2 x (translateWitt (D' := D) 1 y) E := (congrArg (a.On2 x · E) translateWitt_one).mpr o
theorem absProjHeight_one (h : 0 < d) : IsBoundedIsogeny D D d 1 :=
  have o : D.Hom D 1 := ⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y h => (congrArg (· ∈ D.X) translateWitt_one).mpr h⟩
  ⟨h, o, 1, o, mul_one _, mul_one _, fun i j => by constructor <;> simp only [one_apply] <;> split_ifs <;> simp⟩
theorem ratCast_one2 : ratMatrixToComplex (1 : SquareMatrix D.n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem isUnit_det_of_relation {f : Fin e.s.m → a.R} {z : b.R →+* e.w.V} {B : SquareMatrix e.s.m ℂ} (h : derivationMatrix2 e a x f * profileFamily e b z = profileFamily e a x * Bᵀ)
    (l : 1 ≤ e.v.ν B.det) : IsUnit (x (of fun i j => a.d i (f j)).det) := by
  have := congrArg (fun A => e.v.ν A.det) h
  simp only [det_mul, map_mul, det_transpose, derivationMatrix2, profileFamily, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact (isUnit_iff_valuation_ge_one e).2 ((one_le_mul_of_one_le_of_one_le ((isUnit_iff_valuation_ge_one e).1 (a.hsCompat.map x)) l).trans (this.ge.trans
    (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.hMemIff14 _).1 (z _).2))))
variable (H : PointCountHypotheses e)
include H
theorem period_matrices_of_integral_pairing (m : a ∈ e.𝒜 M) (ξ : a.R →+* e.W) : ∃ G, IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing ξ G :=
  let ⟨φ, f⟩ := (H.ok M a m).1; let ⟨G, u⟩ := H.fb M a m φ f ξ; ⟨G, φ, f, u⟩
theorem huSpec3 (m : 3 ∣ M) (o : a.On2 x y E) (o' : a.On2 x y E') : E' = E := by
  obtain ⟨γ, g, s, t⟩ := ((a.fr x y E o).2.2 y E').1 o'
  have w : D.subspaceSlice ⊥ y = {y} := Set.ext fun z => ⟨fun h => sub_eq_zero.1 ((realSpan_le_iff (W := ⊥)).2 (fun _ h =>
    (congrArg countable_algebraicClosure_rat h).trans (funext fun _ => Rat.cast_zero)) h.2), fun h => (congrArg (· ∈ D.subspaceSlice ⊥ y) h).mpr (PrimeFiltrationFamily.mem_own_lie_domain (mem_domain_of_on o))⟩
  have := (H.c2 D ⊥ y γ ((Subgroup.closure_mono fun _ h => And.intro h.1 fun i j =>
    (Int.natCast_dvd_natCast.2 m).trans (h.2 i j) : D.level2 M ≤ D.level2 3) g)
    ⟨PrimeFiltrationFamily.bot_compatible (mem_domain_of_on o), fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, ← s])).2
  have k : castMap2 γ = 1 := ext_of_mulVec_single fun i => (this _ (mem_centralizer_iff2.2 fun x h => by
    rw [show x = 0 from h, ad_zero, zero_mulVec])).trans (one_mulVec _).symm
  rw [← t, show γ.1.map (Int.cast : ℤ → ℂ) = ratMatrixToComplex (castMap2 γ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, k, ratCast_one2,
    Matrix.mul_one]
theorem exists_intertwiner_of_hecke (haMem18 : a ∈ e.𝒜 M) (hbMem10 : b ∈ e.𝒜 M') (m : 3 ∣ M) (m' : 3 ∣ M') (cd : d.Coprime p) (hk : IsBoundedIsogeny D D d α)
    {g : GL (Fin e.s.N) a.R} (h : Over a b η g α) (o : a.On2 x y E) (o' : b.On2 (x.comp η) (translateWitt α y) E') :
    ∃ k, IsCompatibleIntertwiner e a b x η k ∧ E' * ratMatrixToComplex α = k * E := by
  have fl : Filtration2 e.s.w g.1 := h.2.1
  refine ⟨g.1.map (hcLe2 e x), ⟨isIntegralFiltrationUnit_map x g.isUnit (fl.map (map_zero _)), Matrix.ext fun i j => ?_, ?_⟩, ?_⟩
  · have u : ad e.s.L a.R (g.1 *ᵥ a.A i - ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) = g.1.map (-a.d i) * g⁻¹.1 := by
      rw [Units.eq_mul_inv_iff_mul_eq, ad_sub, sub_mul, ← h.1 i, ← h.2.2.1, one_smul, sub_add_cancel_right]; rfl
    have v : ∀ z, ad e.s.L ℂ (hcLe2 e x ∘ z) = (ad e.s.L a.R z).map (hcLe2 e x) := fun z => Matrix.ext fun i j => by
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
    have := coord_zero_of_ad_filtered (a.fr x y E o).2.1 (mem_domain_of_on o) ((congrArg (Filtration2 e.s.w) ((v _).trans (congrArg (Matrix.map · (hcLe2 e x)) u))).mpr
      (((fl.map (map_zero _)).mul (fl.inv2 g.inv_mul)).map (map_zero _))) (e.s.low j).2
    rw [Function.comp_apply, Pi.sub_apply, ← congrFun (matrixBlock_mulVec e.s.low fl fun c l => absurd l (Fin.not_lt_zero _)) j, map_sub,
      sub_eq_zero] at this
    simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  · rintro ξ G _ rfl u ⟨φ, f, Y', t', rfl⟩
    obtain ⟨φ', f', s, w⟩ := e.approxData.nat M M' a haMem18 b hbMem10 η g α d cd hk h φ f
    obtain ⟨Y, t, rfl⟩ := (H.ok M a haMem18).2 φ' f' ξ G u
    have z := H.nat M M' a haMem18 b hbMem10 φ' φ η g.1 f' f h.1 _ _ Y Y' t
      ((congrArg (fun q => LatticeModel.IsPrimrecBoundedIndex e.H (e.selectCoordinateBlock b φ) (primeIdeal3 e) (ξ.comp q) (e.frobeniusOnValuationRing.comp (ξ.comp η)) Y') s).mpr t')
    have w' : (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (ξ.comp φ') * (e.Φ a φ').map ξ :=
      (Matrix.map_mul (L := (e.Φ b φ).map η) (M := g.1) (f := ξ)).symm.trans ((congrArg (Matrix.map · ξ) w).trans
        (Matrix.map_mul (L := g.1.map φ') (M := e.Φ a φ') (f := ξ)))
    have r : Y' * (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (e.frobeniusOnValuationRing.comp ξ) * (Y * (e.Φ a φ').map ξ) := by
      rw [mul_assoc, w', ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) z
    replace r := congrArg (hcLe2 e e.ι).mapMatrix r
    rw [map_mul, map_mul _ (g.1.map _)] at r
    exact r.trans (congrArg (· * _) (Matrix.ext fun i j => e.hK.1 (ξ (g.1 i j))))
  · obtain ⟨E₁, E₂, u, u', w⟩ := h.2.2.2 x y E o
    rw [huSpec3 H m o u, huSpec3 H m' o' u', Nat.cast_one, one_smul] at w
    exact w
theorem IsCompatibleIntertwiner.comp (hbMem10 : b ∈ e.𝒜 M') {θ : c.R →+* b.R} (h : IsCompatibleIntertwiner e a b x η k) (h' : IsCompatibleIntertwiner e b c (x.comp η) θ k') :
    IsCompatibleIntertwiner e a c x (η.comp θ) (k' * k) := by
  refine ⟨h'.matrixRel.mul h.matrixRel, ?_, fun ξ G G' s u u' => ?_⟩
  · rw [matrixBlock_mul _ h'.matrixRel.1 h.matrixRel.1, transpose_mul, ← mul_assoc, ← h.profileEq, mul_assoc, ← h'.profileEq, ← mul_assoc]
    refine congrArg (· * _) (Matrix.ext fun i j => (congrArg (hcLe2 e x) (chain_of_normal (H.levelSubgroupEtaleReduction_holds p _ _ b.t ⟨b.eq_one_of_pow_eq_one_of_reduction, b.torsion_bound_of_projection_inputs⟩ b.intervalProjection2) b.dt a.eq_one_of_pow_eq_one_of_reduction
      a.torsion_bound_of_projection_inputs.toIsHausdorff η (a.d i) (θ (c.t j)))).trans ?_)
    simp only [map_sum, map_mul]
    rfl
  · obtain ⟨G₁, u₁⟩ := period_matrices_of_integral_pairing H hbMem10 (ξ.comp η)
    rw [← mul_assoc, h'.fr _ G₁ G' (s ▸ rfl) u₁ u', mul_assoc, h.fr ξ G G₁ s u u₁, Matrix.map_mul, mul_assoc]
theorem eq_zero_of_zsmul_eq_zero {b b' : GaussianRayAgreement e.w C e.s 3} (hbMem10 : b ∈ e.𝒜 3) (mb' : b' ∈ e.𝒜 3) (cd : d.Coprime p) (hk : IsBoundedIsogeny D D d α)
    {x : b.R →+* e.w.V} {x' : b'.R →+* e.w.V} (o : b.On2 x y E) (o' : b'.On2 x' (translateWitt α y) E') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z η η' k k',
      RingHom.comp z η = x ∧ RingHom.comp z η' = x' ∧ IsCompatibleIntertwiner e a b z η k ∧ IsCompatibleIntertwiner e a b' z η' (k' * k) ∧ IsIntegralFiltrationUnit e k' ∧ E' * ratMatrixToComplex α = k' * E := by
  have h1 : IsBoundedIsogeny D D d 1 := absProjHeight_one hk.1
  have m : 3 ∣ 3 * 1 * d ^ 2 := dvd_mul_right 3 _
  obtain ⟨a₀, m₀, x₀, hXSpec, g₀, ⟨E₀, hESpec⟩, rfl, v₀⟩ := e.approxData.exists_lift_over 1 d 1 y b hbMem10 x E p.coprime_one_left cd h1 (mem_domain_of_on o) (on_translate_one o)
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, rfl, v₁⟩ := e.approxData.exists_lift_over 1 d α y b' mb' x' E' p.coprime_one_left cd hk (mem_domain_of_on o) o'
  obtain ⟨a, haMem18, hMeet, θ₁, f₀, f₁, z, w₀, w₁, rfl, rfl, F, q⟩ := e.approxData.meet _ a₀ m₀ a₁ m₁ _ _ y _ _ hESpec o₁
  obtain ⟨k₀, r₀, s₀⟩ := exists_intertwiner_of_hecke H m₀ hbMem10 m dvd_rfl cd h1 v₀ hESpec (on_translate_one o)
  obtain ⟨k₁, r₁, s₁⟩ := exists_intertwiner_of_hecke H m₁ mb' m dvd_rfl cd hk v₁ o₁ o'
  obtain ⟨l₀, t₀, u₀⟩ := exists_intertwiner_of_hecke H haMem18 m₀ m m cd h1 w₀ q (on_translate_one hESpec)
  obtain ⟨l₁, t₁, u₁⟩ := exists_intertwiner_of_hecke H haMem18 m₁ m m cd h1 w₁ q (on_translate_one o₁)
  rw [ratCast_one2, Matrix.mul_one] at s₀ u₀ u₁
  obtain ⟨u, g, i⟩ := (r₀.matrixRel.mul t₀.matrixRel).inv2
  refine ⟨_, a, haMem18, z, hMeet.comp hXSpec, θ₁.comp η₁, _, k₁ * l₁ * u, rfl, rfl, t₀.comp H m₀ r₀, ?_, (r₁.matrixRel.mul t₁.matrixRel).mul g, ?_⟩
  · rw [mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁)]; exact t₁.comp H m₁ r₁
  · rw [s₁, s₀, u₀, u₁, ← Matrix.mul_assoc k₀, ← Matrix.mul_assoc _ (k₀ * l₀), mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁),
      Matrix.mul_assoc]

end PureShimura2.hasTranslationInvariantSize
