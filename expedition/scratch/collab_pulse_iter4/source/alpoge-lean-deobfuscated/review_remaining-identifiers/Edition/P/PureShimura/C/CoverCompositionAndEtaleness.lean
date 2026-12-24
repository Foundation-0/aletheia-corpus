/- Reading edition
Shows that covering maps between coordinate algebras compose with multiplied matrices and
level parameters, and that the resulting ring maps and coordinate evaluations are étale
mod p.
-/

import P.PureShimura.D.DerivationConstantsSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.N
open Matrix LatticeModel LatticeModel.TriBits LatticeModel.K
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over)
open MvPolynomial (eval₂Hom)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L L' L'' d : ℕ} {a : LevelStructure2 e L} {b : LevelStructure2 e L'} {c : LevelStructure2 e L''}
  {α β : SquareMatrix D.n ℚ} {T : LocalChart4 e} (κ : X.KeyAssumptions e)
include κ

theorem over_comp (ha : a ∈ e.𝒜 L) (l : 3 ∣ L) {η g θ h} (o : Over c a η g α) (o' : Over a b θ h β) :
    Over c b (η.comp θ) (GeneralLinearGroup.map η h * g) (β * α) := by
  obtain ⟨φ, u⟩ := Witness.exists_frobeniusLift e ha
  rw [normProduct.Over, show (GeneralLinearGroup.map η h * g).1 = h.1.map η * g.1 from rfl]
  refine ⟨fun i => ?_, (X.lowerTriangular_iff e.toTaggedSlotIndex).2 (isWeightTriangular_mul (isWeightTriangular_map (X.over_lowerTriangular o') η) (X.over_lowerTriangular o)), fun x => (one_smul _ _).trans
    (e.hH.2.1 ▸ (bounded_mul4 (map_ringHom2 (X.over_automorphism o') η) (X.over_automorphism o)).1.2 x), fun x y E h => ?_⟩
  · have := PureShimura2.IsPrimrecBoundedIndex.connection_trans (X.over_derivation_compat o (.id _) φ i) (gaugeRelation_of_over (Witness.selectedChart_withinBounds e ha u) o' ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ η φ (.id _) (c.d i))
    rw [← e.hH.2.1, ← X.sum_smul_eq (a := c) i]
    exact this
  · obtain ⟨F, F', u, u', v⟩ := o.2.2.2 x y E h
    obtain ⟨F'', w, w'⟩ := X.on_over_transport κ.monic_relation_bound l o' u'
    rw [Nat.cast_one, one_smul] at v
    refine ⟨F, F'', u, rational_action_mul β α y ▸ w, ?_⟩
    rw [Nat.cast_one, one_smul, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, w', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
    exact congrArg (· * F) (Matrix.map_mul (f := e.w.V.subtype.comp x)).symm
theorem cast_val_of_dvd {M N : ℕ} {b : LevelStructure2 e (3 * M)} (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 _) (hCoprime19 : M.Coprime p) (cd : d.Coprime p) (h : IsBoundedIsogeny D D d β)
    (cN : N.Coprime p) (l : L ∣ 3 * N) (l' : M * d ^ 2 ∣ N) {ξ baseHom2 y E E'} (o : a.On2 (e.ι.comp ξ) y E) (o' : b.On2 baseHom2 (translateWitt β y) E') :
    ∃ c ∈ e.𝒜 (3 * N), ∃ η g η' g', ∃ ζ : c.R →+* e.W, ∃ E₁, Over c a η g 1 ∧ Over c b η' g' β ∧ ζ.comp η = ξ ∧
      (e.ι.comp ζ).comp η' = baseHom2 ∧ c.On2 (e.ι.comp ζ) y E₁ := by
  obtain ⟨b₁, m₁, x₁, η₁, g₁, ⟨_, u₁⟩, rfl, o₁⟩ := e.approxData.exists_lift_over M d β y b hb baseHom2 E' hCoprime19 cd h (X.family_mem o) o'
  obtain ⟨b₂, m₂, x₂, η₂, g₂, ⟨_, hUpper⟩, rfl, o₂⟩ := e.approxData.up _ N (mul_assoc 3 M _ ▸ mul_dvd_mul_left 3 l') cN b₁ m₁ _ y _ u₁
  obtain ⟨a₂, m₃, x₃, η₃, g₃, ⟨_, u₃⟩, t, hUpRel⟩ := e.approxData.up _ N l cN a ha _ y _ o
  obtain ⟨c, m, η, η', g, g', ζ, v, v', rfl, rfl, E₁, u⟩ := e.approxData.meet _ a₂ m₃ b₂ m₂ _ _ y _ _ u₃ hUpper
  have v := over_comp κ m₃ (dvd_mul_right _ _) v hUpRel
  have v' := over_comp κ m₂ (dvd_mul_right _ _) v' (over_comp κ m₁ ((dvd_mul_right _ _).mul_right _) o₂ o₁)
  simp only [mul_one] at v v'
  obtain ⟨ζ, rfl⟩ := κ.exists_factor_of_comp m ha v t
  exact ⟨c, m, _, _, _, _, ζ, E₁, v, v', RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun t f), rfl, u⟩
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
theorem etale_of_over : isEtaleModP p η := etaleModP_of_det_isUnit ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ a.intervalProjection2 ⟨b.eq_one_of_pow_eq_one_of_reduction, b.torsion_bound_of_projection_inputs⟩ b.intervalProjection2 a.dt (κ.base_scale_input ha hb o)
theorem etale_coord_comp (e3 : ChartDerivationBasis) {x : a.R →+* T.S} {f : _ → a.R} (t : ∀ i, x (f i) = T.t i) : isEtaleModP p (eval₂Hom T.j fun i => x (η (b.t i))) := by
  obtain ⟨-, δ, d1, -, d3⟩ := e3 p _ _ T (exists_rat_point_near κ.output _)
  have k : ∀ f : Fin e.s.m → a.R, (of fun i l => δ i (x (f l))) = (of fun i l => δ i (x (a.t l))) * x.mapMatrix (of fun j l => a.d j (f l)) :=
    fun f => Matrix.ext fun i l => (vanishing_of_lattice_translates ha T.pad.2.toIsHausdorff x _ _).trans (by simp [Matrix.mul_apply])
  refine d3 _ ?_
  rw [k, det_mul, ← x.map_det]
  exact (isUnit_det_of_right_inverse ((k f).symm.trans (Matrix.ext fun i l => (congrArg _ (t l)).trans ((d1 i).2 l)))).mul
    ((κ.base_scale_input ha hb o).map x)
omit κ ha hb o

theorem span_bounded_elements_eq_top (output : boundedFiberWitnesses) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) : ModPSpanWitness := (codeBit_closed output).mono fun {D _ p _} e κ M hCoprime19 a ha M' cM' b hb => by
  have w := exists_rat_point_near output e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨etale_of_over κ ha hb o, (map_ringHom2 (X.over_automorphism o) x).1, isWeightTriangular_map (X.over_lowerTriangular o) x,
    (Witness.exists_frobeniusLift e ha).elim fun _ l => gaugeRelation_of_over (Witness.selectedChart_withinBounds e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.lifted_frames_pullback_intertwined ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb hPairAux u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.on_over_transport κ.monic_relation_bound (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (hCoprime19.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := cast_val_of_dvd κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, hPoint, q⟩ := standardProductBasis (W := e.W) quarterMin w.1 ⟨b.eq_one_of_pow_eq_one_of_reduction, b.torsion_bound_of_projection_inputs⟩ b.intervalProjection2
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := quarterMin p _ _ U.S η w.1 ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ (etale_of_over κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := quarterMin p _ _ B₁ π₀ w.1 V.pad ((e3 p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (hPoint i)).symm.trans (hPairAux.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, hMapAux, rfl⟩ := composeLeft (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.comp_j_eq w₃).symm.trans s, o, o', hm, hMapAux, ?_, ?_, etale_coord_comp κ m m X.over_refl e3 t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert etale_coord_comp κ m hb o' e3 t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (hPairAux.1 i))).symm

end PureShimura2.FrobeniusChartsAndTransfer.N
