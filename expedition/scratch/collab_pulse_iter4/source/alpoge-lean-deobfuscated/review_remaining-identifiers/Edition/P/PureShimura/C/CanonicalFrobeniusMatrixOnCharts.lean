/- Reading edition
Constructs a canonical Frobenius matrix for each lift of Frobenius on a chart, proves
uniqueness and compatibility under change of lift and chart morphisms, and derives the
semilinear Frobenius relation at points.
-/

import P.PureShimura.A.AdmissibleChartDataAndInvariance

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HeightCountStatement.N
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.LatticeModel.A PureShimura2.LatticeModel.Witness
open normProduct (Place2 GaussianRayAgreement IsBoundedIsogeny translateWitt ratMatrixToComplex Over RestrictsAlong)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : HasLocalProductExpansion C p} {M M' d d' : ℕ} {a : GaussianRayAgreement e.v C e.s M} {b : GaussianRayAgreement e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : SquareMatrix D.n ℚ} {x : a.R →+* e.v.V} {k : SquareMatrix e.s.N e.v.V} {y : Vec2 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ φ' : a.R →+* a.R} {G G' : SquareMatrix e.s.N a.R} {ψ : b.R →+* b.R} {Γ : SquareMatrix e.s.N b.R}

variable (a) in
abbrev WeightControlled {A : Type} [CommRing A] (x x' : a.R →+* A) (Y : SquareMatrix e.s.N A) : Prop := IsPrimrecBoundedIndex e.H (selectCoordinateBlock a (.id _) 0) (.span {(p : A)}) x x' Y
variable (a φ G) in
def FrobeniusCompatible (x : a.R →+* e.v.V) (k : SquareMatrix e.s.N e.v.V) : Prop := ∃ Y, WeightControlled a (e.σ'.comp x) (x.comp φ) Y ∧ G.map x * k = Y * (k.map e.σ' * e.G₀)
variable (a φ G) in
def IsFrobeniusMatrix : Prop := (selectCoordinateBlock a φ G).withinBounds p e.H e.μ ⊤ ∧ ∃ h, ¬ (p : a.R) ∣ h ∧ ∀ x k, PolynomialAction a x k → IsUnit (x h) → FrobeniusCompatible a φ G x k
include e in
theorem posDef_succ_smul_sub_of_form_le {A : Type} [CommRing A] (h : TorsionApproximation p A) : isChartPlace p (.span {(p : A)}) p := dividedPowerCond_span_prime e.K.hp.1 e.K.hp.2 h
theorem prime_condition_of_descent : TorsionApproximation p a.R := ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩
theorem lifts_congr_mod_p (l : Lift p φ) (l' : Lift p φ') : AsympMonotone (.span {(p : a.R)}) φ φ' := fun r =>
  sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (l' r) (l r)
theorem not_isUnit_sub_frobenius (l : Lift p φ) {x' : a.R →+* e.v.V} (h : AsympMonotone (.span {(p : e.v.V)}) (x.comp φ) x') (f) : ¬ IsUnit (x' f - e.σ'.comp x f) := by
  have q : Ideal.span {(p : e.v.V)} ≤ IsLocalRing.maximalIdeal _ := (Ideal.span_singleton_le_iff_mem _).2 hNormLeR
  have t : e.σ' (x f) - x f ^ p ∈ IsLocalRing.maximalIdeal _ := nu2.2 (by
    simpa [e.hTransfer5.2] using e.hTransfer5.1 _ (x f).2)
  have := sub_mem (add_mem (q (h f)) (q (map_span_p_le x (Ideal.mem_map_of_mem x (l f))))) t
  rwa [map_sub, map_pow, RingHom.comp_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
section
variable (m : a ∈ e.𝒜 M)
include m
theorem existsUnique_weightControlled {A : Type} [CommRing A] (c : TorsionApproximation p A) {x x' : a.R →+* A} (h : AsympMonotone (.span {(p : A)}) x x') : ∃! Y, WeightControlled a x x' Y :=
  (withinBounds_zero m).exists_unique_transport Fact.out (posDef_succ_smul_sub_of_form_le (e := e) c) h
theorem matrix_eq_of_map_eq {X} (h : Lower2 p X) (q : ∀ x ∈ X, G.map x = G'.map (x : a.R →+* e.v.V)) : G = G' :=
  Matrix.ext fun i j => h.eq e.pad.1 hNormLeR prime_condition_of_descent fun x u => congrFun₂ (q x u) i j
theorem FrobeniusCompatible.lift (h : FrobeniusCompatible a φ G x k) {Y} (t : WeightControlled a φ φ' Y) : FrobeniusCompatible a φ' (Y * G) x k := by
  obtain ⟨Z, z, q⟩ := h
  have t' := map24 x t (map_span_p_le x)
  exact ⟨_, (withinBounds_zero m).transport_trans Fact.out (posDef_succ_smul_sub_of_form_le (e := e) e.pad) z.1 z t'.1 t', by rw [Matrix.map_mul, mul_assoc, q, mul_assoc]⟩
theorem IsFrobeniusMatrix.lift (h : IsFrobeniusMatrix a φ G) (l : Lift p φ') {Y} (t : WeightControlled a φ φ' Y) : IsFrobeniusMatrix a φ' (Y * G) :=
  have f := (use IsPrimrecBoundedIndex.parameterFiber e.lt.1 _ _ _ h.1 _ φ' (.id _) prime_condition_of_descent l).2 (Y * G) ⟨Y, transport_replace_frobenius_data t _ _, rfl⟩
  ⟨selectCoordinateBlock_withinBounds m l f.1 fun _ => f.2.1 _, h.2.imp fun _ u => ⟨u.1, fun x k o c => (u.2 x k o c).lift m t⟩⟩
theorem IsFrobeniusMatrix.model_hom_ext_of_projection (h : IsFrobeniusMatrix a φ G) (h' : IsFrobeniusMatrix a φ G') : G = G' := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine matrix_eq_of_map_eq m (((den m).compare_of_coordinate_dependence (paired_common_condition_proof m) n).compare_of_coordinate_dependence (paired_common_condition_proof m) n') fun x ⟨⟨⟨k, o⟩, c⟩, c'⟩ => ?_
  obtain ⟨Y, t, q⟩ := u x k o c
  obtain ⟨Y', t', q'⟩ := u' x k o c'
  exact (o.isAut_unipotent_real m).1.1.1.mul_right_cancel (q.trans ((existsUnique_weightControlled m e.pad t.1).unique t t' ▸ q'.symm))
variable (m' : b ∈ e.𝒜 M') (o : Over a b η g α)
include m' o
theorem morphism_lift_properties : (∀ r, (p : a.R) ∣ η r → (p : b.R) ∣ r) ∧ (∀ ψ, Lift p ψ → ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ) ∧
    ∀ x x' : a.R →+* e.v.V, (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x :=
  have h := (use e.mor e.lt.2.1 _ _ _ _ _ η (withinBounds_zero m') hsCompat (hFlatRep m') _ (withinBounds_zero m) hsCompat (hFlatRep m) (realSquareMatrix o).1 (realSquareMatrix o).2.1 (realSquareMatrix o).2.2).2
  ⟨h.1, h.2.1, fun x x' => h.2.2 _ x x' e.pad.2.toIsHausdorff⟩
variable (c : φ.comp η = η.comp ψ)
include c
theorem degree_blockSum_ge (h : AsympMonotone (.span {(p : e.v.V)}) (e.σ'.comp x) (x.comp φ)) : ∃ Y Y', (FrobeniusCompatible a φ G x k ↔ G.map x * k = Y) ∧
    (FrobeniusCompatible b ψ Γ (x.comp η) (g.1.map x * k) ↔ (Γ.map η * g.1).map x * k = Y') ∧ Y' = (g.1.map φ).map x * Y := by
  obtain ⟨Y, t, u⟩ := existsUnique_weightControlled m e.pad h
  have q : (x.comp φ).comp η = (x.comp η).comp ψ := congrArg x.comp c
  obtain ⟨Y', t', u'⟩ := existsUnique_weightControlled m' e.pad (x := e.σ'.comp (x.comp η)) (x' := (x.comp η).comp ψ) (q ▸ fun f => h (η f))
  have n := (withinBounds_zero m).transport_comm_gauge Fact.out (posDef_succ_smul_sub_of_form_le (e := e) e.pad) h t (withinBounds_zero m') (realSquareMatrix o).2.2 (q ▸ t')
  have z : Γ.map (x.comp η) * (g.1.map x * k) = (Γ.map η * g.1).map x * k := by rw [Matrix.map_mul, mul_assoc]; rfl
  refine ⟨_, _, ⟨fun ⟨_, s, w⟩ => u _ s ▸ w, fun w => ⟨Y, t, w⟩⟩, ⟨fun ⟨_, s, w⟩ => z ▸ u' _ s ▸ w, fun w => ⟨Y', t', z ▸ w⟩⟩, ?_⟩
  rw [Matrix.map_mul, mul_assoc, ← mul_assoc Y', ← mul_assoc _ Y]
  exact congrArg (· * _) n
theorem FrobeniusCompatible.comp_of_intertwine (n : Γ.map η * g.1 = g.1.map φ * G) (h : FrobeniusCompatible a φ G x k) : FrobeniusCompatible b ψ Γ (x.comp η) (g.1.map x * k) := by
  obtain ⟨Y, _, s, t, rfl⟩ := degree_blockSum_ge m m' o c (G := G) (k := k) (Γ := Γ) h.choose_spec.1.1
  rw [t, n, Matrix.map_mul, mul_assoc, s.1 h]
theorem FrobeniusCompatible.up (u : (selectCoordinateBlock a φ G).withinBounds p e.H e.μ ⊤) (u' : (selectCoordinateBlock b ψ Γ).withinBounds p e.H e.μ ⊤) (n : Γ.map η * g.1 = g.1.map φ * G)
    (h : FrobeniusCompatible b ψ Γ (x.comp η) (g.1.map x * k)) : FrobeniusCompatible a φ G x k := by
  obtain ⟨x', w, q⟩ := e.K.main_bound_of_auxiliary_inputs u (posDef_succ_smul_sub_of_form_le (e := e) e.pad) u' (realSquareMatrix o).1 (realSquareMatrix o).2.1 (realSquareMatrix o).2.2 (x.comp φ) (e.σ'.comp (x.comp η))
    ((congrArg x.comp c : (x.comp φ).comp η = (x.comp η).comp ψ) ▸ congMod_symm h.choose_spec.1.1)
  obtain rfl := (morphism_lift_properties m m' o).2.2 _ _ (not_isUnit_sub_frobenius u.pad.2 w) q
  obtain ⟨Y, _, s, t, rfl⟩ := degree_blockSum_ge m m' o c (G := G) (k := k) (Γ := Γ) (congMod_symm w)
  rw [t, n, Matrix.map_mul, mul_assoc] at h
  exact s.2 ((map_ringHom2 (map_ringHom2 (realSquareMatrix o).1 φ) x).1.1.mul_left_cancel h)
theorem IsFrobeniusMatrix.exists_aux_bound_of_ack_estimates (w : d.Coprime p) (v : IsBoundedIsogeny D D d α) (h : IsFrobeniusMatrix a φ G) (h' : IsFrobeniusMatrix b ψ Γ) : Γ.map η * g.1 = g.1.map φ * G := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine matrix_eq_of_map_eq m (((den m).compare_of_coordinate_dependence (paired_common_condition_proof m) n).compare_of_coordinate_dependence (paired_common_condition_proof m) (mt ((morphism_lift_properties m m' o).1 r') n')) fun x ⟨⟨⟨k, z⟩, i⟩, i'⟩ => ?_
  obtain ⟨Y, _, s, t, rfl⟩ := degree_blockSum_ge m m' o c (G := G) (k := k) (Γ := Γ) (u x k z i).choose_spec.1.1
  refine (z.isAut_unipotent_real m).1.1.1.mul_right_cancel ((t.1 (u' _ _ (z.map m m' w v o) i')).trans ?_)
  rw [Matrix.map_mul, mul_assoc, s.1 (u x k z i)]
omit o c m m' in
theorem map_mul_one_eq_iff : Γ.map η * (1 : GL _ a.R).1 = (1 : GL _ a.R).1.map φ * G ↔ Γ.map η = G := by
  rw [Units.val_one, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
omit o in
theorem IsFrobeniusMatrix.pull (s : RestrictsAlong a b η) (l : Lift p φ) (h : IsFrobeniusMatrix b ψ Γ) : IsFrobeniusMatrix a φ (Γ.map η) := by
  have f := (use IsPrimrecBoundedIndex.parameterFiber e.lt.1 _ _ _ h.1 _ φ η prime_condition_of_descent l).2 _ ((use e.can e.lt.2.2 _ _ _ h.1 _).2.1 φ η c.symm)
  have u : (selectCoordinateBlock a φ (Γ.map η)).withinBounds p e.H e.μ ⊤ := selectCoordinateBlock_withinBounds m l f.1 fun i => by
    simpa only [isGaugeCompatible, selectCoordinateBlock, RingHom.comp_apply, RingHom.id_apply, fun j => (s.1 j).1, fun j => (s.1 j).2] using f.2.1 (a.d i)
  obtain ⟨u', r, n, t⟩ := h
  exact ⟨u, η r, mt ((morphism_lift_properties m m' s.2).1 r) n, fun x k z i =>
    (t _ _ (z.map m m' (Nat.coprime_one_left p) absoluteHeight_self s.2) i).up m m' s.2 c u u' (map_mul_one_eq_iff.2 rfl)⟩
end

variable (a φ) in
def constrainedValue : SquareMatrix e.s.N a.R := Classical.epsilon (IsFrobeniusMatrix a φ)
theorem lift_of_ringEquiv_conj (ι : b.R ≃+* a.R) (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) : Lift p ψ := fun f => by
  have := map_span_p_le ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l (ι f)))
  rw [← h] at this
  simpa using this
theorem exists_conj_ringHom (ι : b.R ≃+* a.R) (φ : a.R →+* a.R) : ∃ ψ : b.R →+* b.R, ∀ f, ι (ψ f) = φ (ι f) :=
  ⟨ι.symm.toRingHom.comp (φ.comp ι.toRingHom), fun _ => ι.apply_symm_apply _⟩
variable (e) in
def ExponentVector : Prop := ∀ a ∈ e.𝒜 3, ∀ φ, Lift p φ → ∃ G, IsFrobeniusMatrix a φ G
variable (ex : ExponentVector e) (m : a ∈ e.𝒜 M)
include ex m
theorem of_lift (l : Lift p φ) : IsFrobeniusMatrix a φ (constrainedValue a φ) := by
  obtain ⟨-, b, m', j, s⟩ := e.F.level2 M a m
  obtain ⟨ψ, h⟩ := exists_conj_ringHom j φ
  obtain ⟨Γ, u⟩ := ex b m' ψ (lift_of_ringEquiv_conj j l h)
  exact Classical.epsilon_spec ⟨_, u.pull m m' (RingHom.ext fun f => (h f).symm) s l⟩
theorem exists_weightControlled_change_of_lift (l : Lift p φ) (l' : Lift p φ') : ∃ Y, WeightControlled a φ φ' Y ∧ constrainedValue a φ' = Y * constrainedValue a φ :=
  (existsUnique_weightControlled m prime_condition_of_descent (lifts_congr_mod_p l l')).exists.imp fun _ t => ⟨t, (of_lift ex m l').model_hom_ext_of_projection m ((of_lift ex m l).lift m l' t)⟩
theorem exists_aux_bound_of_ack_estimates (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : IsBoundedIsogeny D D d α) (o : Over a b η g α) (l : Lift p ψ) :
    ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ ∧ (constrainedValue b ψ).map η * g.1 = g.1.map φ * constrainedValue a φ :=
  ((morphism_lift_properties m m' o).2.1 ψ l).imp fun _ h => ⟨h.1, h.2, (of_lift ex m h.1).exists_aux_bound_of_ack_estimates m m' o h.2 w v (of_lift ex m' l)⟩
omit ex in
theorem exists_frobenius_lift : ∃ φ : a.R →+* a.R, Lift p φ := (e.norm2 p _ _ _ Fact.out (hFlatRep m)).2.2.2.2.1
theorem FrobeniusCompatible.allFunctions (l : Lift p φ) (l' : Lift p φ') (h : FrobeniusCompatible a φ (constrainedValue a φ) x k) : FrobeniusCompatible a φ' (constrainedValue a φ') x k :=
  let ⟨_, t, q⟩ := exists_weightControlled_change_of_lift ex m l l'; q ▸ h.lift m t
theorem PolynomialAction.frobeniusCompatible (h : PolynomialAction a x k) (l : Lift p φ) : FrobeniusCompatible a φ (constrainedValue a φ) x k := by
  have i : IsMorphismInvariant e fun a x k => ∀ φ, Lift p φ → FrobeniusCompatible a φ (constrainedValue a φ) x k := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun t ψ l => let ⟨φ, l', c, n⟩ := exists_aux_bound_of_ack_estimates ex m m' w v o l; (t φ l').comp_of_intertwine m m' o c n, fun t φ' l' =>
      let ⟨ψ, l⟩ := exists_frobenius_lift m'; let ⟨_, l'', c, n⟩ := exists_aux_bound_of_ack_estimates ex m m' w v o l
      ((t ψ l).up m m' o c (of_lift ex m l'').1 (of_lift ex m' l).1 n).allFunctions ex m l'' l'⟩
  obtain ⟨-, r, n, u⟩ := of_lift ex m l
  obtain ⟨x', ⟨k', o⟩, c⟩ := den m r n
  exact (iff_base_of_invariant i m h).2 ((iff_base_of_invariant i m o).1 fun _ l' => (u _ _ o c).allFunctions ex m l l') φ l
theorem frobenius_comp_and_matrix_eq (f₀ : isWeightTriangular e.H e.μ e.G₀ ∧ IsRegular e.G₀.det) (l : Lift p φ) (f : isWeightTriangular e.H e.μ (constrainedValue a φ)) (h : PolynomialAction a x k) :
    x.comp φ = e.σ'.comp x ∧ (constrainedValue a φ).map x * k = k.map e.σ' * e.G₀ := by
  obtain ⟨Y, t, q⟩ := h.frobeniusCompatible ex m l
  have u := h.isAut_unipotent_real m
  have o := (of_lift ex m l).1
  have := e.K.torsion_card_eq_of_base_change o (posDef_succ_smul_sub_of_form_le (e := e) e.pad) t.1 (transport_replace_frobenius_data t _ _) (weightLowerTriangular_of_mul_right (isWeightTriangular_mul (isWeightTriangular_map u.2 _) f₀.1)
    (det_mul _ e.G₀ ▸ (bounded_det2 (map_ringHom2 u.1 e.σ')).isRegular.mul f₀.2) (q ▸ isWeightTriangular_mul (isWeightTriangular_map f x) u.2))
  rw [← this] at t
  rw [(existsUnique_weightControlled m e.pad t.1).unique t (transport_replace_frobenius_data (e.K.one2 o (posDef_succ_smul_sub_of_form_le (e := e) e.pad) _) _ _), one_mul] at q
  exact ⟨this.symm, q⟩
omit ex m in
theorem isUnit_iff_of_dvd_sub_unit_mul {z w : a.R} {u : a.Rˣ} (h : (p : a.R) ∣ z - u * w) : IsUnit (x z) ↔ IsUnit (x w) := by
  obtain ⟨t, q⟩ := h
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← IsUnit.mul_iff.trans (and_iff_right (u.isUnit.map x)),
    ← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_mul, eq_add_of_sub_eq q, map_add, map_add, map_mul x, map_mul, map_natCast x,
    (IsLocalRing.residue_eq_zero_iff _).2 (hNormLeR (e := e)), zero_mul, zero_add]
theorem isUnit_det_iff_of_over (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : IsBoundedIsogeny D D d α) (o : Over a b η g α) (l : Lift p φ) (l' : Lift p ψ) :
    IsUnit (x (weightOneMinor e.H e.μ (constrainedValue a φ))) ↔ IsUnit (x (η (weightOneMinor e.H e.μ (constrainedValue b ψ)))) := by
  obtain ⟨φ', l₁, c, n⟩ := exists_aux_bound_of_ack_estimates ex m m' w v o l'
  obtain ⟨Y, t, q⟩ := exists_weightControlled_change_of_lift ex m l₁ l
  have c1 := use e.can e.lt.2.2 _ _ _ (of_lift ex m' l').1 a.R
  obtain ⟨-, _, u⟩ := c1.2.2.1 φ' η _ _ _ prime_condition_of_descent l₁ (c1.2.1 φ' η c.symm) (of_lift ex m l₁).1.wn (realSquareMatrix o).1 (realSquareMatrix o).2.1 n
  obtain ⟨-, _, u'⟩ := (use e.can e.lt.2.2 _ _ _ (of_lift ex m l₁).1 a.R).2.2.1 φ (.id _) _ _ 1 prime_condition_of_descent l ⟨Y, transport_replace_frobenius_data t _ _, q⟩
    (of_lift ex m l).1.wn isLatticeAutomorphism_one isWeightTriangular_one (by rw [Intertwining2, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]; rfl)
  exact (isUnit_iff_of_dvd_sub_unit_mul u').trans (isUnit_iff_of_dvd_sub_unit_mul u)
omit ex m in
theorem det_weight_two_submatrix_eq : (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det = weightOneMinor e.H e.μ G :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    change _ = 2 ↔ _
    omega) (G.submatrix (fun i : {i // e.H.wt i ⬝ᵥ e.μ = 1} => i.1) fun i => i.1)
theorem comp_zero_vec (l : Lift p φ) : normProduct.constrainedValue a φ (constrainedValue a φ) := by
  have o := (of_lift ex m l).1
  obtain ⟨g, u, q⟩ := o.wn
  replace q : constrainedValue a φ = _ := q
  refine ⟨fun i => (e.hH.2.1 ▸ o.flat i :), fun z => ?_, u.1.1.unit, diagonal_prime_pow_eq (e := e) a.R ▸ q⟩
  rw [q, ← e.hH.2.1, mul_assoc, u.1.2, ← mul_assoc, ← smul_mul_assoc,
    (e.K.hRelation3 _ _ a.torsion_bound_of_projection_inputs (Ideal.mem_span_singleton_self _)).shift_mul_ad_eq_ad_mul_shift, mulVec_mulVec, mul_assoc]
theorem binomialMatrix (l : Lift p φ) (l' : Lift p φ') (q : (Fin e.s.m → ℕ) → a.R)
    (h : ∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) (k : ℕ) : ∀ᶠ n in Filter.atTop,
      ∃ Q : SquareMatrix e.s.N a.R, constrainedValue a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (normProduct.jets a (normProduct.generated_app I)).map φ) * constrainedValue a φ =
        p ^ k • Q := by
  obtain ⟨Y, ⟨-, q', h', t⟩, w⟩ := exists_weightControlled_change_of_lift ex m l l'
  obtain rfl : q = q' := funext fun I => (IsPrimrecBoundedIndex.orbitPoint Fact.out (posDef_succ_smul_sub_of_form_le (e := e) prime_condition_of_descent)).nsmul_cancel
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _) ((h I).trans (h' I).symm)
  have j : jets e.H (selectCoordinateBlock a (.id _) 0) = normProduct.jets a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [jets, ih, e.hH.2.1]; rfl
  refine (t k).mono fun n s => ?_
  simp only [j, FiniteGrowthAlgebra.EntrywiseCongrMod, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at s
  choose Z z using s
  refine ⟨of Z * constrainedValue a φ, ?_⟩
  rw [w, ← sub_mul, ← smul_mul_assoc]
  exact congrArg (· * _) (Matrix.ext fun i j => (z i j).trans (by simp))
theorem evaluation_eq_and_mem_of_height_bounds (l : Lift p φ) (o : a.On2 x y E) (h : IsUnit (x (weightOneMinor e.H e.μ (constrainedValue a φ)))) : ∃ b ∈ e.𝒜 M, ∃ η c x' φ',
    Over b a η c 1 ∧ (∃ E', b.On2 x' y E') ∧ RingHom.comp x' η = x ∧ Lift p φ' ∧ normProduct.isWeightTriangular (constrainedValue b φ') := by
  obtain ⟨b, m', η, s⟩ := e.F.loc M a m _ fun u => hNormLeR (isUnit_of_dvd_unit (map_natCast x p ▸ map_dvd x u) h)
  obtain ⟨x', rfl, -⟩ := s.2.2.2.2.2 _ x e.pad.2 h
  obtain ⟨ψ, l', -, n⟩ := exists_aux_bound_of_ack_estimates ex m' m (Nat.coprime_one_left p) absoluteHeight_self s.1.2 l
  obtain ⟨ψ', ⟨l₁, _, ⟨Y, t, rfl⟩, f⟩, -⟩ := (use e.can e.lt.2.2 _ _ _ (of_lift ex m' l').1 a.R).2.2.2.2 (by
    have := s.2.1
    rw [weightOneMinor, RingHom.map_det] at this
    exact show IsUnit (weightOneMinor e.H e.μ (constrainedValue b ψ)) from map_mul_one_eq_iff.1 n ▸ this)
  exact ⟨b, m', η, 1, x', ψ', s.1.2, ⟨E, s.2.2.2.2.1 _ _ _ o⟩, rfl, l₁,
    isWeightTriangular_iff2.2 (((of_lift ex m' l').lift m' l₁ (transport_replace_frobenius_data t _ _)).model_hom_ext_of_projection m' (of_lift ex m' l₁) ▸ f)⟩
theorem first_joint_of_inputs {b : GaussianRayAgreement e.v C e.s M} {c : GaussianRayAgreement e.v C e.s 3} (m' : b ∈ e.𝒜 M) (m'' : c ∈ e.𝒜 3) (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R)
    (s : RestrictsAlong b c j.toRingHom) (s' : RestrictsAlong a c (j.trans ι).toRingHom) {ψ} (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) :
    (constrainedValue b ψ).map ι = constrainedValue a φ := by
  obtain ⟨χ, u⟩ := exists_conj_ringHom j ψ
  have l' := lift_of_ringEquiv_conj ι l h
  have t := of_lift ex m'' (lift_of_ringEquiv_conj j l' u)
  rw [(of_lift ex m' l').model_hom_ext_of_projection m' (t.pull m' m'' (RingHom.ext fun f => (u f).symm) s l'),
    (of_lift ex m l).model_hom_ext_of_projection m (t.pull m m'' (RingHom.ext fun f => ((congrArg ι (u f)).trans (h _)).symm) s' l)]
  rfl

end PureShimura2.HeightCountStatement.N
