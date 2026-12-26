/- Reading edition
Develops weighted polynomial scaling, algebraic projective coordinate subgroups, and
irreducibility of the complex torus image to construct an abelian variety over a subfield
with projective coordinate cover and complex uniformization.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.M.MultihomogeneousLawGaloisDescent
import P.AdditionalResults.C.ComplexTorusEmbeddingProperties
import P.AdditionalResults.P.ProjectiveModelFromConeIdeal
import P.AdditionalResults.A.AbelianVarietyFromGaloisPoints
import P.AdditionalResults.R.RingPointAdditionRelationLift
import P.AdditionalResults.L.LocalProjectiveSubtractionCoordinates
import P.AdditionalResults.M.MultihomogeneousPolynomialEval
import P.AdditionalResults.A.AutomorphismsExtendingFromAlgebraicNumbers

namespace Torsion5

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AbelianVarietyArithmetic Hypotheses
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : AlgNumbers →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : ComplexSubfield}
section
variable {A R σ M : Type} [CommRing A] [CommRing R] [AddCommMonoid M]

theorem eval2_weighted_homogeneous_mul (g : A →+* R) (χ : Multiplicative M →* R) {w : σ → M} {p : MvPolynomial σ A}
    {d : M} (hp : IsWeightedHomogeneous w p d) (v : σ → R) :
    eval₂ g (fun s => χ (.ofAdd (w s)) * v s) p = χ (.ofAdd d) * eval₂ g v p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

theorem eval2_homogeneous_smul (g : A →+* R) {p : MvPolynomial σ A} {d : ℕ} (hp : p.IsHomogeneous d) (c : R)
    (v : σ → R) : eval₂ g (c • v) p = c ^ d * eval₂ g v p := by
  have := eval2_weighted_homogeneous_mul g (powersHom R c) hp v
  simp only [Pi.one_apply, powersHom_apply, toAdd_ofAdd, pow_one] at this
  exact this

theorem eval2_triple_smul_eq_zero (g : A →+* R) {p : MvPolynomial (Σ _ : Fin 3, σ) A} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, σ => Finsupp.single s.1 1) p d)
    (c : Fin 3 → R) (v : Fin 3 → σ → R) (h : eval₂ g (fun s => v s.1 s.2) p = 0) :
    eval₂ g (fun s => (c s.1 • v s.1) s.2) p = 0 := by
  let χ : Multiplicative (Fin 3 →₀ ℕ) →* R :=
    { toFun := fun a => ∏ j, c j ^ a.toAdd j
      map_one' := by simp
      map_mul' := fun a b => by simp [pow_add, Finset.prod_mul_distrib] }
  have := eval2_weighted_homogeneous_mul g χ hp fun s => v s.1 s.2
  rw [h, mul_zero] at this
  rw [← this]
  congr 1
  ext s
  simp [χ, Finsupp.single_apply, pow_ite]

theorem is_weighted_homogeneous_rename {τ N : Type} [AddCommMonoid N] (φ : M →+ N) {w : σ → M} {w' : τ → N}
    {k : σ → τ} (hk : ∀ s, w' (k s) = φ (w s)) {p : MvPolynomial σ A} {d : M}
    (hp : IsWeightedHomogeneous w p d) : IsWeightedHomogeneous w' (rename k p) (φ d) := by
  intro m hm
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero k p m hm
  rw [← hp hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul ..), map_finsuppSum]
  simp only [hk, map_nsmul]

theorem differentiable_eval2 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (g : A →+* ℂ)
    {v : X → σ → ℂ} (h : ∀ s, Differentiable ℂ fun x => v x s) (p : MvPolynomial σ A) :
    Differentiable ℂ fun x => eval₂ g (v x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p s hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (h s)

end

theorem eval2_map_eq_map_eval {σ : Type} (y : σ → AlgNumbers) (p : MvPolynomial σ AlgNumbers) :
    eval₂ e (fun s => e (y s)) p = e (eval y p) := by
  rw [← eval₂_id, eval₂_comp_left, RingHom.comp_id]
  rfl

theorem exists_alg_smul_of_complex_smul {σ : Type} {y y' : σ → AlgNumbers} {c : ℂ} (h0 : y' ≠ 0)
    (h : (fun i => e (y i)) = c • fun i => e (y' i)) : ∃ c' : AlgNumbers, y = c' • y' := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  refine ⟨y j / y' j, funext fun i => e.injective ?_⟩
  have a := congrFun h i
  have b := congrFun h j
  have : e (y' j) ≠ 0 := (map_ne_zero e).2 hj
  simp only [Pi.smul_apply, smul_eq_mul] at a b ⊢
  rw [map_mul, map_div₀, a, b, mul_div_cancel_right₀ _ this]

variable (e f) in
def HasAlgCoords (z : E) (y : ι → AlgNumbers) : Prop := ∃ c : ℂ, c ≠ 0 ∧ f z = c • fun i => e (y i)

section
variable (h : ThetaCoordinateProperties e Λ f) {z w : E} {y y' : ι → AlgNumbers}
include h
omit [FiniteDimensional ℂ E]

theorem has_alg_coords_of_eq_smul {c : ℂ} (k : f z = c • fun i => e (y i)) : HasAlgCoords e f z y :=
  ⟨c, fun c0 => h.ne z (by rw [k, c0, zero_smul]), k⟩

theorem alg_coords_ne_zero (k : HasAlgCoords e f z y) : y ≠ 0 := by
  rintro rfl
  obtain ⟨c, -, k⟩ := k
  exact h.ne z (k.trans (funext fun i => by simp))

theorem quotient_eq_of_alg_coords_smul (k : HasAlgCoords e f z y) (k' : HasAlgCoords e f w y') {a : AlgNumbers} (ha : y = a • y') :
    (z : E ⧸ Λ) = w := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨c', c0, k'⟩ := k'
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj z w).1 ⟨c * e a / c', ?_⟩)
  rw [k, k', ha]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  field_simp

theorem has_alg_coords_of_quotient_eq (k : HasAlgCoords e f z y) (k' : (w : E ⧸ Λ) = z) : HasAlgCoords e f w y := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨a, ha⟩ := (h.inj w z).2 (QuotientAddGroup.eq_iff_sub_mem.1 k')
  exact has_alg_coords_of_eq_smul h (by rw [ha, k, smul_smul])

omit h [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] in
theorem exists_alg_smul_of_has_alg_coords (k : HasAlgCoords e f z y) (k' : HasAlgCoords e f z y') (h0 : y' ≠ 0) : ∃ a : AlgNumbers, y = a • y' := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨c', -, k'⟩ := k'
  exact exists_alg_smul_of_complex_smul (e := e) (c := c⁻¹ * c') h0 (by rw [mul_smul, ← k', k, inv_smul_smul₀ c0])

theorem has_alg_coords_galois_map {σ : RingAut ℂ} {φ : E ⧸ Λ →+ E ⧸ Λ} (v : RealizesAutAction f σ φ) {g : RingAut AlgNumbers}
    (hg : ∀ a, σ (e a) = e (g a)) (k : HasAlgCoords e f z y) (k' : φ z = w) :
    HasAlgCoords e f w fun i => g (y i) := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨a, ha⟩ := v z w k'
  have a0 : a ≠ 0 := by
    rintro rfl
    exact h.ne z (funext fun i => σ.injective (by simpa using congrFun ha i))
  refine has_alg_coords_of_eq_smul h (c := a⁻¹ * σ c) ?_
  rw [mul_smul, eq_inv_smul_iff₀ a0, ← ha, k]
  ext i
  simp [hg]

end

theorem exists_alg_points_subgroup (h : ThetaCoordinateProperties e Λ f) :
    ∃ G : AddSubgroup (E ⧸ Λ), ∀ z : E, (z : E ⧸ Λ) ∈ G ↔ ∃ y, HasAlgCoords e f z y := by
  let T : (Fin 2 → E) →L[ℂ] E := .proj 0 - .proj 1
  refine ⟨AddSubgroup.ofSub {a | ∃ y, HasAlgCoords e f a.out y} ⟨0, ?_⟩ fun a ⟨y, hy⟩ b ⟨y', hy'⟩ => ?_,
    fun z => exists_congr fun y => ⟨fun k => has_alg_coords_of_quotient_eq h k (Quotient.out_eq _).symm,
      fun k => has_alg_coords_of_quotient_eq h k (Quotient.out_eq _)⟩⟩
  · obtain ⟨c, y, k⟩ := h.alg 0 1 one_ne_zero (by simp)
    exact ⟨y, has_alg_coords_of_quotient_eq h (has_alg_coords_of_eq_smul h k) (Quotient.out_eq _)⟩
  · obtain ⟨c, y'', k⟩ := h.preserves_algebraic_coords h T (fun z hz => sub_mem (hz 0) (hz 1)) (z := ![a.out, b.out])
      (Fin.forall_fin_two.2 ⟨hy.imp fun _ k => ⟨_, k.2⟩, hy'.imp fun _ k => ⟨_, k.2⟩⟩)
    refine ⟨y'', has_alg_coords_of_quotient_eq h (has_alg_coords_of_eq_smul h k) ((Quotient.out_eq _).trans ?_)⟩
    show _ = ((a.out - b.out : E) : E ⧸ Λ)
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', sub_eq_add_neg]

theorem eval2_eq_zero_of_alg_coords_zero (h : ThetaCoordinateProperties e Λ f) {p : MvPolynomial ι AlgNumbers}
    (k : ∀ z y, HasAlgCoords e f z y → ∀ c : AlgNumbers, eval (c • y) p = 0) (c : ℂ) (z : E) :
    eval₂ e (c • f z) p = 0 := by
  have d := differentiable_eval2 e (v := fun z => c • f z)
    (fun s => (differentiable_pi.1 h.diff s).const_smul c) p
  refine congrFun (d.continuous.ext_on h.dense_torsion continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
  obtain ⟨a, y, hy⟩ := h.alg z n n0 hn
  let Q : Polynomial ℂ := eval₂ (Polynomial.C.comp e)
    (fun i => Polynomial.X * Polynomial.C (e (y i))) p
  have hQ : ∀ t, Q.eval t = eval₂ e (t • fun i => e (y i)) p := fun t => by
    rw [← Polynomial.coe_evalRingHom, eval₂_comp_left]
    congr 1 <;> ext <;> simp
    exact mul_comm _ _
  have : Q = 0 := Q.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).mono (by
      rintro _ ⟨m, rfl⟩
      have := congrArg e (k z y (has_alg_coords_of_eq_smul h hy) m)
      rw [← eval2_map_eq_map_eval, map_zero] at this
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ, ← this]
      congr 1
      ext i
      simp))
  show eval₂ e (c • f z) p = 0
  rw [hy, smul_smul, ← hQ, this, Polynomial.eval_zero]

omit [FiniteDimensional ℂ E] in
theorem eval2_mul_zero_imp_or (h : ThetaCoordinateProperties e Λ f) {p q : MvPolynomial ι AlgNumbers}
    (k : ∀ (c : ℂ) z, eval₂ e (c • f z) (p * q) = 0) :
    (∀ (c : ℂ) z, eval₂ e (c • f z) p = 0) ∨ ∀ (c : ℂ) z, eval₂ e (c • f z) q = 0 := by
  by_contra! n
  obtain ⟨⟨c, z, h1⟩, c', z', h2⟩ := n
  have d : ∀ r : MvPolynomial ι AlgNumbers, AnalyticOnNhd ℂ
      (fun t : ℂ => eval₂ e ((c + t * (c' - c)) • f (z + t • (z' - z))) r) Set.univ := fun r =>
    Complex.analyticOnNhd_univ_iff_differentiable.2 (differentiable_eval2 e (fun s => by
      have := differentiable_pi.1 h.diff s
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Differentiable.mul (by fun_prop) (this.comp (by fun_prop))) r)
  rcases (d p).eq_zero_or_eq_zero_of_mul_eq_zero (d q) (fun t _ => by
    rw [← eval₂_mul, k]) isPreconnected_univ with a | a
  · exact h1 (by simpa using a 0 trivial)
  · exact h2 (by simpa using a 1 trivial)

section
variable {A : AbelianVariety3 K} {c : ProjectiveCoordCover A.X ι} {x : GeometricPoint2 A → ι → AlgNumbers} {u : E → CoordinateFamily A (e.comp (algebraMap K AlgNumbers))}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
theorem point_eq_uniformization_of_smul (hu : ∀ z, c.FieldInequalityAt (u z).schemeHom (f z)) {P : CoordinateFamily A (e.comp (algebraMap K AlgNumbers))} {y : ι → ℂ}
    {a : ℂ} {z : E} (k : c.FieldInequalityAt P.schemeHom y) (r : y = a • f z) : P = u z := by
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨j, -, n, -⟩ := k
    simp [r] at n
  exact ProjectiveCoordCover.FieldInequalityAt.ext c k ((ProjectiveCoordCover.FieldInequalityAt.smul c (hu z)).2 ⟨Units.mk0 a a0, r⟩)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
theorem eval_add_triple_zero_of_complex (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ,
      (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w, z + w] j))
    {q : MvPolynomial (Σ _ : Fin 3, ι) AlgNumbers} {d : Fin 3 →₀ ℕ}
    (hq : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) q d)
    (k : ∀ z w, eval₂ e (fun s => f (![z, w, z + w] s.1) s.2) q = 0) (P Q : GeometricPoint2 A) :
    eval (fun s => x (![P, Q, P + Q] s.1) s.2) q = 0 := by
  obtain ⟨z, w, ha⟩ := fl P Q
  choose a ha using ha
  refine e.injective ?_
  rw [← eval2_map_eq_map_eval, map_zero, ← eval2_triple_smul_eq_zero e hq a (fun j => f (![z, w, z + w] j)) (k z w)]
  congr 1
  ext s
  exact congrFun (ha s.1) s.2

variable (h : ThetaCoordinateProperties e Λ f) (t2 : ∀ P, c.FieldInequalityAt P.schemeHom (x P))
  (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ, (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w, z + w] j))
  (hu : ∀ z, c.FieldInequalityAt (u z).schemeHom (f z))
include h t2 fl hu

theorem uniformization_map_add (z w : E) : u (z + w) = u z + u w := by
  obtain ⟨y, hy⟩ := c.exists_coords_of_local_ring (u z + u w).schemeHom
  obtain ⟨p, d, p1, p2, hEvalScalarMul⟩ := h.hasMultihomogeneousRepresentation_comp_linear h (.proj 0 + .proj 1 : (Fin 2 → E) →L[ℂ] E)
    (fun z hz => add_mem (hz 0) (hz 1)) ![z, w]
  let k : (Σ _ : Fin 2, ι) → Σ _ : Fin 3, ι := fun s => ⟨s.1.castSucc, s.2⟩
  have hq : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩) (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j => by
    have a1 := is_weighted_homogeneous_rename (Finsupp.mapDomain.addMonoidHom (Fin.castSucc (n := 2)))
      (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := k)
      (fun s => (Finsupp.mapDomain_single (f := Fin.castSucc) (a := s.1) (b := 1)).symm) (p1 i)
    have a2 := isWeightedHomogeneous_X AlgNumbers
      (fun s : Σ _ : Fin 3, ι => (Finsupp.single s.1 1 : Fin 3 →₀ ℕ)) ⟨2, j⟩
    exact a1.mul a2
  have ev : ∀ (v : Fin 3 → ι → ℂ) (z : Fin 2 → E), (∀ j, v j.castSucc = f (z j)) → ∀ i,
      eval₂ e (fun s => v s.1 s.2) (rename k (p i)) = eval₂ e (fun s => f (z s.1) s.2) (p i) :=
    fun v z hz2 i => by
      rw [eval₂_rename]
      congr 1
      ext s
      exact congrFun (hz2 s.1) s.2
  have hq' : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩)
      (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j =>
    (mem_weightedHomogeneousSubmodule AlgNumbers _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule AlgNumbers _ _ _).2 (hq i j))
      ((mem_weightedHomogeneousSubmodule AlgNumbers _ _ _).2 (hq j i)))
  have hEvalEq : ∀ (z w : E) (y : ι → ℂ) (a : ℂ), (fun k => eval₂ e (fun s : Σ _ : Fin 2, ι =>
      f (![z, w] s.1) s.2) (p k)) = a • f (z + w) → ∀ i j, eval₂ e (fun s => ![f z, f w, y] s.1 s.2)
        (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩) =
          a * f (z + w) i * y j - a * f (z + w) j * y i := fun z w y a ha i j => by
    have := ev ![f z, f w, y] ![z, w] (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, this, this, eval₂_X, eval₂_X, congrFun ha i,
      congrFun ha j]
    rfl
  have hTripleRel : ∀ j, c.FieldInequalityAt (![u z, u w, u z + u w] j).schemeHom (![f z, f w, y] j) := fun j => by
    fin_cases j
    exacts [hu z, hu w, hy]
  have r := fun i j => eval2_add_triple_zero c t2 (hq' i j) (eval_add_triple_zero_of_complex fl (hq' i j) fun z w => by
    obtain ⟨a, ha⟩ := hEvalScalarMul ![z, w]
    have e1 : (fun s : Σ _ : Fin 3, ι => f (![z, w, z + w] s.1) s.2) =
        fun s => ![f z, f w, f (z + w)] s.1 s.2 := by
      ext ⟨j, i⟩
      fin_cases j <;> rfl
    rw [e1, hEvalEq z w _ a ha]
    ring) ℂ e (u z) (u w) hTripleRel
  obtain ⟨a, ha⟩ := hEvalScalarMul ![z, w]
  have a0 : a ≠ 0 := by
    rintro rfl
    exact p2 (ha.trans (zero_smul _ _))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne (z + w))
  refine (point_eq_uniformization_of_smul hu hy (a := y i / f (z + w) i) (funext fun j => ?_)).symm
  have t := (hEvalEq z w y a ha i j).symm.trans (r i j)
  replace hi : f (z + w) i ≠ 0 := hi
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  exact mul_left_cancel₀ a0 (by linear_combination t)

theorem exists_uniformization_hom : ∃ u : E →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers)), ProjectiveUniformization e A c Λ f u := by
  have add := uniformization_map_add h t2 fl hu
  refine ⟨AddMonoidHom.mk' u add, fun P => ?_, AddSubgroup.ext fun z => ?_, hu⟩
  · obtain ⟨y, hy⟩ := c.exists_coords_of_local_ring P.schemeHom
    obtain ⟨y', hy'⟩ := c.exists_coords_of_local_ring (P + P).schemeHom
    obtain ⟨z, a, r⟩ := h.closure_subset2 (y := y) (by
      rintro rfl
      obtain ⟨j, -, n, -⟩ := hy
      simp at n) fun p d hp k => by
        have hq := is_weighted_homogeneous_rename (Finsupp.singleAddHom (0 : Fin 3))
          (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := Sigma.mk 0)
          (fun s => rfl) hp
        have := eval2_add_triple_zero c t2 hq (eval_add_triple_zero_of_complex fl hq fun z w => by rw [eval₂_rename]; exact k z) ℂ e P P
          (y := ![y, y, y']) fun j => by
            fin_cases j
            exacts [hy, hy, hy']
        rwa [eval₂_rename] at this
    exact ⟨z, (point_eq_uniformization_of_smul hu hy r).symm⟩
  · rw [AddMonoidHom.mem_ker, ← map_zero (AddMonoidHom.mk' u add), ← sub_zero z, ← h.inj, sub_zero]
    refine ⟨fun k => ?_, fun ⟨a, r⟩ => point_eq_uniformization_of_smul hu (hu z) r⟩
    replace k : u z = u 0 := k
    obtain ⟨a, r⟩ := (ProjectiveCoordCover.FieldInequalityAt.smul c (hu 0)).1 (k ▸ hu z)
    exact ⟨a, r⟩

end

theorem ThetaCoordinateProperties.exists_abelian_variety_uniformization (h : ThetaCoordinateProperties e Λ f) (K : ComplexSubfield)
    (hK : ∀ σ : RingAut ℂ, (∀ x ∈ K, σ (e x) = e x) → ∃ φ : E ⧸ Λ →+ E ⧸ Λ, RealizesAutAction f σ φ) :
    ∃ (A : AbelianVariety3 K) (c : ProjectiveCoordCover A.X ι) (u : E →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))),
      ProjectiveUniformization e A c Λ f u := by
  classical
  obtain ⟨G, hG⟩ := exists_alg_points_subgroup h
  have rep : ∀ a : G, ((a.1.out : E) : E ⧸ Λ) = a.1 := fun a => Quotient.out_eq _
  choose x hx' using fun a : G => (hG a.1.out).1 ((rep a).symm ▸ a.2)
  have hx : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 → HasAlgCoords e f z (x a) := fun a z k =>
    has_alg_coords_of_quotient_eq h (hx' a) (k.trans (rep a).symm)
  have x0 : ∀ a, x a ≠ 0 := fun a => alg_coords_ne_zero h (hx' a)
  have up : ∀ z y, HasAlgCoords e f z y → ∃ (a : G) (c : AlgNumbers), a.1 = z ∧ y = c • x a := fun z y k =>
    (exists_alg_smul_of_has_alg_coords k (hx ⟨z, (hG z).2 ⟨y, k⟩⟩ z rfl) (x0 _)).elim fun c hc => ⟨_, c, rfl, hc⟩
  choose σ hσ using fun g : absoluteGaloisGroup K => Transcendence.exists_extension_of_ringAut e g.1
  choose φ hφ using fun g : absoluteGaloisGroup K => hK (σ g) fun a ha => by rw [hσ, g.2 a ha]
  have key : ∀ (g : absoluteGaloisGroup K) {z w : E} {y}, HasAlgCoords e f z y → φ g z = w →
      HasAlgCoords e f w fun i => g.1 (y i) := fun g _ _ _ => has_alg_coords_galois_map h (hφ g) (hσ g)
  have hRelAt : ∀ (g : absoluteGaloisGroup K) (a : G), HasAlgCoords e f (φ g a.1).out fun i => g.1 (x a i) := fun g a =>
    key g (hx' a) (by rw [rep, QuotientAddGroup.out_eq'])
  have mem : ∀ (g : absoluteGaloisGroup K) (a : G), φ g a.1 ∈ G := fun g a =>
    QuotientAddGroup.out_eq' (φ g a.1) ▸ (hG _).2 ⟨_, hRelAt g a⟩
  let _ : DistribMulAction (absoluteGaloisGroup K) G :=
    { smul := fun g a => ⟨φ g a.1, mem g a⟩
      one_smul := fun a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((quotient_eq_of_alg_coords_smul h (hRelAt 1 a) (hx' a) (one_smul _ _).symm).trans (rep a)))
      mul_smul := fun g g' a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((quotient_eq_of_alg_coords_smul h (hRelAt (g * g') a) (key g (hRelAt g' a) (w := (φ g (φ g' a.1)).out)
          (by rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']))
          (one_smul _ _).symm).trans (QuotientAddGroup.out_eq' _)))
      smul_zero := fun g => Subtype.ext (map_zero (φ g))
      smul_add := fun g a b => Subtype.ext (map_add (φ g) a.1 b.1) }
  have hVanishIff : ∀ p : MvPolynomial ι AlgNumbers, (∀ a (c : AlgNumbers), eval (c • x a) p = 0) ↔
      ∀ (c : ℂ) z, eval₂ e (c • f z) p = 0 := fun p => by
    refine ⟨fun k => eval2_eq_zero_of_alg_coords_zero h fun z y r c => ?_, fun k a c => e.injective ?_⟩
    · obtain ⟨a, c', -, rfl⟩ := up z y r
      rw [smul_smul, k]
    · obtain ⟨c', c0, r⟩ := hx' a
      rw [← eval2_map_eq_map_eval, map_zero, ← k (e c * c'⁻¹) a.1.out, r, mul_smul, inv_smul_smul₀ c0]
      congr 1
      ext i
      simp
  have hHomogVanish : ∀ {p : MvPolynomial ι AlgNumbers} {d}, p.IsHomogeneous d → (∀ z, eval₂ e (f z) p = 0) →
      ∀ a (c : AlgNumbers), eval (c • x a) p = 0 := fun hp k => (hVanishIff _).2 fun c z => by
    rw [eval2_homogeneous_smul e hp, k, mul_zero]
  have hClosedSet : GaloisProjVariety K x :=
    { nonempty := ⟨0⟩
      ne := x0
      inj := fun a b c k => Subtype.ext ((rep a).symm.trans
        ((quotient_eq_of_alg_coords_smul h (hx' a) (hx' b) k).trans (rep b)))
      smul := fun g a => exists_alg_smul_of_has_alg_coords (hRelAt g a) (hx' (g • a)) (x0 _)
      closed := fun y hy2 k => by
        obtain ⟨z, c, hc⟩ := h.closure_subset2 (y := fun i => e (y i))
          (fun n => hy2 (funext fun i => e.injective ((congrFun n i).trans (map_zero e).symm)))
          fun p d hp r => by rw [eval2_map_eq_map_eval, k p (hHomogVanish hp r), map_zero]
        have c0 : c ≠ 0 := by
          rintro rfl
          exact hy2 (funext fun i => e.injective (by simpa using congrFun hc i))
        obtain ⟨a, c', -, r⟩ := up z y (has_alg_coords_of_eq_smul h (c := c⁻¹) (by rw [hc, inv_smul_smul₀ c0]))
        exact ⟨a, c', r⟩
      exists_torsion_mul_eval_ne_zero := fun p q k => (eval2_mul_zero_imp_or h ((hVanishIff _).1 k)).imp (hVanishIff _).2 (hVanishIff _).2 }
  have flip : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 →
      ∃ c : ℂ, c ≠ 0 ∧ (fun i => e (x a i)) = c • f z := fun a z k => by
    obtain ⟨c, c0, r⟩ := hx a z k
    exact ⟨c⁻¹, inv_ne_zero c0, by rw [r, inv_smul_smul₀ c0]⟩
  obtain ⟨A, c, θ, -, t2, hAbelianSpec⟩ := hClosedSet.exists_abelian_variety_of_sub_law fun a₀ => by
    obtain ⟨p, d, p1, p2, hSurj20⟩ := ((h.hasMultihomogeneousRepresentation_comp_linear h (.proj 0 - .proj 1 : (Fin 2 → E) →L[ℂ] E)
      fun z hz => sub_mem (hz 0) (hz 1)).congr
      (x' := fun (a : G × G) (j : Fin 2) i => e (x (![a.1, a.2] j) i))
      (y' := fun a i => e (x (a.1 - a.2) i)) fun a => ⟨![a.1.1.out, a.2.1.out],
        Fin.forall_fin_two.2 ⟨flip _ _ (rep _), flip _ _ (rep _)⟩,
        (hx (a.1 - a.2) (a.1.1.out - a.2.1.out) (by
          rw [QuotientAddGroup.mk_sub, rep, rep]; rfl)).imp fun _ k => k.2⟩) a₀
    simp only [eval2_map_eq_map_eval] at p2 hSurj20
    exact ⟨p, d, p1, fun n => p2 (funext fun k => (congrArg e (congrFun n k)).trans (map_zero e)),
      fun a => (hSurj20 a).elim fun _ r => exists_alg_smul_of_complex_smul (x0 _) r⟩
  have unit : ∀ z, ∃ j, IsUnit (f z j) := fun z =>
    (Function.ne_iff.1 (h.ne z)).imp fun _ k => Ne.isUnit k
  choose u hu using fun z => (hAbelianSpec ℂ (e.comp (algebraMap K AlgNumbers)) (f z) (unit z)).2 fun p d hp k => by
    have := (hVanishIff (map (algebraMap K AlgNumbers) p)).1 (fun a c => by
      rw [MvPolynomial.eval_map, eval2_homogeneous_smul _ hp, k, mul_zero]) 1 z
    rwa [one_smul, eval₂_map] at this
  refine ⟨A, c, exists_uniformization_hom h t2 (fun P Q => ⟨(θ P).1.out, (θ Q).1.out, fun j => ?_⟩) hu⟩
  refine (flip _ _ ?_).imp fun _ k => k.2
  fin_cases j
  · exact rep _
  · exact rep _
  · show (((θ P).1.out + (θ Q).1.out : E) : E ⧸ Λ) = (θ (P + Q)).1
    rw [QuotientAddGroup.mk_add, rep, rep, map_add]
    rfl

end Torsion5
