/- Reading edition
Studies invertible complex matrices commuting with an idempotent and respecting brackets,
proving closure under products, inverses and conjugation, and forms the stabilizer
subgroup of a subspace.
-/

import P.PureShimura.L.LAdicRepresentationStatementLibrary

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
open Matrix PureShimura2.L
open GeometricPointStabilizers (centralizerSet)
open scoped Pointwise
variable {n : ℕ} {L : LieLattice2 n} {e g g' a : SquareMatrix n ℂ} {𝔰 eligibleC : centralizerSet n ℂ}

theorem eq_top_of_conjugates_meet {G : Type} [Group G] (H : Subgroup G) [H.FiniteIndex] (h : ∀ x, ∃ u, u * x * u⁻¹ ∈ H) : H = ⊤ := by
  classical
  haveI := Subgroup.fintypeQuotientOfFiniteIndex (H := H)
  have i : ∀ q : G ⧸ H, (H.comap (MulAut.conj q.out⁻¹).toMonoidHom).index = H.index := fun q =>
    Subgroup.index_comap_of_surjective _ (MulAut.conj _).surjective
  have d := Subgroup.pairwiseDisjoint_leftCoset_cover_of_sum_inv_index_eq_one (s := Finset.univ) (g := fun _ => 1)
    (H := fun q : G ⧸ H => H.comap (MulAut.conj q.out⁻¹).toMonoidHom) (Set.eq_univ_of_forall fun x => by
      obtain ⟨u, p⟩ := h x
      obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H u⁻¹
      refine Set.mem_iUnion₂.2 ⟨(u⁻¹ : G), Finset.mem_univ _, ?_⟩
      simpa [e, mul_assoc] using mul_mem (mul_mem (inv_mem k.2) p) k.2) (by
      simp only [i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero))
  have m : ∀ q : G ⧸ H, q ∈ (Finset.univ.filter fun q : G ⧸ H => (H.comap (MulAut.conj q.out⁻¹).toMonoidHom).FiniteIndex : Set _) :=
    fun q => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(i q).trans_ne Subgroup.FiniteIndex.index_ne_zero⟩⟩
  refine (Subgroup.eq_top_iff' H).2 fun x => ?_
  simpa using QuotientGroup.eq.1 (by_contra fun c => Set.not_disjoint_iff.2 ⟨1, by simp, by simp⟩ (d (m (1 : G)) (m x) c))
theorem mul_inv_and_inv_mul_of_isUnit {K : Type} [Field K] {g : SquareMatrix n K} (h : IsUnit g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h)⟩
theorem boundFn_iff : boundFn L e g ↔ IsUnit g ∧ Commute g e ∧ ∀ x, g * (ad L ℂ (e *ᵥ x) * e) = ad L ℂ (e *ᵥ g *ᵥ x) * e * g :=
  and_congr_right fun _ => and_congr_right fun c => forall_congr' fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, mul_assoc, c]
theorem boundFn_of_commute (u : IsUnit g) (c : Commute g e) (h : harm L g) : boundFn L e g := ⟨u, c, fun x => by rw [h]⟩
theorem boundFn_one : boundFn L e 1 := boundFn_of_commute isUnit_one (Commute.one_left e) fun x => by simp
theorem boundFn_mul (h : boundFn L e g) (h' : boundFn L e g') : boundFn L e (g * g') := by
  rw [boundFn_iff] at *
  exact ⟨h.1.mul h'.1, h.2.1.mul_left h'.2.1, fun x => by rw [mul_assoc, h'.2.2, ← mul_assoc, h.2.2, mul_assoc, mulVec_mulVec x]⟩
theorem boundFn_inv (h : boundFn L e g) : boundFn L e g⁻¹ := by
  obtain ⟨⟨u, rfl⟩, c, k⟩ := boundFn_iff.1 h
  rw [← coe_units_inv]
  exact boundFn_iff.2 ⟨Units.isUnit _, c.units_inv_left, fun x => by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, k, mulVec_mulVec x, u.mul_inv, one_mulVec, Units.mul_inv_cancel_right]⟩
theorem ad_equivariant (h : boundFn L e g) {x y : Vec2 n ℂ} (p : e *ᵥ x = x) (q : e *ᵥ y = y) : g *ᵥ ad L ℂ x *ᵥ y = ad L ℂ (g *ᵥ x) *ᵥ g *ᵥ y := by
  simpa only [← mulVec_mulVec, p, q] using congrArg (· *ᵥ y) (h.2.2 x)
theorem idempotent_fixes_image (h : boundFn L e g) {x : Vec2 n ℂ} (p : e *ᵥ x = x) : e *ᵥ g *ᵥ x = g *ᵥ x := by rw [mulVec_mulVec, ← h.2.1, ← mulVec_mulVec, p]
theorem spectrum_conj (u : IsUnit a) (g : SquareMatrix n ℂ) : spectrum ℂ (a * g * a⁻¹) = spectrum ℂ g := by
  obtain ⟨u, rfl⟩ := u
  rw [← coe_units_inv, spectrum.units_conjugate]
theorem boundFn_of_mem_closure (h : g ∈ neatCompatibleMonoid L e) : boundFn L e g := Submonoid.closure_induction (fun _ p => p.1) boundFn_one (fun _ _ _ _ => boundFn_mul) h
theorem inv_mem_closure (h : g ∈ neatCompatibleMonoid L e) : g⁻¹ ∈ neatCompatibleMonoid L e := by
  induction h using Submonoid.closure_induction with
  | mem g p =>
    refine Submonoid.subset_closure ⟨boundFn_inv p.1, fun z m => p.2 z ((Subgroup.closure_le _).2 (fun u q => ?_) m)⟩
    obtain ⟨⟨v, rfl⟩, -⟩ := p.1
    rw [← coe_units_inv] at q
    exact inv_mem_iff.1 (Subgroup.subset_closure (spectrum.inv_mem_iff.1 q))
  | one => rw [inv_one]; exact one_mem _
  | mul _ _ _ _ p q => rw [Matrix.mul_inv_rev]; exact mul_mem q p
theorem conj_mem_closure (k : boundFn L e a) (h : g ∈ neatCompatibleMonoid L e) : a * g * a⁻¹ ∈ neatCompatibleMonoid L e := by
  induction h using Submonoid.closure_induction with
  | mem g p => exact Submonoid.subset_closure ⟨boundFn_mul (boundFn_mul k p.1) (boundFn_inv k), by rw [IsNeat, spectrum_conj k.1]; exact p.2⟩
  | one => rw [mul_one, (mul_inv_and_inv_mul_of_isUnit k.1).1]; exact one_mem _
  | mul x y _ _ p q => simpa only [mul_assoc, ← mul_assoc a⁻¹, (mul_inv_and_inv_mul_of_isUnit k.1).2, one_mul] using mul_mem p q
theorem map_mul' : 𝔰.map (g * g').mulVecLin = (𝔰.map g'.mulVecLin).map g.mulVecLin := by rw [mulVecLin_mul, Submodule.map_comp]
theorem map_inv' (u : IsUnit g) (h : 𝔰.map g.mulVecLin = eligibleC) : eligibleC.map g⁻¹.mulVecLin = 𝔰 := by
  rw [← h, ← map_mul', (mul_inv_and_inv_mul_of_isUnit u).2, mulVecLin_one, Submodule.map_id]
theorem mulVec_mem_of_map (k : boundFn L e g) (l : ∀ x ∈ 𝔰, e *ᵥ x = x) (h : 𝔰.map g.mulVecLin = eligibleC) {ν : Vec2 n ℂ} (m : ν ∈ exists_lattice_matrix_factorization L e 𝔰) :
    g *ᵥ ν ∈ exists_lattice_matrix_factorization L e eligibleC := ⟨h.le ⟨ν, m.1, rfl⟩, by
  have := (boundFn_iff.1 k).2.2 ν
  rw [idempotent_fixes_image k (l ν m.1), l ν m.1] at this
  rw [← spectrum_conj (boundFn_inv k).1, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 k.1), mul_assoc, ← this, ← mul_assoc, (mul_inv_and_inv_mul_of_isUnit k.1).2, one_mul]
  exact m.2⟩
theorem map_eq_of_le (c : eligible L e 𝔰) (c' : eligible L e eligibleC) (k : boundFn L e g) (h : eligibleC ≤ 𝔰.map g.mulVecLin) : 𝔰.map g.mulVecLin = eligibleC := by
  refine le_antisymm ?_ h
  rintro _ ⟨x, m, rfl⟩
  refine (c'.1 _).2 ⟨idempotent_fixes_image k ((c.1 x).1 m).1, fun s q => ?_⟩
  obtain ⟨y, p, rfl⟩ := h q
  exact (ad_equivariant k ((c.1 y).1 p).1 ((c.1 x).1 m).1).symm.trans (by rw [((c.1 x).1 m).2 y p, mulVec_zero])
variable (L e 𝔰) in
def stabilizerUnits : Subgroup (SquareMatrix n ℂ)ˣ where
  carrier := {g | g.1 ∈ goodSet4 L e 𝔰}
  one_mem' := ⟨one_mem _, by rw [Units.val_one, mulVecLin_one, Submodule.map_id]⟩
  mul_mem' p q := ⟨mul_mem p.1 q.1, by rw [Units.val_mul, map_mul', q.2, p.2]⟩
  inv_mem' {g} p := Set.mem_of_eq_of_mem (s := goodSet4 L e 𝔰) (coe_units_inv g) ⟨inv_mem_closure p.1, map_inv' g.isUnit p.2⟩
theorem finiteness_of_wellFormed (wf : WellFormed) : GaloisTwistNormalization := by
  refine fun n => (wf n).imp fun c wf L e 𝔰 d s hS2 eligibleC K a a' ha ha' h ω m => ?_
  obtain ⟨⟨S, -, -, hS⟩, -⟩ := wf L e 𝔰 d s hS2
  obtain ⟨-, -, g₁, m₁, k₁, -⟩ := h 1 (one_mem (stabilizerUnits L e 𝔰))
  have A := fun g (m : g ∈ neatCompatibleMonoid L e) => boundFn_mul (boundFn_mul ha' (boundFn_of_mem_closure m)) ha
  have l : ∀ x ∈ eligibleC, e *ᵥ x = x := by rw [← k₁]; rintro _ ⟨x, p, rfl⟩; exact idempotent_fixes_image (A _ m₁) ((hS2.1 x).1 p).1
  have hGroupBound := fun (g : stabilizerUnits L e eligibleC) ν => mulVec_mem_of_map (ν := ν) (boundFn_of_mem_closure g.2.1) l g.2.2
  let Γ : Subgroup (stabilizerUnits L e eligibleC) := ⟨⟨⟨{g | ∃ τ ∈ hgLe2 K, ∀ ν ∈ exists_lattice_matrix_factorization L e eligibleC, τ ∘ ν = g.1.1 *ᵥ ν}, fun {g g'} ⟨τ, p, q⟩ ⟨τ', p', q'⟩ =>
    ⟨τ * τ', mul_mem p p', fun ν m => ((congrArg (τ ∘ ·) (q' ν m)).trans (q _ (hGroupBound g' ν m))).trans (mulVec_mulVec _ _ _)⟩⟩,
    1, one_mem _, fun ν _ => (one_mulVec ν).symm⟩, fun {g} ⟨τ, p, q⟩ => ⟨τ⁻¹, inv_mem p, fun ν m => by
      have := q _ (hGroupBound g⁻¹ ν m)
      rw [mulVec_mulVec, show g.1.1 * g⁻¹.1.1 = 1 from g.1.mul_inv, one_mulVec] at this
      exact funext fun i => (RingEquiv.symm_apply_eq τ).2 (congrFun this i).symm⟩⟩
  obtain ⟨u, e₁⟩ := (A _ m₁).1
  have hConjugateMem : ∀ g : stabilizerUnits L e eligibleC, (u⁻¹ * g.1 * u).1 ∈ goodSet4 L e 𝔰 := fun g => ⟨by
    have := conj_mem_closure (boundFn_inv (A _ m₁)) g.2.1
    rwa [← e₁, ← coe_units_inv, ← coe_units_inv, inv_inv] at this, by
    rw [Units.val_mul, Units.val_mul, map_mul', map_mul', coe_units_inv, e₁, k₁, g.2.2, map_inv' (A _ m₁).1 k₁]⟩
  haveI : Γ.FiniteIndex := by
    choose f f1 f2 using fun g => hS _ (hConjugateMem g)
    haveI : Finite (stabilizerUnits L e eligibleC ⧸ Γ) := Finite.of_injective (fun q => (⟨f q.out, f1 _⟩ : S)) fun q q' t =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ⟨1, one_mem _, fun ν m => by
        obtain ⟨x, p, rfl⟩ := k₁.ge m.1
        have := congrArg (((q.out.1⁻¹ * u).1) *ᵥ ·) ((f2 _ x p).trans (((congrArg (·.1 *ᵥ x) t)).trans (f2 _ x p).symm))
        refine Eq.trans (show _ = _ *ᵥ x from rfl) ?_
        simpa only [mulVec_mulVec, ← Units.val_mul, mulVecLin_apply, ← e₁, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
          Subgroup.coe_mul, Subgroup.coe_inv] using this⟩)
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨ω, rfl⟩ := (boundFn_of_mem_closure m.1).1
  refine Exists.imp (fun τ p => ⟨p.1, by rw [mulVecLin_one, Submodule.map_id], by simpa only [one_mulVec] using p.2⟩)
    ((eq_top_of_conjugates_meet Γ fun x => ?_).ge (Subgroup.mem_top ⟨ω, m⟩))
  obtain ⟨τ, p, g, m, k, q⟩ := h _ (hConjugateMem x)
  obtain ⟨v, e₂⟩ := (A _ m).1
  refine ⟨⟨v * u⁻¹, ?_, ?_⟩, τ, p, fun ν t => ?_⟩
  · have := conj_mem_closure ha' (mul_mem m (inv_mem_closure m₁))
    rwa [Units.val_mul, coe_units_inv, e₁, e₂, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, ← mul_assoc a, (mul_inv_and_inv_mul_of_isUnit ha.1).1, one_mul,
      ← mul_assoc, mul_assoc a']
  · rw [Units.val_mul, map_mul', coe_units_inv, e₁, e₂, map_inv' (A _ m₁).1 k₁, k]
  · have := q _ (mulVec_mem_of_map (boundFn_inv (A _ m)) l (map_inv' (A _ m).1 k) t)
    simpa only [← e₂, ← coe_units_inv, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, Subgroup.coe_mul,
      Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, mul_assoc] using this

end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
