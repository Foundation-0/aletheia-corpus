/- Reading edition
Shows that the bounded-degree and adjusted-degree predicates are preserved by ring maps,
reflected by injective maps, compatible with p-adic completeness, congruence changes, and
transport along covers, yielding base-change invariance.
-/

import P.PureShimura.C.CongruenceRelationsAndFrameOverMaps
import P.PureShimura.F.ForwardStepConstructionAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits MvPolynomial
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L L' N d : ℕ} {a a' : GaussianRayAgreement e.w 𝒞 e.s L}
  {b b' : GaussianRayAgreement e.w 𝒞 e.s L'} {κ κ' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : SquareMatrix e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : SquareMatrix D.n ℚ}
theorem map_val8 (β : A →+* B) (f) : val e a a' (β.comp j) (β.comp x) (β.comp x') (Γ.map β) f = β (val e a a' j x x' Γ f) := by
  rw [val, val, eval₂_comp_left]
  congr 1; ext i; rcases i with i | i | i <;> rfl
theorem map12 (β : A →+* B) (h : upperHalf e N a a' κ j x x' Γ) : upperHalf e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun f t => by rw [map_val8, h f t, map_zero]
theorem of_injective3 (β : A →+* B) (i : Function.Injective β) (h : upperHalf e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) :
    upperHalf e N a a' κ j x x' Γ := fun f t => i (by rw [← map_val8, h f t, map_zero])
theorem map13 (β : A →+* B) (h : exponentialTransportMatrix e N a a' κ j x x' Γ) : exponentialTransportMatrix e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun i f t => by simpa only [map_val8, map_pow, map_natCast] using map_dvd β (h i f t)
omit [Fact p.Prime] in
theorem pow_dvd_of_saturated {β : A →+* B} (s : IsSaturated2 p β) (r : IsRegular (p : B)) (i : ℕ) : ∀ v, (p : B) ^ i ∣ β v → (p : A) ^ i ∣ v := by
  induction i with
  | zero => simp
  | succ i h =>
    rintro v ⟨w, t⟩
    obtain ⟨u, rfl⟩ := s v ⟨_, by rw [t, pow_succ', mul_assoc]⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (h u ⟨w, r.left t⟩)
omit [Fact p.Prime] in
theorem eq_zero_of_forall_pow_dvd2 (P : TorsionApproximation p A) {v : A} (h : ∀ i, (p : A) ^ i ∣ v) : v = 0 := P.2.toIsHausdorff.haus v fun i => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h i
theorem bounded_degree_of_adjusted (P : TorsionApproximation p A) (h : exponentialTransportMatrix e N a a' κ j x x' Γ) : upperHalf e N a a' κ j x x' Γ := fun f t =>
  eq_zero_of_forall_pow_dvd2 P fun i => h i f fun _ _ _ _ _ _ u => t _ _ _ _ _ u ▸ dvd_zero _
theorem lower_triangular_of_bounded_degree (h : upperHalf e N a a' κ j x x' Γ) : isWeightTriangular e.H e.μ Γ := (lowerTriangular_iff e.toTaggedSlotIndex).1 fun i i' l =>
  (eval₂_X _ _ (Sum.inr (Sum.inr (i, i')))).symm.trans (h _ fun _ _ _ _ _ ⟨k, _, _, _, o, o', t⟩ => (eval₂_X _ _ _).trans
    (Subtype.ext (lowerTriangular_of_frame_relation e.toTaggedSlotIndex (a.fr _ _ _ o).2.1 (a'.fr _ _ _ o').2.1 k.2.1 t i i' l)))
theorem adjusted_degree_congr (c : congruentModAwayFromP L κ κ') (h : exponentialTransportMatrix e N a a' κ j x x' Γ) : exponentialTransportMatrix e N a a' κ' j x x' Γ := fun i f t =>
  h i f fun _ _ _ _ _ o u => t _ _ _ _ _ o ⟨u.1, congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 u.2.1 q).trans (congruentMod_iff_entry_bounds.1 c q), u.2.2⟩
theorem hNonvanish2 (n : ¬ (p : A) ∣ 1) (h : exponentialTransportMatrix e N a a' κ j x x' Γ) : ∃ α, IsBoundedIsogeny D D (p ^ (2 * N)) α ∧ congruentModAwayFromP L (auxWidth p α) κ :=
  by_contra fun z => n (by simpa [val] using h 1 1 fun α _ _ _ _ _ u => (z ⟨α, u.1, u.2.1⟩).elim)
theorem congr_conj (l : L' * d ^ 2 ∣ L) (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d α') {u v : SquareMatrix D.n (HasBoundedProjectiveCoords p)} (c : congruentModAwayFromP L u v) :
    congruentModAwayFromP L' (auxWidth p α' * u * auxWidth p α⁻¹) (auxWidth p α' * v * auxWidth p α⁻¹) := congruentMod_iff_entry_bounds.2 fun q => by
  have := pos_self_pairing q h.1
  rw [← sub_mul, ← mul_sub]
  refine (((entry_bound_of_admissible h').mul ((congruentMod_iff_entry_bounds.1 c q).mono (norm_natCast_le_of_dvd q l)) (by positivity) (by positivity)).mul (entry_bound_of_admissible (admissible_inv h))
    (by positivity) (by positivity)).mono (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp
variable (h3 : 3 < p) (m : κ ∈ levelCongruenceSet D p 3) (m' : κ' ∈ levelCongruenceSet D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (three_dvd_three_mul : 3 ∣ L') (h : IsBoundedIsogeny D D d α)
  (h' : IsBoundedIsogeny D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * auxWidth p α = auxWidth p α' * κ)
include h3 m m' c l three_dvd_three_mul h h' o o' t
theorem gadget_transport {β y ξ baseHom2 Γ} (u : IsSplitGadget e N a a' κ β y ξ baseHom2 Γ) :
    IsSplitGadget e N b b' κ' (α' * β * α⁻¹) (translateWitt α y) (ξ.comp η) (baseHom2.comp η') (g'.1.map baseHom2 * Γ * g⁻¹.1.map ξ) := by
  obtain ⟨k, cg, E, E', w, w', u⟩ := u
  have three_dvd_three_mul := three_dvd_three_mul.trans ((dvd_mul_right _ _).trans l)
  obtain ⟨F, z, s⟩ := on_over_transport h3 three_dvd_three_mul o w
  obtain ⟨F', z', s'⟩ := on_over_transport h3 three_dvd_three_mul o' w'
  have t1 : auxWidth p α' * κ * auxWidth p α⁻¹ = κ' := by rw [← t, mul_assoc, padic_mul_inv_of_admissible h, mul_one]
  have c1 := congr_conj l h h' cg
  have c2 := congr_conj l h' h (congruentMod_iff_entry_bounds.2 fun q => entry_bound_inv_sub (congruentMod_iff_entry_bounds.1 cg q) (norm_nonneg _) (padic_inv_mul_of_admissible k) (gen_mul_inv h3 m.1)
    ((entry_bound_of_admissible (admissible_inv k)).mono (by rw [Nat.cast_pow, norm_pow, hNormLeR fact_prime, one_pow, inv_one])) (congruent_one_zero_iff.1 m.2.2 q))
  have t2 : auxWidth p α * κ⁻¹ * auxWidth p α'⁻¹ = κ'⁻¹ := by
    rw [← t1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, padic_inv_eq_of_admissible h', inv_eq_left_inv (padic_mul_inv_of_admissible h), mul_assoc]
  rw [t1, ← adelic_map_mul, ← adelic_map_mul] at c1
  rw [t2, ← adelic_map_mul, ← adelic_map_mul] at c2
  refine ⟨height_of_coprime (mul_right_comm d _ d ▸ isogeny_trans (isogeny_trans h' k) (admissible_inv h)) (c.mul_left c)
    (fun q => (congruentMod_iff_entry_bounds.1 c1 q).entry_bound_one_of_close (norm_natCast_le_one5 q _) (entry_bound_one_of_mem_levelSet m')) fun q => ?_, c1, F, F', z, ?_, ?_⟩
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (admissible_mul_inv h), ← mul_assoc]
    exact (congruentMod_iff_entry_bounds.1 c2 q).entry_bound_one_of_close (norm_natCast_le_one5 q _) (congruent_one_zero_iff.1 m'.2.2 q)
  · rwa [rational_action_mul, translate_inv_translate h, rational_action_mul]
  · refine mul_right_cancel_of_hom h ?_
    rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc _ _ E, ← Matrix.map_mul, mul_assoc (_ * Γ), map_inv_mul_eq_one, mul_one, Matrix.map_mul,
      Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec, mul_assoc _ α⁻¹, admissible_inv_mul h, mul_one]
theorem adjusted_degree_transport (u : exponentialTransportMatrix e N a a' κ j x x' Γ) : exponentialTransportMatrix e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) := by
  intro i f z
  let G : b.R ⊕ b'.R ⊕ Fin e.s.N × Fin e.s.N → IsTranslationBound e a a' := Sum.elim (fun r => X (.inl (η r))) (Sum.elim
    (fun r => X (.inr (.inl (η' r)))) fun i => (g'.1.map (fun r => X (.inr (.inl r))) * (of fun i i' => X (.inr (.inr (i, i')))) *
      g⁻¹.1.map (fun r => X (.inl r)) : SquareMatrix e.s.N (IsTranslationBound e a a')) i.1 i.2)
  have k : ∀ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ, val e a a' j x x' Γ (bind₁ G f) =
      val e b b' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) f := fun A _ j x x' Γ => by
    refine (eval₂Hom_bind₁ j _ G f).trans (congrArg (eval₂ j · f) (funext fun i => ?_))
    rcases i with i | i | i <;> simp [G, mul_apply, -coe_units_inv]
  rw [← k]
  refine u i _ fun β y ξ baseHom2 Γ' ⟨d', γ, γ', τ, w, r1, r2, hImageEq, hEvalFour, hRAux, hGrowth, hCoordEq, hThetaEstimate, hAuxBound⟩ v => (z _ _ _ _ _
    ⟨_, _, _, τ, w, c.mul_left r1, isogeny_trans h r2, isogeny_trans h' hImageEq, by rw [hEvalFour, rational_action_mul], hRAux, hGrowth, hCoordEq, hThetaEstimate, ?_⟩
    (gadget_transport h3 m m' c l three_dvd_three_mul h h' o o' t v)).trans (k _ e.ι ξ baseHom2 Γ').symm.dvd
  rw [mul_assoc, ← mul_assoc α⁻¹, admissible_inv_mul h, one_mul, mul_assoc, hAuxBound, mul_assoc]
omit h3 m m' c l three_dvd_three_mul h h' o o' t
theorem exists_poincare_approximants : congruenceBaseChangeInvariance := consistent_prime_gt_three.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨map12 β, of_injective3 β, fun s r h i f t =>
  pow_dvd_of_saturated s r i _ (map_val8 β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => map13 β h, fun P => ⟨bounded_degree_of_adjusted P h, lower_triangular_of_bounded_degree (bounded_degree_of_adjusted P h)⟩,
    fun _ c => adjusted_degree_congr c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l three_dvd_three_mul m k k' o o' t => adjusted_degree_transport h3 m m' c l three_dvd_three_mul k k' o o' t h⟩⟩

end PureShimura2.LatticeModel.X
