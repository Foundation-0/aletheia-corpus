/- Reading edition
Proves properties of Galois matchings between domain points, including commutation of
congruences to the identity, inverse lattice actions, orbit transfer at levels divisible
by three, and the inverse matching statement.
-/

import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup
open Matrix Module PureShimura2.L
variable {D : Datum2} (T : GaloisCorrespondence2 D) {σ : ℂ ≃+* ℂ} {y y' x x' z z' : Vec2 D.n ℝ} {u u' : ℕ → SquareMatrix D.n ℤ} {N : ℕ}

theorem congr_one_mul_comm {n : ℕ} {A B : SquareMatrix n ℤ} (h : sameValueAt N (A * B) 1) : sameValueAt N (B * A) 1 := by
  rw [congr_iff_reduce_eq2, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h ⊢
  exact mul_eq_one_comm.1 h
theorem arithmetic_action_inv_apply2 {n : ℕ} (γ : IntGL n) (y : Vec2 n ℝ) : act2 γ⁻¹ (act2 γ y) = y := by
  rw [act2, act2, mulVec_mulVec, (cast_integral_matrix_inv_products γ).2, one_mulVec]
theorem roundedWeight_le_scaled {M : ℕ} (d : N ∣ M) : D.level2 M ≤ D.level2 N := Subgroup.closure_mono fun _ h => ⟨h.1, sameValueAt_of_dvd d h.2⟩
namespace GaloisCorrespondence2
theorem one' (h : y ∈ D.X) {γ : IntGL D.n} (g : γ ∈ D.level2 3) : T.GaloisCompatibleData (.refl ℂ) y (act2 γ y) fun _ => γ.1 :=
  (T.one y h _ _).2 ⟨γ, g, rfl, fun _ _ => congr_refl2⟩
theorem eq_symm_mul_of_eq (p : 0 < N) (e : sameValueAt N (u N * u' N) 1) (h : T.IsConjugateAtLevel σ u N x x') : T.IsConjugateAtLevel σ.symm u' N x' x := by
  obtain ⟨v, m, c⟩ := h
  obtain ⟨v', m', c'⟩ := T.inv _ _ _ _ m
  have a := sameValueAt_mul2 (congr_refl2 (A := v' N)) (sameValueAt_trans (sameValueAt_mul2 c congr_refl2) e)
  have b := sameValueAt_mul2 (c' N p) (congr_refl2 (A := u' N))
  rw [← mul_assoc, mul_one] at a
  rw [one_mul] at b
  exact ⟨v', m', sameValueAt_trans (sameValueAt_symm a) b⟩
theorem modularAction (m : T.GaloisCompatibleData σ y y' u) {γ : IntGL D.n} (g : γ ∈ D.level2 3) (m' : T.GaloisCompatibleData σ (act2 γ y) z u') :
    ∃ β ∈ D.level2 3, z = act2 β y' ∧ ∀ N, 0 < N → sameValueAt N (u' N * γ.1) (β.1 * u N) := by
  obtain ⟨v, i, c⟩ := T.inv _ _ _ _ m
  have a := T.mul _ _ _ _ _ _ _ i (T.mul _ _ _ _ _ _ _ (T.one' (T.wf _ _ _ _ m).1 g) m')
  rw [show σ.symm.trans ((RingEquiv.refl ℂ).trans σ) = .refl ℂ from σ.symm_trans_self] at a
  obtain ⟨β, b, e, f⟩ := (T.one _ (T.wf _ _ _ _ m).2.1 _ _).1 a
  refine ⟨β, b, e, fun N p => sameValueAt_trans ?_ (sameValueAt_mul2 (f N p) congr_refl2)⟩
  have := sameValueAt_mul2 (congr_refl2 (A := u' N * γ.1)) (c N p)
  rw [mul_one, ← mul_assoc] at this
  exact sameValueAt_symm this
theorem mem_orbit_of_conj_at_level (p : 0 < N) (d : 3 ∣ N) (e : sameValueAt N (u N * u' N) 1) (h : T.IsConjugateAtLevel σ u N x x') (h' : T.IsConjugateAtLevel σ u N z z')
    (o : z ∈ orbitSet (D.level2 N) {x}) : z' ∈ orbitSet (D.level2 N) {x'} := by
  obtain ⟨γ, g, _, rfl, rfl⟩ := o
  obtain ⟨v, m, c⟩ := h
  obtain ⟨w, m', c'⟩ := h'
  obtain ⟨β, b, rfl, f⟩ := T.modularAction m (roundedWeight_le_scaled d g) m'
  refine ⟨β, Subgroup.subset_closure ⟨(((canonical_heights_holds3 D 3).1 β).1 b).1, ?_⟩, _, rfl, rfl⟩
  have a := sameValueAt_mul2 (sameValueAt_trans (sameValueAt_symm (sameValueAt_trans (f N p) (sameValueAt_mul2 congr_refl2 c))) (sameValueAt_mul2 c' (((canonical_heights_holds3 D N).1 γ).1 g).2))
    (congr_refl2 (A := u' N))
  have a' := sameValueAt_mul2 (congr_refl2 (A := β.1)) e
  rw [mul_one, mul_assoc] at a
  rw [mul_one] at a'
  exact sameValueAt_trans (sameValueAt_symm a') (sameValueAt_trans a e)
end GaloisCorrespondence2

theorem inverse_matching_holds : FrobeniusNorm := fun D T σ y y' u m => by
  obtain ⟨u', m', c⟩ := T.inv _ _ _ _ m
  have w := T.wf _ _ _ _ m
  have w' := T.wf _ _ _ _ m'
  refine ⟨⟨u', ⟨fun N N' p d => ⟨w.2.2.2.1 N N' p d, w'.2.2.2.1 N N' p d⟩, fun N p a => ⟨(w.2.2.2.2 N p a).1, (w'.2.2.2.2 N p a).1⟩,
    fun N p => ⟨c N p, congr_one_mul_comm (c N p)⟩⟩, m', fun N p x x' => ⟨T.eq_symm_mul_of_eq p (congr_one_mul_comm (c N p)), T.eq_symm_mul_of_eq p (c N p)⟩⟩,
    fun γ g _ _ => T.modularAction m g, fun γ g => ⟨T.mul _ _ _ _ _ _ _ m (T.one' w.2.1 g), ?_⟩, fun M x x' p d h =>
      ⟨fun N e => ?_, fun z z' h' => ⟨T.mem_orbit_of_conj_at_level p d (congr_one_mul_comm (c M p)) h h',
        T.mem_orbit_of_conj_at_level p d (c M p) (T.eq_symm_mul_of_eq p (congr_one_mul_comm (c M p)) h) (T.eq_symm_mul_of_eq p (congr_one_mul_comm (c M p)) h')⟩⟩⟩
  · have := T.one' (T.wf _ _ _ _ (T.one' w.1 g)).2.1 (inv_mem g)
    rw [arithmetic_action_inv_apply2] at this
    exact T.mul _ _ _ _ _ _ _ this m
  · obtain ⟨v, a, b⟩ := h
    exact ⟨v, a, sameValueAt_trans ((T.wf _ _ _ _ a).2.2.2.1 N M p e) (sameValueAt_trans (sameValueAt_of_dvd e b) (sameValueAt_symm (w.2.2.2.1 N M p e)))⟩

end PureShimura2.LinearGroup
