/- Reading edition
Builds frames for finite-dimensional ZMod p subspaces via box sums. Under
Q.NonposPairingOfSwapFixed, proves Gram bounds, a squared-norm dimension formula, and uniqueness.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperations
public import P.PrimeCoordinates.C.CoordinateSubspacesAndStabilizers

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
open MetricCone

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]
theorem eq_of_norm_sq_le_gram2 {x y : X} (hx : norm2 x ^ 2 ≤ pairing2 x y) (hy : norm2 y ^ 2 ≤ pairing2 x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq_norm_sq_sub_inner]
  linarith
variable [CompleteCATZeroSpace X]
theorem gram_self_box (x y : X) : pairing2 x (x ⊞₂ y) = norm2 x ^ 2 + pairing2 x y := by
  rw [pairing2, normOf_box_sq, dist_self_box]; ring
theorem box_left_comm_of_gram_le {x y z : X} (hx : pairing2 x (y ⊞₂ z) ≤ pairing2 x y + pairing2 x z) (hy : pairing2 y (x ⊞₂ z) ≤ pairing2 y x + pairing2 y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, pairing2 w x + pairing2 w y + pairing2 w z ≤ pairing2 (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [inner_add_le_inner_box w x (y ⊞₂ z), inner_add_le_inner_box w y z, inner_comm w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [inner_self] at h₁ h₂ h₃
  have h₄ := inner_add_le_inner_box (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := inner_add_le_inner_box (x ⊞₂ (y ⊞₂ z)) x z
  refine eq_of_norm_sq_le_gram2 ?_ ?_ <;> rw [normOf_box_sq, normOf_box_sq] <;> linarith [inner_comm y x, inner_comm z x, inner_comm z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (Q : VectorFiltrationSystem a)

def coordinateFiltrationNormSq : ℝ := norm2 (Q.F (e p 0)) ^ 2
theorem norm_F_eq {d : CoordSpace p} (hd : d ≠ 0) : norm2 (Q.F d) ^ 2 = coordinateFiltrationNormSq Q := by
  obtain ⟨g, hg, -⟩ := exists_map_basis_zero_swap_fix (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.F_equivariant g _ (e_ne_zero2 0), GroupAction2.toFiltration3, norm_mapFiltration, coordinateFiltrationNormSq]
theorem gram_vectors_nonneg {u v : CoordSpace p} (hu : u ≠ 0) (hvNeZero : v ≠ 0) : 0 ≤ pairing2 (Q.F u) (Q.F v) := by
  by_cases h : u ∈ coordLine v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.F_smul_invariant r v (left_ne_zero_of_smul hu), inner_self]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := exists_finitaryGL_map_pair hvNeZero h
    rw [← Q.F_equivariant g _ (e_ne_zero2 0), ← Q.F_equivariant g _ (e_ne_zero2 1), GroupAction2.toFiltration3, GroupAction2.toFiltration3, gram_mapFiltration, Q.inner_zero_left3]
theorem flat {u v : CoordSpace p} (hvNeZero : v ≠ 0) (hu : u ∉ coordLine v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := exists_finitaryGL_map_pair hvNeZero hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordForm2 p 0) h
  rw [← map_add, ← Q.F_equivariant g _ ne, ← Q.F_equivariant g _ (e_ne_zero2 0), ← Q.F_equivariant g _ (e_ne_zero2 1), GroupAction2.toFiltration3, GroupAction2.toFiltration3, GroupAction2.toFiltration3,
    ← isoTransfer_add, ← isoTransfer_add, Q.F_add_box_eq]

inductive IsFrame : CoordSubspace p → M.F → Prop
  | bot : IsFrame ⊥ 0
  | step {B x d} : IsFrame B x → d ∉ B → IsFrame (coordLine d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : CoordSubspace p} {x y ξ : M.F} {d : CoordSpace p}
theorem ne_zero_of_notMem (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem exists_frame (Q : VectorFiltrationSystem a) (B : CoordSubspace p) [FiniteDimensional (ZMod p) B] : ∃ x, IsFrame Q B x :=
  induction_by_adjoining_lines (P := fun B => ∃ x, IsFrame Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace IsFrame
theorem fin (h : IsFrame Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : IsFrame Q B x) (g : finitaryGL p) : IsFrame Q (B.map g.1.toLinearMap) (a.toFiltration3 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, GroupAction2.toFiltration3, isoTransfer_zero]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, GroupAction2.toFiltration3, isoTransfer_add]
    change IsFrame Q _ (a.toFiltration3 g _ ⊞₂ a.toFiltration3 g _)
    rw [Q.F_equivariant g _ (ne_zero_of_notMem hd)]
    exact ih.step (by simpa using hd)
theorem fixed_of_fix (h : IsFrame Q B x) {g : finitaryGL p} (hg : ∀ v ∈ B, g.1 v = v) : a.toFiltration3 g x = x := by
  induction h with
  | bot => exact isoTransfer_zero _ _
  | step _ hd ih =>
    rw [GroupAction2.toFiltration3, isoTransfer_add]
    change a.toFiltration3 g _ ⊞₂ a.toFiltration3 g _ = _
    rw [Q.F_equivariant g _ (ne_zero_of_notMem hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v hvMem => hg v (mem_sup_right hvMem)]
theorem mul_finrank_le_gram (h : IsFrame Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ pairing2 ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ pairing2 ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [finrank_sup_line_of_notMem hd]
    linarith [inner_add_le_inner_box ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (ne_zero_of_notMem hd)]
theorem gram_vector_frame_nonneg (h : IsFrame Q B x) (hd : d ≠ 0) : 0 ≤ pairing2 (Q.F d) x := by
  simpa using h.mul_finrank_le_gram fun u _ hu => gram_vectors_nonneg Q hd hu

variable (hQ : Q.NonposPairingOfSwapFixed)
include hQ
theorem pairing_eq_zero_of_notMem (h : IsFrame Q B x) (hd : d ∉ B) : pairing2 (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.gram_vector_frame_nonneg (ne_zero_of_notMem hd))
  obtain ⟨g, rfl, hPred⟩ := exists_map_basis_zero_swap_fix hd
  have := hQ _ (hPred.mono fun n hn => (h.map g⁻¹).fixed_of_fix hn)
  rwa [← gram_mapFiltration (a.hom g) (a.size2 g Unit), ← GroupAction2.toFiltration3, ← GroupAction2.toFiltration3, ← GroupAction2.act_mul, mul_inv_cancel, GroupAction2.act_one,
    Q.F_equivariant g _ (e_ne_zero2 0)] at this
theorem norm_sq_eq_mul_finrank (h : IsFrame Q B x) : norm2 x ^ 2 = coordinateFiltrationNormSq Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [normOf_box_sq, finrank_sup_line_of_notMem hd, ih, h.pairing_eq_zero_of_notMem hQ hd, norm_F_eq Q (ne_zero_of_notMem hd)]
    ring
theorem swap {u v : CoordSpace p} (h : IsFrame Q C x) (hu : u ∉ C) (hvNotMem : v ∉ coordLine u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => hvNotMem (mem_sup_right h)
  have u0 := ne_zero_of_notMem hu
  have v0 := ne_zero_of_notMem hvNotMem
  refine box_left_comm_of_gram_le ?_ ?_
  · rw [(h.step hu).pairing_eq_zero_of_notMem hQ hvNotMem]
    exact add_nonneg (gram_vectors_nonneg Q v0 u0) (h.gram_vector_frame_nonneg v0)
  · rw [(h.step hv').pairing_eq_zero_of_notMem hQ (notMem_sup_line_swap hu hvNotMem)]
    exact add_nonneg (gram_vectors_nonneg Q u0 v0) (h.gram_vector_frame_nonneg u0)
private theorem eq_of_line_gram_bounds (h : IsFrame Q B x) (lines : ∀ u ∈ B, u ≠ 0 → coordinateFiltrationNormSq Q ≤ pairing2 x (Q.F u)) (h' : IsFrame Q B y) :
    x = y := eq_of_norm_sq_le_gram2 (h.norm_sq_eq_mul_finrank hQ ▸ h'.mul_finrank_le_gram lines) (h'.norm_sq_eq_mul_finrank hQ ▸ h'.mul_finrank_le_gram lines)
theorem line_weight_le_gram (h : IsFrame Q B x) : ∀ d ∈ B, d ≠ 0 → coordinateFiltrationNormSq Q ≤ pairing2 x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, hvNotMem⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (finrank_sup_line_of_notMem hvNotMem).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := ne_zero_of_notMem hvNotMem
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [inner_comm]
  obtain rfl | hrNeZero := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [inner_add_le_inner_box (Q.F u) (Q.F v) x, gram_vectors_nonneg Q d0 v0, lines u hu d0, inner_comm x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.F_smul_invariant r v hrNeZero, gram_self_box, norm_F_eq Q v0, h.pairing_eq_zero_of_notMem hQ hvNotMem, add_zero]
  by_cases hB : B ≤ coordLine u
  · obtain rfl : B = coordLine u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.eq_of_line_gram_bounds hQ lines (IsFrame.bot.step (by simpa using u0)), box_zero, ← Q.F_smul_invariant r v hrNeZero,
      ← flat Q u0 (by simpa [smul_mem_iff _ hrNeZero] using hvNotMem), gram_self_box, norm_F_eq Q d0]
    exact le_add_of_nonneg_right (gram_vectors_nonneg Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, hPhiWOne, hPhiProp⟩ := exists_separating_admissible_form hwu
    have split := line_sup_inf_ker_eq hw (hPhiWOne ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := exists_frame Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [hPhiWOne] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => hvNotMem h.1
    have dim' : finrank (ZMod p) ↥(coordLine v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(coordLine v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [finrank_sup_line_of_notMem hv', finrank_eq_finrank_inf_ker_add_one hw (hPhiWOne ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, hPhiProp u (mem_span_singleton_self u)⟩)) d0
    rw [h.eq_of_line_gram_bounds hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ hvNotMem)]
    linarith [inner_add_le_inner_box (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), gram_vectors_nonneg Q d0 (ne_zero_of_notMem hw'),
      inner_comm (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem unique2 (h : IsFrame Q B x) (h' : IsFrame Q B y) : x = y := h.eq_of_line_gram_bounds hQ (h.line_weight_le_gram hQ) h'
end IsFrame

end AuxiliaryTheory.PrimeCoordinates.Top
