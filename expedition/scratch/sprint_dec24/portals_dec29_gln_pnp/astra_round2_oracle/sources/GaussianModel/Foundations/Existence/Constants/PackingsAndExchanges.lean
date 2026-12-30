import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Image
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Factor
import GaussianModel.Foundations.Galois.ConstantFieldAxioms

noncomputable section
namespace GaussianFoundations.Existence
open Galois Lin.Sub Matrix
variable {N : Type} [Hermitian N] [Constants N] {ι κ : Type} [Fintype ι] [Fintype κ] {u : N}

theorem isPacking_image {w : ι → N} {Q : Sp N} (l : ∀ i, im (w i) ≤ Q) (r : Fintype.card ι * rk Q = 1) (t : Finset.univ.sup (fun i => im (star (w i))) = ⊤)
    (n : rank u = 1) : IsPacking (image (.of fun i (_ : Unit) => Sum.elim w (fun _ : Unit => u) i)) := by
  set f : Matrix (ι ⊕ Unit) Unit N := .of fun i _ => Sum.elim w (fun _ : Unit => u) i
  have a : rk ((image f).map .fst) = 1 := by rw [map_image, rk_image, ← mrank_star, ← rk_image, image_row, Mat.pull_over_mul]; simp [f, t]
  have b : (image f).map .snd = ⊤ := by simp [map_image, image_unit, f, im_eq_top, n]
  have c : rk (image f) ≤ 1 := by rw [rk_image, ← mrank_star, ← rk_image]; exact rk_le_one _
  refine ⟨⟨Q, eq_of_le_of_rk_le (fun x m => mem_pow.2 fun i => ?_) (by simp [a, r])⟩, b, rk_eq_zero.1 (le_antisymm ?_ (rk_nonneg _)),
    rk_eq_zero.1 (le_antisymm ?_ (rk_nonneg _))⟩
  · have : (image f).map .fst ≤ Q.comap (.pull fun _ => i) := by simp [map_image, image_le_comap, image_unit, f, l]
    simpa using this m
  · linarith [rk_exact .fst (image f)]
  · have := rk_exact .snd (image f); rw [b, rk_top, Nat.card_unique, Nat.cast_one] at this; linarith

def graphOf (u : N) : (k N).Sub (Unit ⊕ Unit) := image (.of fun i (_ : Unit) => Sum.elim (fun _ => 1) (fun _ => u) i)

theorem isPacking_graphOf (n : rank u = 1) : IsPacking (graphOf u) := isPacking_image (Q := ⊤) (by simp) (by simp) (by simp) n
theorem on_graphOf {S} (m : u ∈ alg S) : On S (graphOf u) := on_image (by simp [m])

theorem turn_graphOf (n : IsUnit u) (f : Matrix ι κ N) : turn (graphOf u) (image f) = image (f.map (u * ·)) := by
  classical
  refine (eq_of_le_of_rk_le ?_ ?_).symm
  · let F : Matrix (ι × Unit ⊕ ι) κ N := fromRows (f.submatrix Prod.fst id) (f.map (u * ·))
    refine le_of_eq_of_le (b := (image F).map .snd) (by rw [map_image, Mat.pull_over_mul]; rfl) (map_mono _ (le_inf (Finset.le_inf fun i _ => ?_) ?_))
    · refine image_le_comap.2 (le_of_eq_of_le (congrArg image ?_) (image_mul_le _ (.of fun _ => f i)))
      ext (_ | _) <;> rw [Mat.pull_over_mul] <;> simp [F, mul_apply]
    · exact image_le_comap.2 (Finset.le_inf fun _ _ => image_le_comap.2 (by simp only [Mat.pull_over_mul]; rfl))
  · have p := (isPacking_graphOf (rank_of_isUnit n)).along ι
    grw [turn, ← p.rk_unpack, p.unpack_pack, inf_le_left, rk_left, Nat.card_unique, Nat.cast_one, one_mul, rk_image, rk_image,
      ← mrank_mul_le_right (diagonal fun _ : ι => (↑n.unit⁻¹ : N)) (f.map _)]
    exact le_of_eq (congrArg mrank (by ext; simp [← mul_assoc]))

theorem turn_eq_perm {S g} {A : (k N).Sub ι} (n : u ∈ unitary N) (e : ∀ x ∈ alg S, move g x = u * x * star u) (o : On S A) : turn (graphOf u) A = perm g A := by
  classical
  rw [← image_proj A, turn_graphOf (Unitary.isUnit_coe (U := ⟨u, n⟩)), perm_image]
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [image_le, ← Matrix.ext_iff, mul_apply, map_apply, e _ (on_iff_proj.1 o ..), ← mul_assoc, ← Finset.sum_mul,
    (Unitary.isUnit_coe (U := ⟨u, n⟩)).star.mul_left_inj]

variable (N) in
theorem rich_top₂ : (⊤ : SubField (k N)).Rich where
  packings ι _ _ := by
    classical
    have := Fintype.ofFinite ι
    have p : (1 : ℝ) ≤ Fintype.card ι := mod_cast Fintype.card_pos
    obtain ⟨Q, -, r⟩ := exists_le_rk (A := (⊤ : Sp N)) (c := (Fintype.card ι)⁻¹) (by simp) (by simpa using inv_le_one_of_one_le₀ p)
    replace r : Fintype.card ι * rk Q = 1 := by simp [r]
    have (s : Finset ι) : ∃ w : ι → N, (∀ i, im (w i) ≤ Q) ∧ rk (s.sup fun i => im (star (w i))) = s.card * rk Q := by
      induction s using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | insert i s n h =>
        obtain ⟨w, l, e⟩ := h
        have c : (s.card + 1 : ℝ) ≤ Fintype.card ι := mod_cast Finset.card_lt_univ_of_notMem n
        obtain ⟨C, a, b⟩ := exists_le_rk (A := perp (s.sup fun i => im (star (w i)))) (rk_nonneg Q) (by rw [rk_perp, e]; nlinarith [rk_nonneg Q])
        obtain ⟨v, h, k⟩ := exists_partial_le (isStarProjection_pr C) (isStarProjection_pr Q) (by simp [b])
        refine ⟨Function.update w i v, (Function.forall_update_iff w fun _ x => im x ≤ Q).2 ⟨im_le.2 k, fun j _ => l j⟩, ?_⟩
        rw [Finset.sup_insert, Finset.sup_congr (g := fun i => im (star (w i))) rfl fun j m => by rw [Function.update_of_ne (by grind)], Function.update_self,
          ← im_mul_star, star_star, h, image_projection, ← trace_projection, pr_sup_of_le_perp a]
        simp [e, b, n]; ring
    obtain ⟨w, l, e⟩ := this .univ
    exact ⟨_, isPacking_image (u := 1) l r (eq_of_le_of_rk_le le_top (by simp [e, r])) (by simp), trivial⟩
  swaps g R _ f ι _ A _ ε p := by
    have := Fintype.ofFinite ι
    obtain ⟨S, c, o⟩ := exists_on A
    obtain ⟨u, n, m, e⟩ := exists_unitary_move (N := N) c f
    exact ⟨_, trivial, on_graphOf m, isPacking_graphOf (rank_of_isUnit (Unitary.isUnit_coe (U := ⟨u, n⟩))), by simpa [turn_eq_perm n e o]⟩

end GaussianFoundations.Existence
