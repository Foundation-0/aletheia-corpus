module

public import AbcConjecture.Foundations.Tiling.ClosedArrays.Mixed
import AbcConjecture.Foundations.Tiling.NodeObjects.LocalKernels

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.ClosedArrays
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → E2)

private theorem slotPlace_tileAt (q : V → Fin m) (v : V) :
    slotPlace y (tileAt q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((tileAt q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold tileAt
    split_ifs <;> simp [add_smul]
  simp [slotPlace, h, sum_add_distrib]

private def tiles (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem val_tiles_le (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (at' (tiles G) (slotPlace y)) ≤ ∑ t, F.val (at' (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.res (T := tensorProdFamily B) (Res.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.val_kroneckerPi B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.le_of_reads (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.translate (at' (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (at' (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : Free V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : Free V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (tileAt q v, v) = r q a v then 1 else 0

private theorem loc_kernel : NodeObjects.Loc (fun s : Free V m => slotPlace y s.1) (slotPlace y) (kernel r θ) := by
  classical
  unfold kernel
  refine NodeObjects.Loc.mul (NodeObjects.Loc.prod _ fun s _ => NodeObjects.LocAt.loc (p := slotPlace y s.1) fun x x' w w' hx hw => ?_)
    (NodeObjects.Loc.prod _ fun q _ => NodeObjects.LocAt.loc (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (tileAt q v, v) (slotPlace_tileAt y q v)]

private theorem eq_slotLetter_iff (z : (V → Fin m) → A) (x : ∀ s : Free V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => slotLetter r z x s.1 s.2) ↔
      (∀ s : Free V m, w s.1 = x s) ∧ ∀ q v, w (tileAt q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨slotLetter_free r z x, slotLetter_tileAt r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, tileAt q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, slotLetter_tileAt]
    · exact (h1 ⟨(t, v), ht⟩).trans (slotLetter_free r z x ⟨(t, v), ht⟩).symm

private theorem mixed_eq_kmap_kernel_tiles (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    mixed r θ G = NodeObjects.kernelImage (kernel r θ) (tiles G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => slotLetter r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [eq_slotLetter_iff, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [NodeObjects.kernelImage, hK, sum_mul]
  rw [sum_comm]
  simp [mixed, tiles]

theorem val_mixed_le (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : mixed r θ G ≠ 0) :
    F.val (at' (mixed r θ G) fun s => slotPlace y s.1) ≤ ∑ t, F.val (at' (G t) y) := by
  refine le_trans ?_ (val_tiles_le y F G (ne_zero_of_mixed r θ h))
  rw [mixed_eq_kmap_kernel_tiles]
  exact NodeObjects.val_kernelMap_le_of_local F.toPFun (loc_kernel r θ y) _

end AbcFoundations.Tiling.ClosedArrays
