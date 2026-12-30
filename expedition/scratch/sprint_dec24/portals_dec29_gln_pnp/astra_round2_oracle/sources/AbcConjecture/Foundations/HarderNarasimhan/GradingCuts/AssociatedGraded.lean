module

public import AbcConjecture.Foundations.HarderNarasimhan.GradingCuts.CutsAndCells

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone PP PP.Sub
namespace HarderNarasimhan.GradingCuts
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def piece (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ directSumSub fun _ => z.step m) ⊔ directSumSub fun _ => z.step (m + 1)) ⊓ directSumSub fun _ => z'.step (-m)
def gr (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, piece z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toPP.defEnd}

theorem gr_mono : Monotone (gr z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem piece_le_gr (m : ℤ) (S : M.Sub ι) : piece z z' m S ≤ gr z z' S := le_iSup (fun m => piece z z' m S) m

theorem directSumSub_unit (U : M.Sub Unit) : (directSumSub fun _ : Unit => U) = U :=
  Sub.ext fun x => (mem_directSumSub _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem apply_apply {f g k : M.toPP.defEnd} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem cell_apply (m : ℤ) (w : M.W) : (cell e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace IsCut
variable (c : IsCut z z' R e)
include c

theorem mem_pow {m : ℤ} {x : ι → M.W} : x ∈ (directSumSub fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [mem_directSumSub, ← c.img, mem_mapEnd_top_of_idem (c.idem m), forall_const]

theorem mem_pow_succ {m : ℤ} {x : ι → M.W} :
    x ∈ (directSumSub fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.mem_pow, Int.cast_add, Int.cast_one]

theorem mem_pow' {m : ℤ} {x : ι → M.W} : x ∈ (directSumSub fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [mem_directSumSub, ← c.ker', mem_mapEnd_top_of_idem (c.idem' _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem sum_cell_apply (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (cell e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.sum_cell) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem piece_eq (m : ℤ) (S : M.Sub ι) : piece z z' m S = (S ⊓ directSumSub fun _ => z.step m).mapEnd (cell e m) := by
  refine le_antisymm ?_ (mapEnd_le_iff_mem.2 fun s hs => ⟨mem_sup.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.mem_pow'.1 hx' i
    rw [Pi.add_apply, map_add, c.mem_pow_succ.1 ht i] at this
    change (cell e m).1 (s i) = s i + t i
    rw [cell_apply, c.mem_pow.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.mem_pow_succ.2 fun i => by rw [map_neg, apply_apply (c.idem _)]
  · funext i
    rw [Pi.add_apply, cell_apply, c.mem_pow.1 hs.2 i, sub_eq_add_neg]
  · exact c.mem_pow'.2 fun i => apply_apply (c.mul_cell_of_lt (by omega)) _

theorem mem_piece {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (piece z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (cell e m).1 (s i)) = x := by
  rw [c.piece_eq, mem_mapEnd]
  simp only [mem_inf, c.mem_pow, and_assoc]

theorem mem_gr {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (gr z z' S).1 ↔ ∀ m, (fun i => (cell e m).1 (x i)) ∈ (piece z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : gr z z' S ≤ (piece z z' m S).comapEnd (cell e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.mem_piece.1 hy
      rw [mem_comapEnd]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [apply_apply (c.cell_idem m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => apply_apply (c.cell_orth hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.sum_cell_apply x]
    exact Submodule.sum_mem _ fun m _ => piece_le_gr m S (hx m)

theorem piece_gr (m : ℤ) (S : M.Sub ι) : piece z z' m (gr z z' S) = piece z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.mem_piece.1 hx
    exact c.mem_gr.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.mem_piece.1 hx
    exact c.mem_piece.2 ⟨_, piece_le_gr m S hx, fun i => apply_apply (c.mul_cell_of_le le_rfl) _,
      funext fun i => apply_apply (c.cell_idem m) _⟩

theorem length_piece (m : ℤ) (S : M.Sub ι) : FiniteLengthSystem.lg (M := M) (S ⊓ directSumSub fun _ => z.step m) =
    FiniteLengthSystem.lg (piece z z' m S) + FiniteLengthSystem.lg (M := M) (S ⊓ directSumSub fun _ => z.step (m + 1 : ℤ)) := by
  rw [FiniteLengthSystem.length_eq_mapEnd_add_inf_ker (cell e m), c.piece_eq]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [mem_inf, mem_comapEnd, mem_bot, c.mem_pow, funext_iff, Pi.zero_apply, cell_apply, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, apply_apply (c.mul_of_le (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem length_gr_inf (m : ℤ) (S : M.Sub ι) :
    FiniteLengthSystem.lg (M := M) (gr z z' S ⊓ directSumSub fun _ => z.step m) = FiniteLengthSystem.lg (M := M) (S ⊓ directSumSub fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      FiniteLengthSystem.lg (M := M) (gr z z' S ⊓ directSumSub fun _ => z.step l) = FiniteLengthSystem.lg (M := M) (S ⊓ directSumSub fun _ => z.step l) :=
    fun l hl => by rw [step_eq_bot c.int hl, directSumSub_bot, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.length_piece, c.length_piece (m - 1) S, c.piece_gr, sub_add_cancel, ih]
  · exact high m (by omega)

theorem length_associatedGraded (S : M.Sub ι) : FiniteLengthSystem.lg (gr z z' S) = FiniteLengthSystem.lg S := by
  have := c.length_gr_inf (-R) S
  rwa [step_eq_top c.int le_rfl, directSumSub_top, inf_top_eq, inf_top_eq] at this

theorem gr_top : gr z z' (⊤ : M.Sub ι) = ⊤ := FiniteLengthSystem.eq_of_le_of_length_le₂ le_top (c.length_associatedGraded ⊤).ge

theorem gr_bot : gr z z' (⊥ : M.Sub ι) = ⊥ := (FiniteLengthSystem.eq_of_le_of_length_le₂ bot_le (c.length_associatedGraded ⊥).le).symm

theorem map_gr_le (t : Matrix κ ι K) (A : M.Sub ι) : (gr z z' A).map t ≤ gr z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.mem_gr.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.mem_piece.1 (c.mem_gr.1 hx m)
  refine c.mem_piece.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (act_end (e m).1 t s) k, funext fix]
  · rw [← act_end, ← act_end, eq]

theorem gr_comap_le (t : Matrix κ ι K) (B : M.Sub κ) : gr z z' (B.comap t) ≤ (gr z z' B).comap t :=
  map_le_iff.1 ((c.map_gr_le t _).trans (gr_mono (map_le_iff.2 le_rfl)))

theorem piece_oplus (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    piece z z' m (A.oplus B) = (piece z z' m A).oplus (piece z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [mem_oplus, c.mem_piece]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem gr_oplus (A : M.Sub ι) (B : M.Sub κ) : gr z z' (A.oplus B) = (gr z z' A).oplus (gr z z' B) :=
  Sub.ext fun x => by simp only [mem_oplus, c.mem_gr, c.piece_oplus, forall_and]

theorem keepsSub_gr (S : M.Sub Unit) : Fil.KeepsSub z z' (gr z z' S) :=
  (c.keepsSub_iff _).2 fun m => mapEnd_le_iff_mem.2 fun _ hx => piece_le_gr m S (c.mem_gr.1 hx m)

theorem gr_eq {S : M.Sub Unit} (h : Fil.KeepsSub z z' S) : gr z z' S = S := by
  refine FiniteLengthSystem.eq_of_le_of_length_le₂ (iSup_le fun m => ?_) (c.length_associatedGraded S).ge
  rw [c.piece_eq]
  exact (mapEnd_mono _ inf_le_left).trans ((c.keepsSub_iff S).1 h m)

theorem length_gr_inf_step (S : M.Sub Unit) (b : ℝ) :
    FiniteLengthSystem.lg (M := M) (gr z z' S ⊓ z.step b) = FiniteLengthSystem.lg (M := M) (S ⊓ z.step b) := by
  simpa only [directSumSub_unit, ← c.int.1 b] using c.length_gr_inf ⌈b⌉ S
end IsCut

end HarderNarasimhan.GradingCuts
end AbcFoundations
