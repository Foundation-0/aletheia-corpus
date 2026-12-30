module

public import AbcConjecture.Foundations.JetTheory.Bands.MixedCells.Defs
public import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (e : HarderNarasimhan.Cells M) {S T : M.Sub Unit}

def rng (e : HarderNarasimhan.Cells M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem mapEnd_finsetSup_le (u : M.toPP.defEnd) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).mapEnd u ≤ T) : PP.Sub.mapEnd u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => S.mapEnd u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)

private theorem exists_proj : ∃ π : ℤ → M.toPP.defEnd,
    (∀ m (S : M.Sub Unit), S ⊓ piece e m ≤ S.mapEnd (π m)) ∧
    (∀ m (S : M.Sub Unit), S.mapEnd (π m) ≤ piece e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ piece e m → S.mapEnd (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ piece e m' → S.mapEnd (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (rng e).sup fun m => S.mapEnd (π m)) ∧
    ∀ S : M.Sub Unit, Fil.KeepsSub e.z e.z' S ↔ ∀ m, S.mapEnd (π m) ≤ S := by
  obtain ⟨π, idem, orth, sum, im, -, -, keeps⟩ := e.exists_idem
  have fix : ∀ m, ∀ x ∈ (piece e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [piece, ← im] at hx
    obtain ⟨y, -, rfl⟩ := PP.Sub.mem_mapEnd.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, keeps⟩
  · rw [piece, ← im]
    exact PP.Sub.mapEnd_mono _ le_top
  · obtain ⟨x, hx, rfl⟩ := PP.Sub.mem_mapEnd.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := PP.Sub.mem_mapEnd.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (orth m m' ne)) (x i)
  · have : x = ∑ m ∈ rng e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [rng] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.mapEnd (π m)) hm :) ⟨x, hx, rfl⟩

variable {e}
theorem eq_sup_piece (hS : Fil.KeepsSub e.z e.z' S) : S = (rng e).sup fun m => S ⊓ piece e m := by
  obtain ⟨π, -, im, -, -, sum, keeps⟩ := exists_proj e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((keeps S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left

section Parts
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ piece e m)
include hA
theorem sup_inf_piece (m : ℤ) : s.sup A ⊓ piece e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, orth, -, -⟩ := exists_proj e
  refine le_antisymm ((le m _).trans (mapEnd_finsetSup_le _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (orth m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem keepsSub_of_le_piece (m : ℤ) : Fil.KeepsSub e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, orth, -, keeps⟩ := exists_proj e
  refine (keeps _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (orth m' m _ ne (hA m)).trans bot_le]

theorem keepsSub_sup : Fil.KeepsSub e.z e.z' (s.sup A) :=
  e.opp.keepsSub_finsetSup s fun m _ => keepsSub_of_le_piece hA m

theorem val_sup_piece : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact RkLat.val_bot
  | insert m s hm ih =>
    have h := ValLat.modular (A m) (s.sup A)
    have dis : A m ⊓ s.sup A = ⊥ := by
      have := sup_inf_piece s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [dis, RkLat.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end Parts

theorem sup_piece (e : HarderNarasimhan.Cells M) : (rng e).sup (piece e) = ⊤ := by
  simpa using (eq_sup_piece e.opp.keepsSub_top).symm

theorem piece_eq_bot {m : ℤ} (hm : m ∉ rng e) : piece e m = ⊥ := by
  have := sup_inf_piece (rng e) (fun _ => le_rfl : ∀ m, piece e m ≤ piece e m) m
  rwa [sup_piece, top_inf_eq, ite_eq_right hm] at this

theorem val_eq_sum_piece (hS : Fil.KeepsSub e.z e.z' S) : val S = ∑ m ∈ rng e, val (S ⊓ piece e m) := by
  rw [← val_sup_piece _ fun m => inf_le_right, ← eq_sup_piece hS]

theorem eq_of_inf_piece (hS : Fil.KeepsSub e.z e.z' S) (hT : Fil.KeepsSub e.z e.z' T)
    (h : ∀ m ∈ rng e, S ⊓ piece e m = T ⊓ piece e m) : S = T := by
  rw [eq_sup_piece hS, eq_sup_piece hT]
  exact Finset.sup_congr rfl h

def rest (e : HarderNarasimhan.Cells M) (m : ℤ) : M.Sub Unit := ((rng e).erase m).sup (piece e)

theorem piece_inf_rest (e : HarderNarasimhan.Cells M) (m : ℤ) : piece e m ⊓ rest e m = ⊥ := by
  rw [inf_comm, rest, sup_inf_piece _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]

theorem split_piece (hS : Fil.KeepsSub e.z e.z' S) (m : ℤ) : S = (S ⊓ piece e m) ⊔ (S ⊓ rest e m) := by
  refine le_antisymm ((eq_sup_piece hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))

theorem keepsSub_piece {n n' : M.F} (h : Fil.Opp n n') (hz : Fil.Keeps n n' e.z) (hz' : Fil.Keeps n n' e.z') (m : ℤ) :
    Fil.KeepsSub n n' (piece e m) := (h.keepsSub_sup_inf (hz _) (hz' _)).2

theorem keepsSub_rest {n n' : M.F} (h : Fil.Opp n n') (hz : Fil.Keeps n n' e.z) (hz' : Fil.Keeps n n' e.z') (m : ℤ) :
    Fil.KeepsSub n n' (rest e m) := h.keepsSub_finsetSup _ fun m' _ => keepsSub_piece h hz hz' m'

theorem inner_indicator_eq_sum_piece (hS : Fil.KeepsSub e.z e.z' S) {x : M.F} (hx : Fil.Keeps e.z e.z' x) :
    ip (Fil.ind S) x = ∑ m ∈ rng e, ip (Fil.ind (S ⊓ piece e m)) x := by
  simp only [Fil.inner_ind_eq_integral₂]
  rw [← integral_finsetSum _ fun m _ => Fil.integrable_val_inf_step _ x]
  congr 1
  ext a
  rw [val_eq_sum_piece (e.opp.keepsSub_sup_inf hS (hx a)).2, val_eq_sum_piece hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp

theorem inner_indicator_congr {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) : ip (Fil.ind S) x = ip (Fil.ind S) y := by
  simp only [Fil.inner_ind_eq_integral₂, inf_comm S, h]

end AbcFoundations.JetTheory
