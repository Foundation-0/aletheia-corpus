import Erdos1183.CleanBoardMatch

/-!
Remove any collection of table columns. Initial data and supermask
bits remain unchanged, as do all columns outside the collection.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s u l : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*} [Fintype ι]
  {a : Board s ι κ} {p : Bank ι} {b : ℕ → ℕ} {D : ℕ → ℕ → Prop}

def exterior (a : Board s ι κ) (D : ℕ → ℕ → Prop) : Finset ι :=
  univ.filter fun m => ∀ u l, a.listed u l → D u l → ∀ k, a.pin u l k ≠ m

theorem private_pin (hu : a.listed u l) (hd : D u l) (k : κ u l) :
    a.pin u l k ∉ a.exterior D :=
  fun h => (mem_filter.mp h).2 u l hu hd k rfl

namespace Wired

variable (w : a.Wired p b)
include w

theorem ext_early (D : ℕ → ℕ → Prop) : a.earlier ⊆ a.exterior D := by
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _,fun u l hu _ i he => w.earlier u l hu i (he ▸ hk)⟩

theorem ext_z (D : ℕ → ℕ → Prop) (hu : a.J ≤ u) (hv : u ≤ a.t) (k : κ u 0) :
    a.openBits u k ⊆ a.exterior D := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun v m hm _ j he =>
    w.noPin u hu hv k v m hm j (he ▸ hi)⟩

theorem ext_pin (hu : a.listed u l) (hd : ¬ D u l) (k : κ u l) :
    a.pin u l k ∈ a.exterior D := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro v m hm hh j he
  obtain ⟨rfl,rfl⟩ := w.separate v m hm u l hu j k he
  exact hd hh

theorem ext_word (D : ℕ → ℕ → Prop) :
    Reads (κ := fun _ => Bool) (a.exterior D) (fun x => (a.sample x).word) := by
  intro x y h
  exact initial_eq ((w.reads.mono (w.ext_early D)) _ _ h)
    (fun j => h _ (mem_filter.mpr ⟨mem_univ _,fun u l hu _ i => w.distinct u l hu i j⟩))

theorem ext_target (D : ℕ → ℕ → Prop) :
    Reads (κ := fun _ => Bool) (a.exterior D) a.target :=
  w.target.mono (w.ext_early D)

theorem ext_Z (D : ℕ → ℕ → Prop) :
    Reads (κ := fun _ => Bool) (a.exterior D) a.cover := by
  intro x y h
  exact cover_eq fun j k hk => h _ (w.ext_z D a.scale.epoch a.lower (a.key a.i 0 j) hk)

theorem ext_column (hd : ¬ D u l) :
    Reads (κ := fun _ => Bool) (a.exterior D) (fun x => a.column x u l) := by
  intro x y h
  funext k
  exact table_eq (fun j _ hu i hi => h _ (w.ext_z D hu.1 hu.2.1 j hi))
    (fun hu => h _ (w.ext_pin hu hd k))

theorem ext_mask (hd : ∀ k ≤ l, ¬ D u k) :
    Reads (κ := fun _ => Bool) (a.exterior D)
      (fun x => ((a.sample x).masks u).through l) := by
  intro x y h
  exact masks_eq (w.ext_Z D x y h)
    (fun hu j i hi => h _ (w.ext_z D hu.1 hu.2.1 (a.key u 0 j) hi))
    (fun k hk hu j => h _ (w.ext_pin hu (hd _ hk) (a.key u k j)))

theorem ext_before (hv : a.J ≤ u) (hd : ∀ v < u, ∀ k, ¬ D v k) :
    Reads (κ := fun _ => Bool) (a.exterior D)
      (fun x => (a.sample x).output a.J (u-a.J)) := by
  intro x y h
  exact Epoch.word_same (R := 0) hv (w.ext_word D _ _ h)
    (fun v _ hl => w.ext_mask (l := group v) (fun k _ => hd _ hl k) _ _ h)

end Wired
end
end Erdos1183.Near.Schedule.Board
