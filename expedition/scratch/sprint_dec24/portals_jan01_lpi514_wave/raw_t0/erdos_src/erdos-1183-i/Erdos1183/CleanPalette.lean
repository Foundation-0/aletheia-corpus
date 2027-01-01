import Erdos1183.CleanHits

/-!
Record the names relevant to each later row before any trials are
drawn. Repeated symbols and numbers of old sites are determined by
these finite inventories alone. Each inventory is a union over the
earlier rows of the fixed list.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Palette (τ M F : Type*) where
  signs : τ → ℕ → Finset M
  labels : τ → ℕ → ℕ → Finset F

structure Symbols (s : ℕ) (M F : Type*) where
  main : Fin s → M
  fast : ℕ → Fin s → F

variable {s : ℕ} {τ M F : Type*}

namespace Palette
variable (P : Palette τ M F)
  [DecidableEq M] [DecidableEq F]

def oldSigns (i : ℕ) (h : List τ) := priorScope (fun _ j => P.signs j i) h

def oldLabels (i l : ℕ) (h : List τ) := priorScope (fun _ j => P.labels j i l) h

def hits (i : ℕ) (h : List τ) (r : Symbols s M F) : Hits s where
  repeated := ¬ Function.Injective r.main
  main := univ.filter fun j => r.main j ∈ P.oldSigns i h
  atLevel l := univ.filter fun j => r.fast l j ∈ P.oldLabels i l h

end Palette

section
variable {ι : Type*} [DecidableEq ι] {T : List τ → τ → Finset ι}
  {S : τ → Finset ι} {h : List τ} {x : ι}

def Occurs (h l : List τ) (j : τ) := ∃ r, h = r ++ j::l

theorem Occurs.member {l : List τ} {j : τ} (h₀ : Occurs h l j) : j ∈ h := by
  obtain ⟨r,rfl⟩ := h₀
  simp

theorem Occurs.shorter {l : List τ} {j : τ} (h₀ : Occurs h l j) : l.length < h.length := by
  obtain ⟨r,rfl⟩ := h₀
  simp only [List.length_append,List.length_cons]
  omega

theorem Occurs.before {l m : List τ} {j k : τ}
    (h₀ : Occurs h l j) (h₁ : Occurs l m k) : Occurs h m k := by
  obtain ⟨r,rfl⟩ := h₀
  obtain ⟨q,rfl⟩ := h₁
  exact ⟨r ++ j::q,by simp⟩

theorem prior_occurs (hx : x ∈ priorScope T h) :
    ∃ l j, Occurs h l j ∧ x ∈ T l j := by
  induction h with
  | nil => exact False.elim (notMem_empty _ hx)
  | cons j h ih =>
    rcases mem_union.mp hx with he|he
    · obtain ⟨l,k,⟨r,rfl⟩,hk⟩ := ih he
      exact ⟨l,k,⟨j::r,rfl⟩,hk⟩
    exact ⟨h,j,⟨[],rfl⟩,he⟩

theorem named (hx : ∃ j ∈ h, x ∈ S j) :
    x ∈ priorScope (fun _ j => S j) h := by
  induction h with
  | nil => simp at hx
  | cons j h ih =>
    obtain ⟨k,hk,he⟩ := hx
    rcases List.mem_cons.mp hk with rfl|hk
    · exact mem_union_right _ he
    exact mem_union_left _ (ih ⟨k,hk,he⟩)

theorem prior_size {B : ℕ} (hs : ∀ j ∈ h, (S j).card ≤ B) :
    (priorScope (fun _ j => S j) h).card ≤ h.length * B := by
  induction h with
  | nil => simp [priorScope]
  | cons j h ih =>
    rw [priorScope,List.length_cons,Nat.succ_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (ih (fun _ hj => hs _ (List.mem_cons_of_mem _ hj))) (hs _ (List.mem_cons_self ..)))

end

end
end Erdos1183.Near.Schedule
