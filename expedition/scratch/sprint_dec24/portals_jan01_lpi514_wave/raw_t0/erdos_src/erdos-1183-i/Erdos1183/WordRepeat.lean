import Erdos1183.WordLines

/-! Admissible repeated rows through a fixed auxiliary-table letter. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


variable {α β : Type*} {s r : Finset α} {X Y : α → ℤ} {M g : ℕ}


namespace Lines
open Rows

variable (h : U.Lines H a i g M s X Y)

def cost (U : Layout) (a e i g M : ℕ) := U.bridge a e i *
  budget U a e i g (M+1) M (fun j => pairCost U e j (M+1) M)

def hit (U : Layout) (H a i M : ℕ) (X Y : ℤ) (r t : ℕ) :=
  line (U.V H a i) M X Y r = line (U.V H a i) M X Y t

variable {u v : ℕ}
include h

theorem through (he : e ≤ i) (hk : k ≤ M) (hu : u ≤ M) (hv : v ≤ M) (hne : u ≠ v)
    (ha : Fixed s (fun x => line (U.plus H a i) M (X x) (Y x) k))
    (hd : ∀ x ∈ s, hit U H a i M (X x) (Y x) u v) :
    Few s (fun x => line (U.W H e) M (X x) (Y x)) (cost U a e i g M) := by
  have hf : Fixed s (fun x => U.plus H a i (start X Y k x)) := by
    simpa only [line,min_eq_left hk,start] using ha
  refine (upgrade h.low he (h.room.le.trans h.top) hf).after ?_
  intro r hr ha
  let z : Fin (M+1) := ⟨u,Nat.lt_succ_of_le hu⟩
  let w : Fin (M+1) := ⟨v,Nat.lt_succ_of_le hv⟩
  have hh := (h.restrict hr).rows hk ha
  apply unbase (k := k)
  have hn : moment M k z ≠ moment M k w := by unfold moment z w; simp [hne]
  have hc := hh.repeated hn (fun x hx => by
    rw [rebase,rebase]; exact hd x (hr hx))
  simpa only [Fintype.card_fin] using hc

def charge (U : Layout) (a e i g M : ℕ) := (M+1)*((M+1)*(M+1))*cost U a e i g M

theorem through_any (he : e ≤ i) {K : β} (f : ℤ → β)
    (hK : ∀ x y, f x = f y → U.plus H a i x = U.plus H a i y)
    (ha : ∀ x ∈ s, ∃ k ≤ M, line f M (X x) (Y x) k = K)
    (hd : ∀ x ∈ s, ∃ u ≤ M, ∃ v ≤ M, u ≠ v ∧ hit U H a i M (X x) (Y x) u v) :
    Few s (fun x => line (U.W H e) M (X x) (Y x)) (charge U a e i g M) := by
  let T := range (M+1) ×ˢ range (M+1) ×ˢ range (M+1)
  let p := fun (x : α) (z : ℕ × ℕ × ℕ) =>
    line f M (X x) (Y x) z.1 = K ∧ z.2.1 ≠ z.2.2 ∧ hit U H a i M (X x) (Y x) z.2.1 z.2.2
  have hc : T.card = (M+1)*((M+1)*(M+1)) := by simp [T]
  rw [charge,← hc]
  apply few_cases T p
  · intro x hx
    obtain ⟨k,hk,hf⟩ := ha x hx
    obtain ⟨u,hu,v,hv,hh⟩ := hd x hx
    exact ⟨(k,u,v),by simp [T,hk,hu,hv],hf,hh⟩
  rintro ⟨k,u,v⟩ ht r hr hp
  simp only [T,mem_product,mem_range,Nat.lt_succ_iff] at ht
  rcases r.eq_empty_or_nonempty with he'|⟨x,hx⟩
  · exact ⟨∅,by simp,by simp [he']⟩
  refine (h.restrict hr).through he ht.1 ht.2.1 ht.2.2 (hp x hx).2.1 ?_
    (fun x hx => (hp x hx).2.2)
  intro x hx y hy
  exact hK _ _ ((hp x hx).1.trans (hp y hy).1.symm)

end Lines
end Layout
end
end Erdos1183.Word
