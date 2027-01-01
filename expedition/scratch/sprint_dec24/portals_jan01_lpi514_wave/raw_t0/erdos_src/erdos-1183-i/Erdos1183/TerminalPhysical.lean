import Erdos1183.TerminalSlotInput
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Assemble candidates for the physical differences and colour
coordinates. Division is used only as a map on a finite menu. The
identity gives the exact candidate on a genuine pair of sites. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {J : Type*} [Fintype J] {S : Finset ℕ} {k N n s l : ℕ}
variable {m D radix : J → ℕ} {c C : ℕ → Fin k → ℤ}
variable {g : J → ℕ → ℤ} {L : ℕ → ℤ} {A : ∀ j, ℕ → Fin (m j) → ℤ}
variable {E : J → Finset ℤ} {P : Correction S k N}

def signedRange (r : ℕ) : Finset ℤ := Icc (-(r:ℤ)) r

@[simp] theorem mem_signedRange {r : ℕ} {z : ℤ} :
    z ∈ signedRange r ↔ z.natAbs ≤ r := by
  rw [signedRange,mem_Icc]
  omega

@[simp] theorem card_signedRange (r : ℕ) : (signedRange r).card = 2*r+1 := by
  rw [signedRange,Int.card_Icc]
  omega

theorem Correction.apply_bound (P : Correction S k N)
    (hc : ∀ x ∈ S, ∀ i, (c x i).natAbs ≤ s) {x : ℕ} (hx : x ∈ S) (a : Fin k) :
    (P.apply c x a).natAbs ≤ N*s := by
  have hr : ∀ i, ((P.rel i).eval c a).natAbs ≤ 4*s := by
    intro i
    obtain ⟨hx,hy,hz,ht,-⟩ := P.valid i
    have h1 := hc _ hx a
    have h2 := hc _ hy a
    have h3 := hc _ hz a
    have h4 := hc _ ht a
    simp only [Quad.eval,Pi.sub_apply,Pi.add_apply]
    omega
  have hu : (∑ i, P.coeff x i * (P.rel i).eval c a).natAbs ≤
      (∑ i, (P.coeff x i).natAbs)*(4*s) := by
    rw [sum_mul]
    apply (Int.natAbs_sum_le _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hr i)
  have hv : ((P.d:ℤ)*c x a).natAbs ≤ P.d*s := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (hc x hx a)
  have he := Nat.mul_le_mul_right s (P.cost x hx)
  rw [Nat.add_mul,Nat.mul_comm 4,Nat.mul_assoc] at he
  simp only [Correction.apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  omega

theorem physical_palette (ht : ∀ j, SlotInput P C (radix j) (g j) (A j) (E j))
    (hid : PhysicalIdentity P C D g L) (hl : (S.image L).card ≤ l)
    (hn : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ n) :
    ∃ B : Finset ℤ, B.card ≤ (4*N+1)^Fintype.card J*(l*l) ∧
      (∀ z ∈ B, z.natAbs ≤ n) ∧
      ∀ x ∈ S, ∀ y ∈ S, C x = C y → slotVector A x = slotVector A y → (x:ℤ)-y ∈ B := by
  let F := Fintype.piFinset (fun _ : J => signedRange (2*N))
  let R := F ×ˢ (S.image L ×ˢ S.image L)
  let f : (J → ℤ) × ℤ × ℤ → ℤ := fun w =>
    ((∑ j, (D j:ℤ)*(w.1 j * radix j)) + (w.2.1-w.2.2)) / (P.d:ℤ)
  have hF : F.card = (4*N+1)^Fintype.card J := by
    simp only [F,Fintype.card_piFinset,card_signedRange,prod_const,card_univ]
    rw [show 2*(2*N)+1 = 4*N+1 by omega]
  have hR : R.card ≤ (4*N+1)^Fintype.card J*(l*l) := by
    rw [card_product,card_product,hF]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hl hl)
  refine ⟨(R.image f).filter (fun z => z.natAbs ≤ n),
    (card_filter_le _ _).trans (card_image_le.trans hR),fun _ hz => (mem_filter.mp hz).2,?_⟩
  intro x hx y hy hc ha
  have hv : ∀ j, A j x = A j y := fun j => funext fun i => congrFun ha ⟨j,i⟩
  choose u hu he using fun j => (ht j).difference x hx y hy hc (hv j)
  have hu' : u ∈ F := Fintype.mem_piFinset.mpr fun j => mem_signedRange.mpr (hu j)
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(u,L x,L y),mem_product.mpr
    ⟨hu',mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩⟩,?_⟩,hn _ hx _ hy⟩
  have hid' := hid _ hx _ hy hc
  simp_rw [he] at hid'
  have hd : (P.d : ℤ) ≠ 0 := by exact_mod_cast P.pos.ne'
  dsimp only [f]
  rw [← hid',Int.mul_ediv_cancel_left _ hd]

end Erdos1183.Terminal
