import Erdos1183.WordFrequency

/-! The fast period is tested on one lower slot after the other
digits have been fixed. It is enough to know a global upper bound
on the number of allowed residues for the start. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits


def Pane.Mixes (A : Pane) (R : ℕ) : Prop :=
  ∀ (B : Fin A.m → ℕ) (F : ZMod R → ZMod R), Function.Injective F →
    ∀ T : Finset (ZMod R), (hitList A.b A.L B F T).card * R ≤ T.card * (A.q^2 * A.count)

theorem Pane.Fits.mixes {a m L w R z : ℕ} [NeZero R] {banned : Finset ℕ}
    {S : Data a m L w R banned} (h : Pane.Fits S z)
    (ha : 512 ≤ a) (hm : 2^m ≤ a) (hl : L ≤ a) : h.pane.Mixes R :=
  fun B _ hf T => S.count ha hm h.hL hl B hf T

theorem affine_injective {D R : ℕ} (h : D.Coprime R) (z : ZMod R) :
    Function.Injective (fun x => z+(D:ZMod R)*x) := by
  intro x y he
  have hh : (D:ZMod R)*x = D*y := add_left_cancel he
  have he' := congrArg (fun v : ZMod R => v*(D:ZMod R)⁻¹) hh
  rw [mul_right_comm,ZMod.coe_mul_inv_eq_one _ h,one_mul,
    mul_right_comm,ZMod.coe_mul_inv_eq_one _ h,one_mul] at he'
  exact he'

theorem scale_map {α β : Type*} [DecidableEq β] {s : Finset α} (F : α → β) {k l : ℕ}
    (h : ∀ b ∈ s.image F, (s.filter fun x => F x = b).card*k ≤ l) :
    s.card*k ≤ (s.image F).card*l := by
  calc
    _ = ∑ b ∈ s.image F, (s.filter fun x => F x = b).card*k := by
      rw [← sum_mul,← card_eq_sum_card_image F s]
    _ ≤ ∑ _ ∈ s.image F, l := sum_le_sum h
    _ = _ := by simp

namespace Layout
open Rows
variable {U : Layout} {a i k v R K r : ℕ} {s t : Finset ℤ} {T : Finset (ZMod R)}

namespace Window
variable (h : U.Window a i v s)

include h

theorem lift_slot (hk : k < i) (ha : a ≤ k)
    (hunit : (U.D k).Coprime R) (hm : (U.slot k).Mixes R)
    (ht : t ⊆ s) (hf : Fixed t (U.record a i k)) (hs : ∀ x ∈ t, (x:ZMod R) ∈ T) :
    t.card * R ≤ T.card * ((U.slot k).q^2 * (U.slot k).count) := by
  rcases t.eq_empty_or_nonempty with h0|⟨z,hz⟩
  · simp [h0]
  let A := U.slot k
  let B := Slot.coarse A.b A.L (A.residue (U.Q k z))
  let f (x : ℤ) := A.residue (U.Q k x)
  let y := z-(U.D k:ℤ)*U.val k z
  let F := fun x : ZMod R => (y:ZMod R)+(U.D k:ZMod R)*x
  have hcast (x : ℤ) : (f x : ℤ) = U.val k x := A.cast_residue _
  have hp : t.card ≤ (hitList A.b A.L B F T).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have he := h.single hk (ht hx) (ht hz) (hf x hx z hz)
      have hx' : y+(U.D k:ℤ)*(f x:ℤ) = x := by
        rw [hcast]
        unfold diff at he
        unfold y; linarith only [he]
      have he' : F (f x) = (x:ZMod R) := by
        have := congrArg (fun w : ℤ => (w:ZMod R)) hx'
        simpa only [F,Int.cast_add,Int.cast_mul,Int.cast_natCast] using this
      refine mem_filter.mpr ⟨mem_range.mpr (A.residue_lt _),?_,he'.symm ▸ hs x hx⟩
      exact (h.control _ hk.le).toProper.same (h.coarse k ha hk.le _ (ht hx) _ (ht hz))
    · intro x hx y hy he
      have hh := h.single hk (ht hx) (ht hy) (hf x hx y hy)
      rw [diff,← hcast,← hcast,he,sub_self,mul_zero] at hh
      exact sub_eq_zero.mp hh
  exact (Nat.mul_le_mul_right _ hp).trans (hm B F (affine_injective hunit _) T)

theorem modular [NeZero R] (hk : k < i) (ha : a ≤ k)
    (hunit : (U.D k).Coprime R) (hm : (U.slot k).Mixes R)
    (hs : ∀ x ∈ s, (x:ZMod R) ∈ T) (ht : T.card * r ≤ K * R) :
    s.card*r * factor U i v ≤ U.invoice a i * (K*(U.slot k).q^2) * (v*U.D i) := by
  apply h.price
  have hc := h.record_few ha
  have hy : s.card * R ≤ (s.image (U.record a i k)).card *
      (T.card*((U.slot k).q^2*(U.slot k).count)) := by
    apply scale_map (U.record a i k)
    intro b _
    exact h.lift_slot hk ha hunit hm (filter_subset _ _)
      (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      (fun x hx => hs _ (mem_filter.mp hx).1)
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos R)
  rw [mul_right_comm s.card]
  have hx := Nat.mul_le_mul_right r (hy.trans (Nat.mul_le_mul_right _ hc.card))
  rw [← U.other_mul hk]
  refine hx.trans ?_
  calc
    _ = (T.card*r)*((s.image (U.Q i)).card * (U.D a*U.other i k) *
      ((U.slot k).q^2*(U.slot k).count)) := by ring
    _ ≤ (K*R)*((s.image (U.Q i)).card * (U.D a*U.other i k) *
      ((U.slot k).q^2*(U.slot k).count)) := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

end Window
end Layout
end
end Erdos1183.Word
