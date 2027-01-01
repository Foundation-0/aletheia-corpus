import Erdos1183.LinearPair

/-! The quadratic bin on a matched pair needs a second, shared parity split.
The lifted value at the positive end is twice the difference of the endpoint
squares plus the squared displacement, up to a constant and a factor four. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


variable {r t : Finset α} {h x y Q : α → ℤ} {P : ℕ} {F M W : ℤ}

def quadDelta (P : ℕ) (F : ℤ) (x y : α → ℤ) (i : α) :=
  delta P (F*x i^2) (F*y i^2)

omit [LinearOrder α] in
theorem quadDelta_cast (P : ℕ) (F : ℤ) (x y : α → ℤ) (i : α) :
    (quadDelta P F x y i : ZMod P) =
    ((F * mid x y i : ℤ) : ZMod P) * (diff x y i : ZMod P) := by
  rw [quadDelta,delta_cast,mid,diff]
  push_cast
  ring

omit [LinearOrder α] in
theorem quad_identity {i : α} (hq : (Q i : ZMod P) = ((F * (diff x y i)^2 : ℤ) : ZMod P)) :
    ((2*quadDelta P F x y i + Q i : ℤ) : ZMod P) =
      ((4*(F*x i^2) - F*(mid x y i)^2 : ℤ) : ZMod P) := by
  rw [Int.cast_add,Int.cast_mul,quadDelta_cast,hq,mid,diff]
  push_cast
  ring

theorem quadratic_track (hh : Lengths s h M) (hc : Carrier s h x y M)
    (hr : FlatOn s r h) (ht : FlatOn r t h) (hg : OnLine s h (diff x y))
    (hw : 0 < W) (hl : W ≤ P) (hb : 2*M*W < P) (hp : Nat.Coprime 4 P)
    (he : ∀ i ∈ s, modBin P W (F*x i^2) = modBin P W (F*y i^2))
    (hq : ∀ i ∈ t, (Q i : ZMod P) = ((F * (diff x y i)^2 : ℤ) : ZMod P))
    (hn : ∀ i ∈ t, 0 ≤ Q i ∧ Q i ≤ W)
    (hd : ∀ i ∈ t, ∀ j ∈ t, (4:ℤ) ∣ Q i-Q j)
    (hcq : Bend t h Q) :
    Track t (fun i => modBin P W (F*x i^2)) 12 := by
  rcases r.eq_empty_or_nonempty with h0|⟨a,ha⟩
  · have hz : t = ∅ := Finset.Subset.antisymm (by rw [← h0]; exact ht.1) (empty_subset _)
    subst t
    exact (track_const (by simp)).mono (Nat.zero_le _)
  let f := quadDelta P F x y
  have hf : ∀ i ∈ r, |f i| ≤ W := fun i hi => delta_bound hw (he i (hr.1 hi))
  have ht' := hh.restrict hr.1
  have hl' : OnLine r h f := by
    refine projected_line ht' hf hb (hg.restrict hr.1) ((F * mid x y a : ℤ) : ZMod P) ?_
    intro i hi
    rw [← hc.same_center hr hg hi ha]
    exact quadDelta_cast P F x y i
  have hq' := ((hl'.restrict ht.1).bend.scale (by decide : (0:ℤ) ≤ 2)).add hcq
  apply Bend.modBin_scaled (k := 2) hq' (ht'.restrict ht.1).ordered
    (by omega) (by decide : 0 < 4) hp hw hl
  · intro i hi j hj
    have hu := hc.same_center hr hg (ht.1 hi) (ht.1 hj)
    rw [Int.cast_sub,quad_identity (hq i hi),quad_identity (hq j hj),hu]
    push_cast
    ring
  · intro i hi j hj
    obtain ⟨u,hu⟩ := ht.even hl' hi hj
    obtain ⟨v,hv⟩ := hd i hi j hj
    refine ⟨u+v,?_⟩
    norm_num
    linarith only [hu,hv]
  · intro i hi j hj
    have h1 := abs_le.mp (hf i (ht.1 hi))
    have h2 := abs_le.mp (hf j (ht.1 hj))
    have h3 := hn i hi
    have h4 := hn j hj
    norm_num
    omega

end
end Erdos1183.Row
