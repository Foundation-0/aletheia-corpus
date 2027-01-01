import Erdos1183.Paired

/-! Reduction of the linear and raw readings on common-midpoint pairs. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


variable {r : Finset α} {h x y : α → ℤ} {P : ℕ} {A M W : ℤ}

theorem FlatOn.even (hr : FlatOn s r h) {f : α → ℤ} (hf : OnLine s h f)
    {i j : α} (hi : i ∈ r) (hj : j ∈ r) : (2 : ℤ) ∣ f i - f j :=
  Int.modEq_iff_dvd.mp (hr.2 f hf j hj i hi)

theorem Carrier.same_center (hc : Carrier s h x y M) (hr : FlatOn s r h)
    (hg : OnLine s h (diff x y))
    {i j : α} (hi : i ∈ r) (hj : j ∈ r) : mid x y i = mid x y j := by
  have h1 := hr.2 _ hg i hi j hj
  have h2 := abs_le.mp (hc.center i (hr.1 hi) j (hr.1 hj))
  unfold diff at h1
  unfold mid at h2 ⊢
  omega

theorem raw_track (hc : Carrier s h x y M)
    (hr : FlatOn s r h) (hp : 0 < P) (hb : 2*M < P)
    (he : ∀ i ∈ s, x i % P = y i % P) :
    Track r (fun i => x i % P) 0 := by
  have hd : ∀ i ∈ s, (P:ℤ) ∣ diff x y i :=
    fun i hi => Int.modEq_iff_dvd.mp (he i hi).symm
  have hg : OnLine s h (diff x y) := by
    intro i hi j hj
    apply sub_eq_zero.mp
    refine cast_zero_small (P := P) ?_ ((hc.slope i hi j hj).trans_lt hb)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_sub (dvd_mul_of_dvd_right (hd j hj) _) (dvd_mul_of_dvd_right (hd i hi) _)
  let g (i : α) := diff x y i / P
  have heq : ∀ i ∈ s, (P : ℤ) * g i = diff x y i :=
    fun i hi => Int.mul_ediv_cancel' (hd i hi)
  have hn : (P:ℤ) ≠ 0 := by omega
  have hl : OnLine s h g := by
    intro i hi j hj
    apply mul_left_cancel₀ hn
    rw [mul_left_comm,mul_left_comm (P:ℤ) (h j),heq i hi,heq j hj,hg i hi j hj]
  apply track_const
  intro i hi j hj
  obtain ⟨u,hu⟩ := hr.even hl hj hi
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u,?_⟩
  have h1 := hc.same_center hr hg hi hj
  have h2 := heq i (hr.1 hi)
  have h3 := heq j (hr.1 hj)
  unfold mid at h1
  unfold diff at h2 h3
  linarith only [h1,h2,h3,congrArg ((P:ℤ)*·) hu]

def linDelta (P : ℕ) (A : ℤ) (x y : α → ℤ) (i : α) :=
  delta P (A*x i) (A*y i)

theorem linDelta_cast (P : ℕ) (A : ℤ) (x y : α → ℤ) (i : α) :
    (linDelta P A x y i : ZMod P) = (A : ZMod P) * (diff x y i : ZMod P) := by
  rw [linDelta,delta_cast,diff,Int.cast_sub,Int.cast_mul,Int.cast_mul,mul_sub]

theorem linear_track (hh : Lengths s h M) (hc : Carrier s h x y M)
    (hr : FlatOn s r h) (hg : OnLine s h (diff x y))
    (hw : 0 < W) (hl : W ≤ P) (hb : 2*M*W < P) (hp : Nat.Coprime 2 P)
    (he : ∀ i ∈ s, modBin P W (A*x i) = modBin P W (A*y i)) :
    Track r (fun i => modBin P W (A*x i)) 8 := by
  let f := linDelta P A x y
  have hf : ∀ i ∈ s, |f i| ≤ W := fun i hi => delta_bound hw (he i hi)
  have ht : OnLine s h f := projected_line hh hf hb hg A (fun i _ => linDelta_cast P A x y i)
  apply Bend.modBin_scaled (k := 1) (ht.restrict hr.1).bend (hh.restrict hr.1).ordered
    (by omega) (by decide : 0 < 2) hp hw hl
  · intro i hi j hj
    have hc' := hc.same_center hr hg hi hj
    have hd : A * diff x y i - A * diff x y j = (2:ℤ)*(A*x i-A*x j) := by
      unfold mid at hc'
      unfold diff
      linarith only [congrArg (A*·) hc']
    change ((linDelta P A x y i - linDelta P A x y j : ℤ) : ZMod P) =
      ((↑(2:ℕ)*(A*x i-A*x j) : ℤ) : ZMod P)
    rw [Int.cast_sub,linDelta_cast,linDelta_cast,← Int.cast_mul,← Int.cast_mul,
      ← Int.cast_sub,hd]
    norm_num
  · exact fun _ hi _ hj => hr.even ht hi hj
  · intro i hi j hj
    have h1 := abs_le.mp (hf i (hr.1 hi))
    have h2 := abs_le.mp (hf j (hr.1 hj))
    norm_num
    omega

end
end Erdos1183.Row
