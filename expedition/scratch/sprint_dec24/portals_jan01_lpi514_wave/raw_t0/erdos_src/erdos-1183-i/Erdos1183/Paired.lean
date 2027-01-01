import Erdos1183.Lift

/-! Common-midpoint pairs of integer observations. The algebra uses only
cross-product rounding bounds and a one-unit spread of the center sums. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


def delta (P x y : ℤ) : ℤ := x % P - y % P

theorem delta_bound {P W x y : ℤ} (hw : 0 < W)
    (he : modBin P W x = modBin P W y) :
    |delta P x y| ≤ W := by
  unfold modBin at he
  have hx := Int.emod_add_mul_ediv (x%P) W
  rw [he] at hx
  have hy := Int.emod_add_mul_ediv (y%P) W
  have h1 := Int.emod_lt_of_pos (x%P) hw
  have h2 := Int.emod_lt_of_pos (y%P) hw
  have h3 := Int.emod_nonneg (x%P) hw.ne'
  have h4 := Int.emod_nonneg (y%P) hw.ne'
  unfold delta
  rw [abs_le]
  constructor <;> omega

theorem emod_cast (P : ℕ) (x : ℤ) : ((x % P : ℤ) : ZMod P) = x := by
  rw [Int.emod_def]
  push_cast
  simp

theorem delta_cast (P : ℕ) (x y : ℤ) :
    (delta P x y : ZMod P) = (x : ZMod P) - y := by
  rw [delta,Int.cast_sub,emod_cast,emod_cast]

theorem cast_zero_small {P : ℕ} {n : ℤ}
    (h : (n : ZMod P) = 0) (hs : |n| < P) : n = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [Int.natAbs_natCast]
  rw [← Int.natCast_natAbs] at hs
  exact_mod_cast hs

structure Lengths (s : Finset α) (h : α → ℤ) (M : ℤ) : Prop where
  pos : ∀ i ∈ s, 0 < h i
  bound : ∀ i ∈ s, h i ≤ M
  ordered : StrictMonoOn h (s : Set α)

def diff (x y : α → ℤ) := fun i => x i - y i
def mid (x y : α → ℤ) := fun i => x i + y i
def cross (h f : α → ℤ) (i j : α) : ℤ := h i*f j - h j*f i

structure Carrier (s : Finset α) (h x y : α → ℤ) (M : ℤ) : Prop where
  slope : ∀ i ∈ s, ∀ j ∈ s, |cross h (diff x y) i j| ≤ 2*M
  center : ∀ i ∈ s, ∀ j ∈ s, |mid x y i - mid x y j| ≤ 1

def Nonresonant (P : ℕ) (F M W : ℤ) : Prop :=
  ∀ c z : ℤ, |c| ≤ 2*M → |z| ≤ 2*M*W → (z : ZMod P) = (F : ZMod P)*c → c = 0

variable {h x y f g : α → ℤ} {M W F : ℤ} {P : ℕ}

theorem Lengths.restrict {r : Finset α} (hh : Lengths s h M) (hr : r ⊆ s) :
    Lengths r h M :=
  ⟨fun i hi => hh.pos i (hr hi),fun i hi => hh.bound i (hr hi),
    hh.ordered.mono (Finset.coe_subset.mpr hr)⟩

theorem Lengths.cross_bound (hh : Lengths s h M) (hf : ∀ i ∈ s, |f i| ≤ W)
    (i : α) (hi : i ∈ s) (j : α) (hj : j ∈ s) : |cross h f i j| ≤ 2*M*W := by
  have one : ∀ a ∈ s, ∀ b ∈ s, |h a * f b| ≤ M*W := by
    intro a ha b hb
    rw [abs_mul,abs_of_pos (hh.pos a ha)]
    exact mul_le_mul (hh.bound a ha) (hf b hb) (abs_nonneg _) ((hh.pos a ha).le.trans (hh.bound a ha))
  exact (abs_sub _ _).trans ((add_le_add (one i hi j hj) (one j hj i hi)).trans_eq (by ring))

theorem projected_line (hh : Lengths s h M) (hf : ∀ i ∈ s, |f i| ≤ W)
    (hb : 2*M*W < P) (hg : OnLine s h g)
    (C : ZMod P) (he : ∀ i ∈ s, (f i : ZMod P) = C * (g i : ZMod P)) :
    OnLine s h f := by
  intro i hi j hj
  apply sub_eq_zero.mp
  refine cast_zero_small (P := P) ?_ ((hh.cross_bound hf i hi j hj).trans_lt hb)
  have e := congrArg (fun t : ℤ => (t : ZMod P)) (hg i hi j hj)
  simp only [Int.cast_mul] at e
  push_cast
  rw [he i hi,he j hj,mul_left_comm _ C,mul_left_comm (h j : ZMod P) C,e,sub_self]

theorem phase_line (hh : Lengths s h M) (hg : ∀ i ∈ s, ∀ j ∈ s, |cross h g i j| ≤ 2*M)
    (hf : ∀ i ∈ s, |f i| ≤ W)
    (he : ∀ i ∈ s, (f i : ZMod P) = (F : ZMod P) * (g i : ZMod P))
    (hn : Nonresonant P F M W) : OnLine s h g := by
  intro i hi j hj
  apply sub_eq_zero.mp
  apply hn _ _ (hg i hi j hj) (hh.cross_bound hf i hi j hj)
  unfold cross
  push_cast
  rw [he i hi,he j hj]
  ring

end
end Erdos1183.Row
