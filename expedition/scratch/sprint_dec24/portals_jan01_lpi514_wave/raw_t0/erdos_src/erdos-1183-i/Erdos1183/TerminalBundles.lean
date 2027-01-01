import Erdos1183.TerminalCode
import Erdos1183.TerminalExposure

/-! A single actual direction makes the large-order and middle-order
enumeration unnecessary in the coded version of LOCAL. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {R D : ℕ}
variable {wt : α → ℕ} {Y X : Finset α} {code : Finset α → β}
variable {vec : Finset α → Fin R → ℚ}
variable {S B : Finset ℕ} {a d s r K M C A A' Q h g T : ℕ}

theorem CodeTests.actual (ht : CodeTests wt Y code vec D)
    (hb : starts wt a Y ⊆ B) (hx : X ⊆ Y) (hk : 0 < K)
    (hsize : bundleSize R D K ≤ X.card) :
    ∃ x ∈ X, ∃ b, row b (wt x) K ⊆ B := by
  obtain ⟨x,hm,b,hrow⟩ := ht.ap hx hk hsize
  refine ⟨x,hm,a+b,row_shift (b := a) ?_ hrow⟩
  intro z hz
  obtain ⟨Z,hZ,rfl⟩ := binary_sums.mp hz
  exact hb (mem_starts.mpr ⟨Z,hZ.trans hx,rfl⟩)

theorem CodeTests.bundles (ht : CodeTests wt Y code vec D)
    (hb : starts wt a Y ⊆ B) (hk : 0 < K) :
    Bundles wt Y B K (bundleSize R D K) := by
  intro X hx hsize
  obtain ⟨x,hm,b,hrow⟩ := ht.actual hb hx hk hsize
  exact ⟨{x},singleton_subset_iff.mpr hm,singleton_nonempty _,b,
    by simpa [weight] using hrow⟩

theorem Strip.compatible (hs : Strip S B d s r K M C A)
    (hM : 0 < M) (hQ : ∀ b, 0 < b → b ≤ C → b ∣ Q) (hh : Q*Q*r ≤ M*h)
    {x : ℕ} (hrow : row a x (M*K) ⊆ B) :
    d ∣ Q*x ∧ Q*(Q*x) ≤ h*d :=
  period_compatible hs.pos hM hQ hh (hs.stride hrow)
    (hs.horizontal_order ((row_sub (Nat.le_mul_of_pos_left _ hM)).trans hrow))

variable [Fintype α]

theorem CodeTests.incompatible (ht : CodeTests wt Y code vec D)
    (hb : starts wt a Y ⊆ B) (hs : Strip S B d s r K M C A)
    (hk : 0 < K) (hM : 0 < M) (hQ : ∀ b, 0 < b → b ≤ C → b ∣ Q)
    (hh : Q*Q*r ≤ M*h) (hy : Y ⊆ incompatible wt d Q h) :
    Y.card < bundleSize R D (M*K) := by
  by_contra! hsize
  obtain ⟨x,hx,_,hrow⟩ := ht.actual hb (Subset.refl _) (Nat.mul_pos hM hk) hsize
  exact (mem_incompatible.mp (hy hx)) (hs.compatible hM hQ hh hrow)

variable [PartialOrder α]

/-- The geometric code is needed only on antichains of one specified
size, and only when a common vertical row is actually exposed. -/
def CodedHorizontal (β : Type*) [DecidableEq β] (wt : α → ℕ) (S : Finset ℕ)
    (d Q h s r K M C A R D : ℕ) : Prop :=
  ∀ Y ⊆ incompatible wt d Q h, Anti Y → Y.card = bundleSize R D (M*K) →
    ∀ a, (∀ z ∈ starts wt a Y, row z d s ⊆ S) →
    ∃ B, starts wt a Y ⊆ B ∧ Strip S B d s r K M C A ∧
      ∃ (code : Finset α → β) (vec : Finset α → Fin R → ℚ), CodeTests wt Y code vec D

theorem CodedHorizontal.bound (ht : CodedHorizontal β wt S d Q h s r K M C A R D)
    (hs : ∀ I, IsIdeal I → weight wt I ∈ S)
    (hk : 0 < K) (hM : 0 < M) (hQ : ∀ b, 0 < b → b ≤ C → b ∣ Q)
    (hh : Q*Q*r ≤ M*h) : AntichainBound wt d Q h s (bundleSize R D (M*K)) := by
  intro H hf hh' Y hy ha hp
  by_contra! hge
  obtain ⟨X,hx,hsize⟩ := exists_subset_card_eq hge.le
  have ha' := ha.sub hx
  obtain ⟨a,hrows⟩ := expose_rows hs hf hh' ha' (hp.sub (Subset.refl _) hx)
  obtain ⟨B,hb,hstrip,code,vec,ht'⟩ := ht X (hx.trans hy) ha' hsize a hrows
  exact Nat.not_le_of_gt (ht'.incompatible hb hstrip hk hM hQ hh (hx.trans hy)) hsize.ge

theorem coded_estimate {F : Finset (Finset α)}
    (hr : Rules wt S d Q h g A T) (hheight : Q*Q ≤ h) (hneed : initialNeed Q T h ≤ 2*s)
    (hs : ∀ I, IsIdeal I → weight wt I ∈ S)
    (ht : CodedHorizontal β wt S d Q h s r K M C A' R D)
    (hk : 0 < K) (hM : 0 < M) (hQ : ∀ b, 0 < b → b ≤ C → b ∣ Q)
    (hh : Q*Q*r ≤ M*h)
    (hf : ∀ I ∈ F, Rich wt d (2*s) I) :
    Estimate wt d Q A (totalCost Q g T (bundleSize R D (M*K))) F :=
  local_estimate hr hheight hneed hs (ht.bound hs hk hM hQ hh) hf

end Erdos1183.Terminal
