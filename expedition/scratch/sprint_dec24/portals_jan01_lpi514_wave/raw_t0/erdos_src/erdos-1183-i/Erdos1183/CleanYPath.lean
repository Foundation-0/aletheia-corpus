import Erdos1183.CleanYDeck
import Erdos1183.CleanYBuild

/-!
An opening path of band i has at most two sites in a common coarse
part. The proof uses the actual moving digit at cut b, prior to any
choices of kernels or earlier words.
-/
namespace Erdos1183.Near.Schedule.Phase.Path
open Finset Law Growth Growth.Time Remote Erdos1183.Word
open scoped Classical
noncomputable section

variable {G Ω : Type*} {J n H b i s : ℕ} {S : Finset ℕ} {p : Phase}
  (a : p.Path S i s)

theorem high_double (hb : b ≤ i) (u : ℕ) :
    Double (p.roof b ∘ a.key u 0) := by
  intro t
  let V := bucket univ (p.roof b ∘ a.key u 0) t
  change V.card ≤ 2
  rcases V.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  have hs (j : Fin s) (hj : j ∈ V) : p.high u b (a.token j) = t :=
    (p.roof_key b (a.site j) (u := u)).symm.trans (mem_filter.mp hj).2
  let f := p.book.key p.top b 0 (p.exacted u)
  have hf := a.motion.twice (f := f) hb a.band (fun _ _ he => Layout.key_eq.mpr
    ((Layout.key_eq.mp he).mono le_rfl (Nat.zero_le _) (Nat.zero_le _)))
    (p.place a.first) (f (p.place (a.token x)))
  rw [← card_image_of_injective V (Fin.val_injective (n := s))]
  refine (card_le_card ?_).trans hf
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  have hl := a.fits
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  rw [← a.place_eq]
  exact Layout.key_eq.mpr (p.high_eq.mp ((hs _ hk).trans (hs _ hx).symm))

def opening [Fintype G] (groups : Dyadic G J n) (v : Growth.Design.Kit H)
    (hv : p.book = v.book) (hz : Near.Opening.Ready J) (he : p.start J ≤ J)
    (hi : i ≤ 2*J) (hs : Scale J i s (budget i)) (word target : Ω → Word s) :
    (groups.plane v hv hz he S).Row Ω (Set ℕ) where
  size := s
  height := i
  short := hi
  scale := hs
  key := a.key J 0
  main := a.letters.main
  double := a.high_double ((Nat.div_le_self J 16).trans hs.epoch) J
  word := word
  target := target

end
end Erdos1183.Near.Schedule.Phase.Path
