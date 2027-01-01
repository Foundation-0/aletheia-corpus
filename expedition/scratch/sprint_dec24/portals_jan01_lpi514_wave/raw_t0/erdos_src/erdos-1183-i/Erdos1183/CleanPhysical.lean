import Erdos1183.CleanAlphabet

/-!
Physical progressions have multiplicity at most two at every
ordinary table, even when the table belongs to a different epoch.
Every ordinary-trial alias implies a stale main symbol and, at
positive levels, a stale fast symbol.
-/
namespace Erdos1183.Near.Schedule.Phase
open Finset Erdos1183.Word Erdos1183.Growth
open scoped Classical
noncomputable section

variable {p : Phase} {i s M u v l m : ℕ} {S : Finset ℕ} {x y : S}

theorem key_eq : p.key S u l x = p.key S u l y ↔ p.name u l x.val = p.name u l y.val :=
  ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem lower_key (hu : u ≤ v) (hl : l ≤ m) (he : p.key S v m x = p.key S v m y) :
    p.key S u l x = p.key S u l y := key_eq.mpr (p.lower hu hl (key_eq.mp he))

structure Path (p : Phase) (S : Finset ℕ) (i s : ℕ) where
  site : Fin s → S
  first : ℕ
  step : ℕ
  seq : ∀ j, (site j).val = first + j.val*step
  band : p.book.Band i step
  length : ℕ
  fits : s ≤ length+1
  motion : p.book.Moving p.top i length

namespace Path
variable (a : p.Path S i s)

def token (j : Fin s) := (a.site j).val
def key (u l : ℕ) (j : Fin s) := p.key S u l (a.site j)
def letters : Symbols s (Set ℕ) (Set ℕ) :=
  ⟨p.main i ∘ a.token,fun l => p.fastName l ∘ a.token⟩

theorem unique : Function.Injective a.token := by
  intro j k he
  have hp : 0 < a.step := by exact_mod_cast a.band.pos
  rw [token,token,a.seq,a.seq] at he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel he))

theorem place_eq (j : Fin s) :
    p.place (a.token j) = p.place a.first + j.val*(a.step:ℤ) := by
  simp [place,token,a.seq,add_assoc]

theorem double (u l : ℕ) : Double (a.key u l) := by
  intro k
  let V := bucket univ (a.key u l) k
  have hp := a.motion.twice (f := p.book.W p.top (p.exacted u)) (le_refl i) a.band
    (fun _ _ h => Layout.w_plus h _ _) (p.place a.first) k.val.1
  change V.card ≤ 2
  rw [← card_image_of_injective V (Fin.val_injective (n := s))]
  refine (card_le_card ?_).trans hp
  intro j hj
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
  have hs := a.fits
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  rw [← a.place_eq]
  exact congrArg (fun y : p.Alphabet S u l => y.val.1) ((mem_filter.mp ht).2)

theorem refinement (hu : u ≤ v) (hl : l ≤ m) {j k : Fin s} (he : a.key v m j = a.key v m k) :
    a.key u l j = a.key u l k := lower_key hu hl he

theorem main {j : Fin s} {k : S} (he : a.key u l j = p.key S u l k) :
    a.letters.main j = p.main i k.val := p.to_main i (key_eq.mp he)

theorem label {j : Fin s} {k : S} (hl : 0 < l) (he : a.key u l j = p.key S u l k) :
    a.letters.fast l j = p.fastName l k.val := p.to_fast hl (key_eq.mp he)

theorem project_label (l : ℕ) {j : Fin s} {x : ℕ}
    (he : a.letters.fast l j = p.fastName l x) :
    p.book.W p.top 0 (p.place (a.token j)) = p.book.W p.top 0 (p.place x) ∧
      (channels l).literal s (p.fast+a.first,a.step) j = (channels l).symbol (p.fast+x) := by
  obtain ⟨hw,hf⟩ := p.fast_eq.mp he
  exact ⟨hw,by simpa [token,a.seq,Fast.Channel.literal,Fast.Channel.word,add_assoc] using hf⟩

end Path
end
end Erdos1183.Near.Schedule.Phase
