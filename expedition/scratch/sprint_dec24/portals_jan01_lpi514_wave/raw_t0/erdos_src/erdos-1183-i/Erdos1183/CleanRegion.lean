import Erdos1183.CleanAlphabet
import Erdos1183.WordLoad

/-!
At one assignment slab the high raw and joint observations are
fixed. A legal W key is determined by the single lower residue.
The cost of a positive prefix is no more than its fast period.
-/
namespace Erdos1183.Near.Schedule.Phase
open Finset Erdos1183.Word Erdos1183.Growth Erdos1183.Row
open scoped Classical
noncomputable section

variable {p : Phase} {u v l b : ℕ} {S : Finset ℕ} {x y : ℤ}

theorem read_low {d m B : ℕ} (hd : 0 < d) (hh : d*m ∣ B)
    (he : x ≡ y [ZMOD (B:ℤ)]) : Digits.read d m x = Digits.read d m y := by
  have h := he.of_dvd (Int.natCast_dvd_natCast.mpr hh)
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  have hy : y = x+(d:ℤ)*((m:ℤ)*k) := by
    rw [Nat.cast_mul,mul_assoc] at hk; omega
  rw [hy,Digits.read,Digits.read,Int.add_mul_ediv_left _ _ (by positivity)]
  simp

def Region (p : Phase) (S : Finset ℕ) (b : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, p.book.Agree p.top b 0 0 (p.place x) (p.place y)

theorem Region.same (h : p.Region S b) (hu : p.exacted u ≤ b)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (he : p.place x ≡ p.place y [ZMOD (p.book.D b:ℤ)]) :
    p.slow u x = p.slow u y := by
  have ht := h x hx y hy
  have hv (i) (hi : i < b) : p.book.val i (p.place x) = p.book.val i (p.place y) := by
    have hh := p.book.divides hi
    rw [p.book.next] at hh
    exact read_low (p.book.pos i) (dvd_trans (dvd_mul_right _ _) hh) he
  have hf (i) (hi : i < p.top) : p.book.fine i (p.place x) = p.book.fine i (p.place y) := by
    rcases lt_or_ge i b with hb|hb
    · exact (p.book.slot i).periodic (hv i hb)
    exact ht.fine i hb hi (Nat.zero_le _)
  refine Layout.w_eq.mpr ⟨ht.top,?_,fun i _ hi => (p.book.slot i).refine_main (hf _ hi),
    fun i _ hi _ => hf i hi,fun i _ _ h => hv i (h.trans_le hu)⟩
  intro i _ hi
  rcases lt_or_ge i b with hb|hb
  · have hh := p.book.divides hb
    rw [p.book.next] at hh
    exact read_low (Nat.mul_pos (p.book.pos i) (p.book.ppos i)) hh he
  exact ht.raw i hb hi

theorem Region.alphabet (h : p.Region S b) (hu : p.exacted u ≤ b) (l : ℕ) :
    Fintype.card (p.Alphabet S u l) ≤ p.book.D b * (channels l).period := by
  have hw : Few S (p.slow u) (p.book.D b) :=
    (Layout.few_residue p.place (p.book.pos b)).of_fibers
      (fun _ hx _ hy he => h.same hu hx hy he)
  have hf : Few S (p.extra l) (channels l).period := by
    have hk : Few S (fun x => (channels l).symbol (p.fast+x)) (channels l).period :=
      ⟨univ,by rw [card_univ]; exact (valid l).alphabet,fun _ _ => mem_univ _⟩
    refine hk.of_fibers ?_
    intro x _ y _ he
    simp [extra,he]
  rw [Fintype.card_coe]
  exact (hw.pair hf).card

end
end Erdos1183.Near.Schedule.Phase
