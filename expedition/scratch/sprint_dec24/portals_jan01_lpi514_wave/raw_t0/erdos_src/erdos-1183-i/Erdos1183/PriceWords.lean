import Erdos1183.PriceReal

/-! All five aggregate bounds reduce to three deterministic slow
reading counts. The price for five old hits needs no suffix except
for an actual promotion. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

open Erdos1183.Word.Layout.Rows

structure SlowFees (U : Word.Layout) (a e i g M : ℕ) : Prop where
  fresh : ∀ n ≤ 4*2^i, Bits (freshOverhead U a e i g M n) (budget i/1024)
  coarse : ∀ n ≤ 4*2^i, Bits (repeatCost U a e i g M n) (budget i*i)
  fine : ∀ n ≤ 4*2^i, Bits (fineCost U a e i g M n) (tiny i)

variable {U : Word.Layout} {g M Q : ℕ}

theorem Priced.thresholds (v : Priced i) (h : SlowFees U a e i g M) (hq : ListRoom i Q) :
    Thresholds U a e i g M Q (burst i) := by
  have ht := v.tags _ hq
  have he := v.extra _ hq
  have ha := v.lower
  have hb := v.small
  have hc := v.upper
  have hd := v.mass
  have hf : budget i ≤ budget i*i := Nat.le_mul_of_pos_right _ v.pos
  refine ⟨v.ratio,v.bits_pos,by exact_mod_cast v.room_nat,v.tail,?_,?_,?_,?_,?_⟩
  · intro n _ hn
    have hu := (he.mul (h.fresh n hn)).mul (v.anchor hn)
    have hh := hu.mono (show 3*trim i + budget i/1024 + tiny i ≤ bits i by unfold bits; omega)
    exact_mod_cast hh.le
  · intro n _ hn
    have hu := ((ht.mul (h.fresh n hn)).mul v.full).mul (Bits.refl (bits i+1))
    have hh := hu.mono (show tiny i+budget i/1024+budget i*i+(bits i+1) ≤
        8*budget i*i by rw [mul_assoc 8]; unfold bits; omega)
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using v.coarse hh
  · intro n _ hn
    have hu := (he.mul (h.coarse n hn)).mul v.full
    exact v.coarse (hu.mono (by rw [mul_assoc 8]; omega))
  · intro n l _ hn _ hl
    have hu := (ht.mul (h.fine n hn)).mul (v.five hn hl)
    exact v.fine (hu.mono (by omega))
  · intro n _ hn
    have hu := ((he.mul (h.fine n hn)).mul
      (v.five hn (Nat.le_succ _))).mul ((Bits.nat i).pow 2)
    have hh := hu.mono (show 3*trim i+tiny i+tiny i+i*2 ≤ 7*trim i by omega)
    simpa only [Nat.cast_mul,Nat.cast_pow] using v.extra_exp hh
end
end Erdos1183.Growth
