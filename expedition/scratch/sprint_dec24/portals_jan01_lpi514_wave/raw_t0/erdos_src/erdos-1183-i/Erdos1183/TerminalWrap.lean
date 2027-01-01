import Erdos1183.TerminalWordGuard
import Mathlib.Data.Int.ModEq

/-! Sparse horizontal displacement sets for vertical steps of
arbitrary size. Reduce modulo the local cutoff place and retain
just the possible representatives at the current radius. -/

namespace Erdos1183.Terminal.Neighbourhood
open Finset
open scoped Classical
noncomputable section

variable {D : Neighbourhood} {m n : ℕ} {x y : ℤ}

def wrap (D : Neighbourhood) (m : ℕ) : Neighbourhood where
  sets n := (signedRange (n*m)).filter fun x => ∃ y ∈ D.sets n, y ≡ x [ZMOD (m:ℤ)]
  zero n := mem_filter.mpr ⟨mem_signedRange.mpr (by simp),0,D.zero n,Int.ModEq.refl _⟩
  mono := by
    intro i j hij x hx
    obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_signedRange.mpr
      ((mem_signedRange.mp hx).trans (Nat.mul_le_mul_right _ hij)),y,D.mono hij hy,he⟩
  neg := by
    intro i x hx
    obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_signedRange.mpr (by simpa using mem_signedRange.mp hx),
      -y,D.neg hy,he.neg⟩
  add := by
    intro i j x y hx hy
    obtain ⟨hx,a,ha,he⟩ := mem_filter.mp hx
    obtain ⟨hy,b,hb,hf⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_signedRange.mpr ?_,a+b,D.add ha hb,he.add hf⟩
    rw [Nat.add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (mem_signedRange.mp hx) (mem_signedRange.mp hy))

theorem wrapped (hx : x.natAbs ≤ n*m) (hy : y ∈ D.sets n)
    (he : (m:ℤ) ∣ x-y) : x ∈ (D.wrap m).sets n :=
  mem_filter.mpr ⟨mem_signedRange.mpr hx,y,hy,Int.modEq_iff_dvd.mpr he⟩

theorem small_quotient (hm : 0 < m) (hx : x.natAbs ≤ n*m) :
    (x/(m:ℤ)).natAbs ≤ n := by
  have hh : (0:ℤ) < m := by exact_mod_cast hm
  have he : |x| ≤ (n:ℤ)*m := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hx
  have h1 : x/(m:ℤ) < (n:ℤ)+1 := by
    rw [Int.ediv_lt_iff_lt_mul hh,add_mul,one_mul]
    exact (le_abs_self _).trans_lt (he.trans_lt (by omega))
  have h2 : -(n:ℤ) ≤ x/(m:ℤ) := by
    rw [Int.le_ediv_iff_mul_le hh,neg_mul]
    exact (abs_le.mp he).1
  omega

theorem card_wrap (D : Neighbourhood) (n : ℕ) (hm : 0 < m) :
    ((D.wrap m).sets n).card ≤ (D.sets n).card*(2*n+1) := by
  let f (z : ℤ × ℤ) := z.1%(m:ℤ) + (m:ℤ)*z.2
  have hs : (D.wrap m).sets n ⊆ (D.sets n ×ˢ signedRange n).image f := by
    intro x hx
    obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
    have hq := small_quotient hm (mem_signedRange.mp hx)
    refine mem_image.mpr ⟨(y,x/(m:ℤ)),mem_product.mpr ⟨hy,mem_signedRange.mpr hq⟩,?_⟩
    exact (congrArg (· + (m:ℤ)*(x/(m:ℤ))) he).trans (Int.emod_add_mul_ediv x m)
  exact (card_le_card hs).trans (card_image_le.trans_eq (by rw [card_product,card_signedRange]))

end
end Erdos1183.Terminal.Neighbourhood
