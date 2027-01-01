import Erdos1183.Paired

/-! Rounding an integer progression at an arbitrary digit place D. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

structure Edge (M : ℤ) where
  t : ℤ
  r : ℤ
  u : ℤ
  v : ℤ
  nonneg : 0 ≤ r
  strict : r < t
  limit : t ≤ M

namespace Edge

variable {M X Y D : ℤ}

def h (e : Edge M) := e.t-e.r
def c (e : Edge M) := e.t+e.r
def g (e : Edge M) := e.u-e.v
def w (e : Edge M) := e.u+e.v

theorem hpos (e : Edge M) : 0 < e.h := sub_pos.mpr e.strict
theorem hle (e : Edge M) : e.h ≤ M := (sub_le_self e.t e.nonneg).trans e.limit
theorem mpos (e : Edge M) : 0 < M := e.hpos.trans_le e.hle

theorem cspan (e f : Edge M) : |f.c-e.c| ≤ 2*M := by
  unfold c
  have := e.limit
  have := e.strict
  have := e.nonneg
  have := f.limit
  have := f.strict
  have := f.nonneg
  rw [abs_le]; constructor <;> omega

def Fits (e : Edge M) (D X Y : ℤ) : Prop :=
  (0 ≤ X+e.t*Y-D*e.u ∧ X+e.t*Y-D*e.u < D) ∧
  (0 ≤ X+e.r*Y-D*e.v ∧ X+e.r*Y-D*e.v < D)

def fromFloor (M X Y D r t : ℤ) (hr : 0 ≤ r) (he : r < t) (ht : t ≤ M) : Edge M :=
  ⟨t,r,(X+t*Y)/D,(X+r*Y)/D,hr,he,ht⟩

theorem fits_floor {r t : ℤ} (hd : 0 < D) (hr : 0 ≤ r) (he : r < t) (ht : t ≤ M) :
    (fromFloor M X Y D r t hr he ht).Fits D X Y := by
  simp only [Fits,fromFloor,← Int.emod_def]
  exact ⟨⟨Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd⟩,
    ⟨Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd⟩⟩

variable {e f : Edge M}

theorem Fits.dpos (h : e.Fits D X Y) : 0 < D := h.1.1.trans_lt h.1.2

theorem Fits.gerr (h : e.Fits D X Y) : |D*e.g - e.h*Y| ≤ D := by
  unfold g Edge.h
  rw [abs_le]
  constructor <;> linarith only [h.1.1,h.1.2,h.2.1,h.2.2]

theorem Fits.werr (h : e.Fits D X Y) :
    0 ≤ 2*X+e.c*Y-D*e.w ∧ 2*X+e.c*Y-D*e.w < 2*D := by
  unfold c w
  constructor <;> linarith only [h.1.1,h.1.2,h.2.1,h.2.2]

theorem Fits.slope (a : e.Fits D X Y) (b : f.Fits D X Y) :
    |e.h*f.g - f.h*e.g| ≤ 2*M := by
  apply le_of_mul_le_mul_left _ a.dpos
  rw [← abs_of_pos a.dpos, ← abs_mul,abs_of_pos a.dpos]
  rw [show D * (e.h*f.g-f.h*e.g) = e.h*(D*f.g-f.h*Y)-f.h*(D*e.g-e.h*Y) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos e.hpos,abs_of_pos f.hpos]
  have hh := mul_le_mul e.hle b.gerr (abs_nonneg _) e.mpos.le
  have hh' := mul_le_mul f.hle a.gerr (abs_nonneg _) f.mpos.le
  linarith only [hh,hh']

theorem Fits.center (a : e.Fits D X Y) (b : f.Fits D X Y) (hc : e.c = f.c) :
    |e.w-f.w| ≤ 1 := by
  have h := a.werr
  rw [hc] at h
  have h1 := b.werr
  have he : |e.w-f.w| < 2 := by
    rw [abs_lt]
    constructor <;> apply lt_of_mul_lt_mul_left _ a.dpos.le <;>
      linarith only [h.1,h.2,h1.1,h1.2]
  omega

theorem Fits.mixed (a : e.Fits D X Y) (b : f.Fits D X Y) :
    |e.h*(f.w-e.w) - (f.c-e.c)*e.g| ≤ 4*M := by
  have hw : |D*(f.w-e.w)-(f.c-e.c)*Y| ≤ 2*D := by
    rw [abs_le]
    constructor <;> linarith only [a.werr.1,a.werr.2,b.werr.1,b.werr.2]
  apply le_of_mul_le_mul_left _ a.dpos
  rw [← abs_of_pos a.dpos, ← abs_mul,abs_of_pos a.dpos]
  rw [show D * (e.h*(f.w-e.w)-(f.c-e.c)*e.g) =
     e.h*(D*(f.w-e.w)-(f.c-e.c)*Y) - (f.c-e.c)*(D*e.g-e.h*Y) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos e.hpos]
  have hh := mul_le_mul e.hle hw (abs_nonneg _) e.mpos.le
  have hh' := mul_le_mul (e.cspan f) a.gerr (abs_nonneg _) (by have := e.mpos; omega)
  linarith only [hh,hh']

end Edge
end
end Erdos1183.Row
