import Erdos1183.TreeRealize
import Erdos1183.TreeManyScale

/-! The three deterministic row lengths, and how they compare to
the stopping threshold and the many-start cost. -/

namespace Erdos1183.Tree.Dyadic
open Finset Terminal Many

variable {B m n d e p k : ℕ}

theorem threshold_upper (B d m : ℕ) : threshold B d m ≤ 2*m :=
  Nat.mul_le_mul_left _ (Nat.div_le_self _ _)

theorem threshold_lower (hB : 0 < B) (hd : 0 < d) (he : 0 < e) (hm : e ≤ m)
    (hk : 24*sliceBase B d*3 ≤ e) :
    24*(units m e+1) ≤ threshold B d m := by
  have hv := (slice_base_bounds hB hd rfl rfl).2.1
  have hh := units_pay (t := 1) he hm hk
  rw [Nat.mul_right_comm] at hh
  exact ((Nat.le_div_iff_mul_le hv).mpr hh).trans (Nat.le_mul_of_pos_left _ (by decide))

namespace Profile
variable {F : Profile B}

def cutoff (F : Profile B) (n : ℕ) := Nat.log 2 n / F.stop

namespace Large
variable (h : F.Large n)
include h

theorem cut_small : F.cutoff n ≤ h.params.r :=
  (Nat.le_succ _).trans (units_mono F.positive.2.2.2.2.2.1 F.chain.2.2.2.2.2.2 _)

theorem cut_low (hB : 0 < B) (hm : Nat.log 2 m ≤ Nat.log 2 n) :
    F.cutoff m < threshold B F.R (Nat.log 2 n) := by
  have hv := (slice_base_bounds hB F.positive.2.2.2.2.2.1 rfl rfl).2.1
  have hs : sliceBase B F.R ≤ F.stop := by have := F.cut;omega
  have h₀ : sliceBase B F.R ≤ Nat.log 2 n := hs.trans h.enough.2.2.2.2.2.2.2
  have hi : F.cutoff m ≤ Nat.log 2 n / sliceBase B F.R :=
    (Nat.div_le_div_right hm).trans (Nat.div_le_div_left hs hv)
  have := Nat.div_pos h₀ hv
  unfold threshold
  omega


structure RowsFit (h a p : ℕ) : Prop where
  low : 24*(p+1) ≤ h+1
  high : h+1 ≤ 2^p
  room : 3*p ≤ a

theorem fine_rows (hB : 0 < B) :
    RowsFit (threshold B F.X (Nat.log 2 n)) h.params.a h.params.p := by
  have h₁ := threshold_lower hB F.positive.2.2.2.1 F.positive.2.2.2.2.1
    h.enough.2.2.2.2.2.1 F.starts
  have h₂ := h.params.reserve
  have h₃ := h.params.scales.fine
  refine ⟨h₁.trans (Nat.le_succ _),?_,by omega⟩
  exact (Nat.succ_le_succ (threshold_upper _ _ _)).trans (h.reserve_power.trans
    (two_mono (show h.params.r ≤ h.params.p by omega)))

theorem coarse_rows (hB : 0 < B) :
    RowsFit (threshold B F.U (Nat.log 2 n)) h.params.u h.params.b := by
  have h₁ := threshold_lower hB F.positive.1 F.positive.2.1 h.enough.2.2.1 F.row
  have h₂ := h.params.reserve
  have h₃ := h.params.scales.overlap
  have h₄ := h.params.scales.powers
  refine ⟨h₁.trans (Nat.le_succ _),?_,by omega⟩
  exact (Nat.succ_le_succ (threshold_upper _ _ _)).trans (h.reserve_power.trans
    (two_mono (show h.params.r ≤ h.params.b by omega)))

theorem margin (hk : (k+4)*F.c*F.c ≤ Nat.log 2 n) :
    (k+4)*(Nat.log 2 n+1) ≤ 2^h.params.a := by
  have h₁ : (k+4)*F.c ≤ h.params.a := units_many F.positive.2.2.1 hk
  have h₂ : Nat.log 2 n+1 ≤ F.c * h.params.a := units_low F.positive.2.2.1 _
  refine (Nat.mul_le_mul_left (k+4) h₂).trans ?_
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ h₁).trans (square_le_two_pow h.params.scales.fine_fit.large)

end Large
end Profile
end Erdos1183.Tree.Dyadic


