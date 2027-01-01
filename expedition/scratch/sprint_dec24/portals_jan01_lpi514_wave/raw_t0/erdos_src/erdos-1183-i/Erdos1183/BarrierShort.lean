import Erdos1183.BarrierOrigin

/-! Stop before the end of a legal full ray, and erase up to
three sites previously observed on other rows. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}

theorem truncate (hc : 100 ≤ i) (hb : 1 ≤ (budget i:ℝ)) (hw : ℕ → ℝ)
    (hl : n ≤ m) (ht : m ≤ n+budget i*i)
    (hf : ∀ j, hw j ≤ 1)
    (ha : area i / 2 ≤ ∑ j : Fin m, hw j)
    (Z : Finset (Fin n)) (hz : Z.card ≤ 3) :
    area i/4 ≤ ∑ j ∈ univ \ Z, hw j := by
  have hn : (∑ j : Fin m, hw j) ≤ (∑ j : Fin n, hw j) + (budget i:ℝ)*i := by
    rw [Fin.sum_univ_eq_sum_range hw m,Fin.sum_univ_eq_sum_range hw n]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl
    rw [hd,sum_range_add]
    apply add_le_add le_rfl
    refine (sum_le_sum (fun j (_ : j ∈ range d) => hf (n+j))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range,mul_one]
    exact_mod_cast (show d ≤ budget i*i by omega)
  have hx : (∑ j ∈ Z, hw j) ≤ (3:ℝ) := by
    refine (sum_le_sum (fun j (_ : j ∈ Z) => hf j)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hz
  have he := sum_sdiff (subset_univ Z) (f := fun j => hw j.val)
  have hi : 100 ≤ (i:ℝ) := by exact_mod_cast hc
  have hs : (budget i:ℝ)*i + 3 ≤ area i/4 := by
    unfold area
    have hh : (100:ℝ) ≤ budget i*i :=
      (by norm_num : (100:ℝ) = 1*100).trans_le (mul_le_mul hb hi (by norm_num) (by positivity))
    nlinarith only [hh,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (budget i:ℝ)*i)]
  linarith only [he,hx,hn,ha,hs]

theorem short {u : Ray} (hr : u.Fits P S)
    (hn : u.n ≤ u.size P) (hu : u.size P ≤ u.n + budget u.i*u.i)
    (hl : r.Legal P S) (ho : P.Issued S n r) (ht : u.i < P.day n)
    (hg : assign (epoch P.B u.i) ≤ g) (w : Bool) (Z : Finset (Fin u.n)) (hz : Z.card ≤ 3) :
    area u.i/4 ≤ ∑ j ∈ univ \ Z, score P u.i g w r (u.point j) := by
  let a : Ray := {u with n := u.size P}
  have hf : a.Full P S :=
    ⟨⟨hr.active,hr.top,hr.band,hr.positive.trans_le hn,(hr.length _).late,
      hr.legal,hr.localize⟩,rfl⟩
  have hh := earned hf hl (ho a hf ht) hg w
  have hi := hf.nominal.large
  have hb : 1 ≤ (budget u.i:ℝ) := by
    have hp : 1 ≤ (u.i:ℝ) := by exact_mod_cast hr.ipos
    have hm : 4096*(u.i:ℝ) ≤ budget u.i := hf.nominal.mass
    linarith only [hp,hm]
  exact truncate (P.large.trans hr.active.le) hb (fun j => score P u.i g w r (u.point j)) hn hu
    (fun j => (score_range hi g P w r _).2) hh Z hz
end Barrier
end World
end
end Erdos1183
