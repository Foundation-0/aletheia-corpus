import Erdos1183.CleanJointAgreement

/-!
Each active question is read from the unchanged earlier bits.
Conditional on those bits, the resampling rectangle determines
all of the answers appearing in the product price.
-/
namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S H K : Finset ℕ} {A B D U i J g x y u l k : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {a : Y} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool} {v : ι} {w : ℕ → Bool}

variable [Fintype ι] [DecidableEq ι]

def outside (P : World) (J x : ℕ) (read : (ι → Bool) → Record) :=
  {f | pending P J x (read f) = true}

def other (P : World) (J : ℕ) (p : Pins ι Y) (b : Bank ι) (read : (ι → Bool) → Record)
    (x : ℕ) (f : ι → Bool) :=
  1 - (b (p.trial J (group J) x)).1 * ind (outside P J x read) f

def asked (P : World) (K : Finset ℕ) (J : ℕ) (read : (ι → Bool) → Record) (x : ℕ) :=
  {f | x ∈ K ∨ pending P J x (read f) = true}

namespace Combined
variable (h : Combined P S H K A B D U i J g)
    (hd : p.Decoded P S A B D U U r a b read)
    (hv : p.Valid P S A B D U U)
include h hd

omit [Fintype ι] [DecidableEq ι] in
theorem half (hx : x ∈ H) : (b (key p K i J x)).1 ≤ 1/2 := by
  rw [key]
  split
  · exact (hd.fair i h.start (h.seen.trans_le h.stop) x (h.legal hx)).le
  rw [hd.rate _ h.low h.bound _ le_rfl _ (h.legal hx),last_gate]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast root4_two J)

omit [Fintype ι] [DecidableEq ι] in
theorem quote (f : ι → Bool) :
    (∏ x ∈ H, (1 - (b (key p K i J x)).1 * ind (asked P K J read x) f)) =
      (1/2:ℝ)^K.card * ∏ x ∈ H \ K, other P J p b read x f := by
  rw [← prod_sdiff h.kept,mul_comm,← prod_const]
  congr 1
  · apply prod_congr rfl
    intro x hx
    have hm : f ∈ asked P K J read x := Or.inl hx
    rw [key,ite_eq_left hx,hd.fair i h.start (h.seen.trans_le h.stop) x (h.legal (h.kept hx)),
      ind_of_mem hm]
    norm_num
  apply prod_congr rfl
  intro x hx
  simp [other,key,asked,outside,(mem_sdiff.mp hx).2]

include hv

theorem sample :
    b.law.P {f | ∀ x ∈ H, (read f).shift P g U x = w x} ≤
      (1/2:ℝ)^K.card * b.law.E (fun f => ∏ x ∈ H \ K, other P J p b read x f) := by
  refine (active_lottery (h.injective hv) (fun _ => h.half hd) (asked P K J read) ?_).trans ?_
  · intro f f₁ h₁ f₂ h₂ x hx hm
    let Q := H.image (key p K i J)
    let z := renew (κ := fun _ : ι => Bool) Q f f₁
    let z' := renew (κ := fun _ : ι => Bool) Q f f₂
    have h₀ : off p H K i J z f := fun _ hn => renew_outside hn _ _
    have he : off p H K i J z z' := fun v hn =>
      (h₀ v hn).trans (renew_outside hn _ _).symm
    have hh (y) (hy : y ∈ H) : (read z).shift P g U y = (read z').shift P g U y :=
      (h₁ y hy).trans (h₂ y hy).symm
    have hk : x ∈ K ∨ pending P J x (read z) = true := by
      rw [h.unchanged_pending hd hv hx (h.static hv h₀)]
      exact hm
    have ht := h.all_eligible hv he hd hh hx hk
    simpa only [z,z',Q,renew_inside (mem_image_of_mem _ hx)] using ht
  rw [← Law.E_mul]
  exact (E_congr _ (h.quote hd)).le

end Combined

end
end Erdos1183.World.Scan
