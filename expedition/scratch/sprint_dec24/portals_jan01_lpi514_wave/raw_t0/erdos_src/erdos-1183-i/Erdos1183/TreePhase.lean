import Erdos1183.TreeSlow
import Erdos1183.TreeRead

/-! Primitive filters for a remote row. Their size is bounded before
testing any signs, including all temporal pairs and horizontal starts. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal Terminal.Giant Incoming Row Slot
open scoped Classical BigOperators

variable {M : ℤ} {V : Channel M} {Y n e j x y d r : ℕ} {v : RunRow}

def Fast (V : Channel M) (Y n : ℕ) (p : Erdos1183.Angle.Pair) :=
  joint V.b V.L V.B (p.v/(V.D:ℤ)) = joint V.b V.L V.B (p.u/(V.D:ℤ)) ∧
  (V.D:ℤ)*(Y*V.B) < ((n:ℤ)+V.D)*|V.speed p|

noncomputable def starts (V : Channel M) (Y n : ℕ) (a : ℕ × ℕ) :=
  (range n).filter fun j => Fast V Y n (reading (a.1+j) (a.2+j))

noncomputable def phase (V : Channel M) (Y n : ℕ) (v : RunRow) :=
  (v.sites 0 ×ˢ v.sites 0).biUnion (starts V Y n)

theorem starts_count (h : Margin V Y) (n : ℕ) (a : ℕ × ℕ) :
    (starts V Y n a).card * Y ≤ 128*n := by
  let T := (starts V Y n a).image (fun i : ℕ => (i:ℤ))
  have hn : ∀ i ∈ starts V Y n a, i < n :=
    fun _ hi => mem_range.mp (mem_filter.mp hi).1
  have hs : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ (n:ℤ) := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := hn _ hi
    have := hn _ hj
    rw [abs_le]
    omega
  have ht : ∀ x ∈ T, Excess V.b V.D V.L V.B n Y a.1 a.2 x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have he : shifted a.1 a.2 i = reading (a.1+i) (a.2+i) := by
      unfold shifted reading
      push_cast
      rw [add_comm (i:ℤ), add_comm (i:ℤ)]
    change Fast V Y n (shifted a.1 a.2 i)
    rw [he]
    exact (mem_filter.mp hi).2
  have he := excess_count V.control.toTame (H := 1) (Int.natCast_nonneg n)
    (by decide) (by simp) V.pos (by exact_mod_cast h.scale) h.upper hs ht
  have hf : T.card = (starts V Y n a).card :=
    card_image_of_injective _ (fun _ _ he => Int.ofNat_inj.mp he)
  rw [hf,show 16+112*(1:ℤ)=128 by decide] at he
  exact_mod_cast he



theorem phase_count (h : Margin V Y) (n : ℕ) (hv : 0 < v.step) :
    (phase V Y n v).card * Y ≤ (v.gaps+1)^2 * (128*n) := by
  let I := v.sites 0 ×ˢ v.sites 0
  have hs : I.card = (v.gaps+1)^2 := by
    rw [card_product,RunRow.sites,row_card hv,pow_two]
  unfold phase
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul,← hs]
  have hh : (∑ i ∈ I, (starts V Y n i).card*Y) ≤ ∑ _i ∈ I,128*n :=
    sum_le_sum fun i _ => starts_count h n i
  simpa only [sum_const,smul_eq_mul] using hh

theorem role (hx : x ∈ v.sites j) : ∃ a ∈ v.sites 0, a+j=x := by
  obtain ⟨i,hi,rfl⟩ := RunRow.mem_sites.mp hx
  exact ⟨_,RunRow.mem_sites.mpr ⟨i,hi,rfl⟩,by omega⟩

theorem slow_of_out (hj : j < n) (hx : x ∈ v.sites j) (hy : y ∈ v.sites j)
    (ha : Alias V (reading x y)) (hp : j ∉ phase V Y n v) :
    Slow V Y n (reading x y) := by
  refine ⟨ha,le_of_not_gt fun hh => hp ?_⟩
  obtain ⟨a,hu,rfl⟩ := role hx
  obtain ⟨b,hw,rfl⟩ := role hy
  exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨hu,hw⟩,
    mem_filter.mpr ⟨mem_range.mpr hj,ha.agree,hh⟩⟩

theorem phase_cost (h : Margin V Y) (hv : 0 < v.step)
    (hY : 256*(v.gaps+1)^2*2^(r+d) ≤ Y)
    (hn : 2*(Nat.sqrt n+1)*2^(r+d) ≤ n) :
    allowance (phase V Y n v) n*2^(r+d) ≤ n := by
  have hp := (Nat.mul_le_mul_left (phase V Y n v).card hY).trans (phase_count h n hv)
  have ht : 2*(phase V Y n v).card*2^(r+d) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 128*(v.gaps+1)^2 by positivity)
    linarith only [hp]
  unfold allowance
  rw [Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_assoc] at ht
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at hn
  omega

end Erdos1183.Tree.Remote


