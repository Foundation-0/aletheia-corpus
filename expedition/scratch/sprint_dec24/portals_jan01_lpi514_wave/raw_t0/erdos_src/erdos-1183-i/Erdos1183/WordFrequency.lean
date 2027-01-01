import Erdos1183.WordQuot

/-! The raw and main fields suffice for the frequency estimate.
Below a they are allowed to be completely unobserved. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout
open Rows
variable {U : Layout} {a i j k v H : ℕ} {s t : Finset ℤ} {x y : ℤ}


structure Window (U : Layout) (a i v : ℕ) (s : Finset ℤ) : Prop where
  low : a ≤ i
  pos : 0 < v
  span : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ ((2*v:ℕ):ℤ)*U.D i
  high : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ (2:ℤ)*U.D (i+1)
  control : ∀ j ≤ i, (U.slot j).Sparse
  read : ∀ j, a ≤ j → j ≤ i → Fixed s (U.raw j)
  coarse : ∀ j, a ≤ j → j ≤ i → Fixed s (U.rough j)

theorem Window.of_key (ha : a ≤ i) (hi : i < H) (hv : 0 < v)
    (hs : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ ((2*v:ℕ):ℤ)*U.D i)
    (hh : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ (2:ℤ)*U.D (i+1))
    (hc : ∀ j ≤ i, (U.slot j).Sparse) {b e : ℕ} (he : Fixed s (U.key H a b e)) :
    U.Window a i v s :=
  ⟨ha,hv,hs,hh,hc,
    fun j hj hl _ hx _ hy => (key_eq.mp (he _ hx _ hy)).raw j hj (hl.trans_lt hi),
    fun j hj hl _ hx _ hy => (key_eq.mp (he _ hx _ hy)).rough j hj (hl.trans_lt hi)⟩

theorem place (U : Layout) (i : ℕ) : ∏ j ∈ range i, U.P j*U.R j = U.D i := by
  induction i with
  | zero => simp [U.first]
  | succ i ih =>
    rw [prod_range_succ,ih,U.next,← mul_assoc]; rfl

def literal (U : Layout) (a j : ℕ) := if j < a then U.P j*U.R j else 1

theorem literal_cost (U : Layout) (ha : a ≤ i) :
    ∏ j ∈ range i, U.literal a j = U.D a := by
  rw [← prod_subset (f := U.literal a) (range_mono ha)
    (fun j _ hj => by simp [literal,show ¬j<a by simpa using hj]),← U.place a]
  exact prod_congr rfl fun j hj => by simp [literal,mem_range.mp hj]

def dimensions (U : Layout) (i : ℕ) := ∑ j ∈ range i, (U.slot j).m
def volume (U : Layout) (i : ℕ) := ∏ j ∈ range i, (U.slot j).count

def invoice (U : Layout) (a i : ℕ) := 8 * (U.slot i).fee * U.D a * 2^(U.dimensions i)

namespace Window
variable (h : U.Window a i v s)

include h

theorem top :
    (s.image (U.Q i)).card * tail U i v ≤ 8*v*(U.slot i).fee := by
  rcases lt_or_ge v (U.P i) with hr|hr
  · exact short_quot (h.control i le_rfl) h.pos hr h.span (h.coarse _ h.low le_rfl)
  · exact long_quot (h.control i le_rfl) hr h.high (h.coarse _ h.low le_rfl)
      (h.read _ h.low le_rfl)

theorem lower :
    U.volume i * (∏ j ∈ range i, U.R j * bins U j) ≤ 2^(U.dimensions i) * U.D i := by
  rw [volume,← prod_mul_distrib,dimensions,← prod_pow_eq_pow_sum,
    ← U.place i,← prod_mul_distrib]
  apply prod_le_prod
  intro j hj
  have hv : bins U j * (U.slot j).count ≤ 2^(U.slot j).m * U.P j :=
    (h.control j (mem_range.mp hj).le).upper
  rw [mul_comm (U.slot j).count,mul_assoc]
  calc
    _ ≤ U.R j * (2^(U.slot j).m * U.P j) := Nat.mul_le_mul_left _ hv
    _ = _ := by ring

theorem price {r k : ℕ}
    (hc : s.card*r ≤ (s.image (U.Q i)).card*(U.D a*U.volume i)*k) :
    s.card*r * factor U i v ≤ U.invoice a i * k * (v*U.D i) := by
  apply (Nat.mul_le_mul_right _ hc).trans
  unfold factor invoice
  calc
    _ = ((s.image (U.Q i)).card*tail U i v)*
        (U.volume i*(∏ j ∈ range i, U.R j*bins U j)) * (U.D a*k) := by ring
    _ ≤ (8*v*(U.slot i).fee)*(2^(U.dimensions i)*U.D i)*(U.D a*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h.top h.lower)
    _ = _ := by ring

end Window
end Layout
end
end Erdos1183.Word


/-! We can leave one selected slot undetermined. Inside a fibre of
the rest of the record the position is affine in this one digit. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout
open Rows
variable {U : Layout} {a i j k v H : ℕ} {s t : Finset ℤ} {x y : ℤ}


def cell (U : Layout) (a k j : ℕ) (x : ℤ) :=
  (if j < a then U.raw j x else 0, if j = k then 0 else U.val j x)

def cellCost (U : Layout) (a k j : ℕ) :=
  U.literal a j * (if j = k then 1 else (U.slot j).count)

def record (U : Layout) (a i k : ℕ) (x : ℤ) :=
  (U.Q i x,fun j : ↥(range i) => U.cell a k j x)

def other (U : Layout) (i k : ℕ) :=
  ∏ j ∈ (range i).erase k, (U.slot j).count

theorem other_mul (U : Layout) (hk : k < i) :
    U.other i k * (U.slot k).count = U.volume i :=
  prod_erase_mul _ _ (mem_range.mpr hk)

theorem cell_total (U : Layout) (ha : a ≤ i) (k : ℕ) :
    ∏ j ∈ range i, U.cellCost a k j = U.D a * U.other i k := by
  simp only [cellCost,prod_mul_distrib,U.literal_cost ha,other]
  congr 1
  have he : (range i).erase k = (range i).filter (fun j => j ≠ k) := by
    ext j; simp [and_comm]
  rw [he,prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases hj : j = k <;> simp [hj]

namespace Window
variable (h : U.Window a i v s)

include h

theorem cell_few (hk : a ≤ k) (hj : j < i) : Few s (U.cell a k j) (U.cellCost a k j) := by
  unfold cellCost literal
  by_cases hl : j < a
  · have hn : j ≠ k := by omega
    rw [ite_eq_left hl,ite_eq_right hn]
    have hv := digit_any _ (U.ppos j) (U.D j) (fun z : ℤ => z) (s := s)
    have hr := digit_any _ (U.raw_pos j) (U.D j*U.P j) (fun z : ℤ => z) (s := s)
    have hm : 0 < (U.slot j).count := pow_pos (h.control j hj.le).pos _
    refine ((hv.pair hr).mono (Nat.le_mul_of_pos_right _ hm)).of_fibers ?_
    intro x _ y _ he
    rw [cell,cell,ite_eq_left hl,ite_eq_left hl,ite_eq_right hn,ite_eq_right hn]
    exact Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1
  rw [ite_eq_right hl,one_mul]
  by_cases he : j = k
  · rw [ite_eq_left he]
    apply Fixed.few
    intro x _ y _
    simp [cell,he,hl,show ¬ k < a by omega]
  rw [ite_eq_right he]
  refine (few_value (h.control _ hj.le).toProper (h.coarse j (by omega) hj.le)).of_fibers ?_
  intro x _ y _ hv
  simp [cell,hl,he,hv]

theorem record_few (hk : a ≤ k) :
    Few s (U.record a i k) ((s.image (U.Q i)).card * (U.D a*U.other i k)) := by
  have hq : Few s (U.Q i) (s.image (U.Q i)).card := few_iff.mpr le_rfl
  have hc := few_pi (fun j : ↥(range i) => U.cell a k j)
    (fun j => U.cellCost a k j) (fun j => h.cell_few hk (mem_range.mp j.property))
  rw [prod_coe_sort,U.cell_total h.low] at hc
  exact hq.pair hc

theorem change_one (hx : x ∈ s) (hy : y ∈ s)
    (he : U.record a i k x = U.record a i k y) :
    x-y = ∑ j ∈ range i, U.diff x y j ∧
    ∀ j < i, j ≠ k → U.diff x y j = 0 := by
  obtain ⟨ht,hf⟩ := Prod.mk.inj he
  have hc (j : ℕ) (hj : j < i) := congrFun hf ⟨j,mem_range.mpr hj⟩
  simp only [cell,Prod.mk.injEq] at hc
  have hr (j : ℕ) (hj : j < i) : U.raw j x = U.raw j y := by
    by_cases hl : j < a
    · simpa only [ite_eq_left hl] using (hc j hj).1
    · exact h.read j (by omega) hj.le _ hx _ hy
  have hu := telescope hr
  rw [ht,sub_self,mul_zero,add_zero] at hu
  refine ⟨hu,?_⟩
  intro j hj hn
  have hv : U.val j x = U.val j y := by simpa only [ite_eq_right hn] using (hc j hj).2
  rw [diff,hv,sub_self,mul_zero]

theorem single (hk : k < i) (hx : x ∈ s) (hy : y ∈ s) (he : U.record a i k x = U.record a i k y) :
    x-y = U.diff x y k := by
  obtain ⟨hv,hf⟩ := h.change_one hx hy he
  exact hv.trans (sum_eq_single_of_mem _ (mem_range.mpr hk) fun j hj hn => hf _ (mem_range.mp hj) hn)

theorem plain :
    s.card * factor U i v ≤ U.invoice a i * (v*U.D i) := by
  have hv : U.other i i = U.volume i := by simp [other,volume]
  have hh := h.record_few h.low
  rw [hv] at hh
  have hs : Set.InjOn (U.record a i i) (s:Set ℤ) := by
    intro x hx y hy he
    obtain ⟨he,hf⟩ := h.change_one hx hy he
    exact sub_eq_zero.mp (he.trans (sum_eq_zero fun j hj =>
      hf j (mem_range.mp hj) (mem_range.mp hj).ne))
  have hc := hh.card
  rw [card_image_of_injOn hs] at hc
  simpa only [mul_one] using h.price (r := 1) (k := 1) (by simpa only [mul_one] using hc)

end Window
end Layout
end
end Erdos1183.Word
