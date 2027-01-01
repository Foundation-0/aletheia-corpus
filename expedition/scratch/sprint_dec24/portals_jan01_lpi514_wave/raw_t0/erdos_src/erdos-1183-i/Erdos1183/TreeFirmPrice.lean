import Erdos1183.TreeSoftCover
import Erdos1183.TreeSparsePrice

/-! The stronger padded rectangle at side(d)^3 uses precisely
the same representative cost. This leaves room to lift an earlier
horizontal key count to the one needed in the terminal packet. -/

namespace Erdos1183.Tree.Rect
open Finset Word Terminal Growth Growth.Design Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω}
    {N B n H d x : ℕ} {v : Kit H} {w : Ω → ℕ → Bool}

def firm (d : ℕ) := (side d)^3

theorem firm_price (h : Remote.limit B n ≤ d) (hn : n ≤ v.book.D d) {b : Bool}
    (hμ : Supports μ (patch N x n (v.book.D d)) w b d) :
    μ.P {ω | ¬RectangleFree (shade (patch N x n (v.book.D d)) (w ω) b)
      (firm d)} * n^(exponent B+4) ≤ 1 := by
  have hd : 0 < d := by unfold Remote.limit at h;omega
  have hv : (n:ℝ)^(exponent B+4) ≤ 2^((lg n+1)*(exponent B+4)) := by
    exact_mod_cast ((show Bits n (lg n+1) from (lg_hi _).le).pow (exponent B+4)).le
  refine (mul_le_mul_of_nonneg_left hv (μ.P_nn _)).trans ?_
  refine risk (show 0 < side d from Nat.pow_pos (by decide)) (show (side d)^3 ≤ firm d + 1 from Nat.le_succ _) (fun _ => filter_subset _ _)
    (patch_bound _ _ hd hn) ?_
  intro Y hy hY
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (enough h)) (μ.P_nn _)).trans (hμ Y hy hY)

end
end Erdos1183.Tree.Rect

namespace Erdos1183.Tree.Rect.Firm
open Finset Word Terminal Terminal.Run Growth Growth.Design Erdos1183.Tree.Dyadic
open Defect Compare.Clock
open scoped Classical BigOperators
noncomputable section

variable {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    {ν : Law Θ} {law : Θ → Law Ω} {μ : Law Ω} {N B n L H d x : ℕ} {v : Kit H}
    {w : Ω → ℕ → Bool} {word : Θ → Ω → ℕ → Bool} {ω : Ω}
    {r : Address} {b : Bool} {F : Profile B} {A : Setup F}
    {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}

def test (v : Kit H) (N x n : ℕ) (w : ℕ → Bool) (b : Bool) :=
  RectangleFree (shade (patch N x n (v.book.D (padAt n))) w b) (firm (padAt n))

def fails (v : Kit H) (N L : ℕ) (w : Ω → ℕ → Bool) (b : Bool) (x n : ℕ) :=
  {ω | L ≤ n ∧ x+n ≤ N+1 ∧ ¬test v N x n (w ω) b}

theorem priced (h : quoted v N L w μ) (hs : ∀ n ≥ L, A.Scales H n) (b : Bool) (x n : ℕ) :
    μ.P (fails v N L w b x n) * n^(exponent B+4) ≤ 1 := by
  by_cases hw : L ≤ n ∧ x+n ≤ N+1
  · have ht := hs n hw.1
    have hg := ht.good (idx n) (by omega) le_rfl
    have hr := hg.enough.trans ((Nat.le_succ _).trans hg.sparse)
    have hh := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n).trans
      (Recipe.place_bound (P := A.light.atSize n (uAt n) (wAt n) (A.lower n)) v
        ht.light.npos hg.level hg.enough)
    exact le_trans (mul_le_mul_of_nonneg_right (μ.P_mono (fun _ hh => hh.2.2)) (by positivity))
      (firm_price hr hh (h n hw.1 x hw.2 b))
  have he : fails v N L w b x n = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ hh => hw ⟨hh.1,hh.2.1⟩)
  simp [he,Law.P,Law.E,Law.ind,Law.cut]

def bill (v : Kit H) (N L B : ℕ) (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) :=
  penalty n (exponent B) (fails v N L w false x n) ω +
    penalty n (exponent B) (fails v N L w true x n) ω

omit [Fintype Ω] in
theorem bill_nn (v : Kit H) (N L B : ℕ) (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) :
    0 ≤ bill v N L B w ω x n :=
  add_nonneg (penalty_nn _ _ _ _) (penalty_nn _ _ _ _)

theorem budget (h : ∀ θ, quoted v N L (word θ) (law θ)) (hs : ∀ n ≥ L, A.Scales H n) :
    Budget ν law (fun θ => bill v N L B (word θ)) N 4 := by
  have hh (b : Bool) : Budget ν law (fun θ ω x n =>
      penalty n (exponent B) (fails v N L (word θ) b x n) ω) N (2*1) :=
    Budget.penalties (fun θ x _ n _ _ => priced (h θ) hs b x n)
  rw [show (4:ℝ) = 2*1+2*1 by norm_num]
  exact (hh false).plus (hh true)

omit [Fintype Ω] in
theorem okay (h : Address.Eligible F e₀ N L (w ω) b f r)
    (hf : ∀ x n, bill v N L B w ω x n ≤ f x n) {t : ℕ} (ht : t ∈ r.shifts) :
    test v N (r.x+t) r.n (w ω) b := by
  by_contra he
  have hx := h.inside _ ht
  have hh : ω ∈ fails v N L w b (r.x+t) r.n := ⟨h.enough,hx,he⟩
  apply (h.cheap _ ht).not_ge
  apply le_trans _ (hf _ _)
  have hy : (r.n:ℝ)^(exponent B+2) =
      penalty r.n (exponent B) (fails v N L w b (r.x+t) r.n) ω := by
    rw [penalty,Law.ind_of_mem hh,mul_one]
  rw [hy]
  cases b
  · exact le_add_of_nonneg_right (penalty_nn ..)
  exact le_add_of_nonneg_left (penalty_nn ..)

omit [Fintype Ω] in
theorem padded (h : Address.Eligible F e₀ N L (w ω) b f r)
    (hf : ∀ x n, bill v N L B w ω x n ≤ f x n) :
    r.Padded (r.sites (w ω) b) (v.book.D (padAt r.n)) (firm (padAt r.n)) := by
  intro t ht a U V hu hv hs
  apply okay h hf ht a U V hu hv
  intro y hy z hz
  obtain ⟨hs,hd⟩ := mem_filter.mp (hs y hy z hz)
  obtain ⟨hr,hb⟩ := mem_filter.mp hs
  obtain ⟨s,hs,j,hj,he⟩ := Address.region_mem.mp hr
  have hn := h.inside _ hs
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hd⟩,hb⟩

end
end Erdos1183.Tree.Rect.Firm


