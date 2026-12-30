module

public import AbcConjecture.Foundations.Tiling.TensorDecompositionCost.Divisibility

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def HasDec (F : PFun P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, PowDvdEntries ℓ (m j) (t j)) ∧ T = ∑ j, t j ∧
    ∑ j, Real.exp ((F.val (at' (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : PFun P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s : ℝ}

theorem kronecker_sum_right {ι : Type} [Fintype ι] (S : (∀ v, X v) → ℚ) (t : ι → (∀ v, Y v) → ℚ) :
    kr S (∑ j, t j) = ∑ j, kr S (t j) := funext fun z => by simp [kr, mul_sum]

theorem kronecker_sum_left {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    kr (∑ j, t j) T = ∑ j, kr (t j) T := funext fun z => by simp [kr, sum_mul]

namespace HasDec

theorem of_fintype {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ) (h : ∀ j, PowDvdEntries ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (at' (t j) y) - m j) / G) ≤ Real.exp (r / G)) : HasDec F ℓ G y (∑ j, t j) r := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun j => t (e j), fun j => m (e j), fun j => h _, (e.sum_comp t).symm,
    (e.sum_comp fun j => Real.exp ((F.val (at' (t j) y) - m j) / G)).trans_le hr⟩

theorem zero (r : ℝ) : HasDec F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simpa using (Real.exp_pos _).le⟩

theorem single {m : ℤ} (h : PowDvdEntries ℓ m S) : HasDec F ℓ G y S (F.val (at' S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem cost_exists_hasDec₂ (S : (∀ v, X v) → ℚ) : ∃ r, HasDec F ℓ G y S r :=
  let ⟨_, hm⟩ := exists_powDvdEntries (ℓ := ℓ) S
  ⟨_, single hm⟩

theorem sum {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ} (h : ∀ i, HasDec F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : HasDec F ℓ G y (∑ i, x i) r := by
  choose J t m hm ht hw using h
  have hx : ∑ i, x i = ∑ p : Σ i, Fin (J i), t p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ht i
  rw [hx]
  refine of_fintype _ (fun p => m p.1 p.2) (fun p => hm _ _) (le_trans ?_ hr)
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun i _ => hw i

variable (hG0 : 0 < G)
include hG0

theorem mono (h : HasDec F ℓ G y S r) (hr : r ≤ s) : HasDec F ℓ G y S s :=
  let ⟨J, t, m, hm, ht, hw⟩ := h
  ⟨J, t, m, hm, ht, hw.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr hG0.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ) (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, PowDvdEntries ℓ m t → PowDvdEntries ℓ (m + k) (L t))
    (hc : ∀ t, F.val (at' (L t) y) ≤ F.val (at' t y) + c) (h : HasDec F ℓ G y T r) :
    HasDec F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (hm j), hL J t, ?_⟩
  rw [add_div, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ hG0.le
  push_cast
  linarith [hc (t j)]

theorem hasDecomposition_of_intRestriction (h : IsIntegerRestriction S T) (hT : HasDec F ℓ G y T r) : HasDec F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  rw [show S = tensorImage (fun v a b => (A v a b : ℚ)) T from funext hA]
  simpa using hT.map hG0 (tensorImage fun v a b => (A v a b : ℚ)) (fun _ => tableImage_sum _ _) (k := 0) (c := 0)
    (fun m t h => by simpa using h.powDvd_map_int_tables A) fun t => by simpa using F.res ⟨_, fun _ => rfl⟩ y

theorem smul (c : ℚ) (h : HasDec F ℓ G y S r) : HasDec F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simpa [hc] using zero r
  simpa [sub_eq_add_neg] using h.map hG0 (c • ·) (fun _ _ => smul_sum) (c := 0) (fun m t h => h.smul c)
    fun t => by simp [F.smul hc]

protected theorem kr (hS : HasDec F ℓ G y S r) (hT : HasDec F ℓ G y T s) : HasDec F ℓ G y (kr S T) (r + s) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := hS
  rw [kronecker_sum_left]
  refine sum (w := fun j => s + (F.val (at' (t j) y) - m j)) (fun j => ?_) ?_
  · exact hT.map hG0 (kr (t j)) (fun _ => kronecker_sum_right _) (fun k u hu => add_comm (m j) k ▸ (hm j).kr hu)
      fun u => (F.mul_le _ _ y).trans_eq (add_comm _ _)
  · simp only [add_div, Real.exp_add, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem of_eq_one (h : ∀ x, S x = 1) : HasDec F ℓ G y S 0 := by
  have h1 : HasDec F ℓ G y (pw 0 S) 0 := by
    simpa [F.pow] using single (F := F) (G := G) (y := y)
      (PowDvdEntries.of_integral (ℓ := ℓ) (S := pw 0 S) fun _ => ⟨1, by simp [pw]⟩)
  exact h1.hasDecomposition_of_intRestriction hG0 (IsIntegerRestriction.sub' (fun _ _ => Fin.elim0) fun x => by simp [h, pw])

private theorem lanes {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, HasDec F ℓ G y (T i) (r i)) (s : Finset ι) :
    HasDec F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact of_eq_one hG0 fun _ => prod_empty
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((h j).kr hG0 ih).hasDecomposition_of_intRestriction hG0 (IsIntegerRestriction.sub' (fun _ x => (x j, x)) fun z => prod_insert hj)

protected theorem hasDecomposition_kroneckerPi {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, HasDec F ℓ G y (T i) (r i)) :
    HasDec F ℓ G y (tensorProdFamily T) (∑ i, r i) := lanes hG0 h univ

protected theorem pw (h : HasDec F ℓ G y S r) (n : ℕ) : HasDec F ℓ G y (pw n S) (n * r) := by
  simpa [tensorPow_eq_kroneckerPi] using HasDec.hasDecomposition_kroneckerPi hG0 (X := fun _ : Fin n => X) fun _ => h

theorem neg_val_le (h : HasDec F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) : -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  obtain ⟨j, hj⟩ := exists_le_val hm hx
  have h1 := (single_le_sum (f := fun j => Real.exp ((F.val (at' (t j) y) - m j) / G))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hw
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hG0] at h1
  have h2 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.nonneg (at' (t j) y)]

end HasDec

section cost
variable (hG0 : 0 < G)
include hG0

private theorem hasDec_of_mem {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ} (hm : ∀ j, PowDvdEntries ℓ (m j) (t j))
    (h0 : ∑ j, t j ≠ 0) :
    HasDec F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (at' (t j) y) - m j) / G))) := by
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hG0.ne', Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩)]

theorem HasDec.minimalDecompositionCostValue_le (h : HasDec F ℓ G y S r) (h0 : S ≠ 0) : minimalDecompositionCostValue F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  set s : Finset (Fin J) := {j | t j ≠ 0} with hs
  let e : Fin s.card → Fin J := s.orderEmbOfFin rfl
  have hsum {M : Type} [AddCommMonoid M] (f : Fin J → M) : ∑ j, f (e j) = ∑ j ∈ s, f j := by
    rw [← sum_coe_sort s, ← (s.orderIsoOfFin rfl).toEquiv.sum_comp]
    rfl
  refine csInf_le_of_le ⟨-(padicValRat ℓ ((∑ j, t j) x) : ℝ), ?_⟩
    ⟨_, fun j => t (e j), fun j => m (e j), fun j => ⟨?_, hm _⟩, ?_, rfl⟩ ?_
  · rintro _ ⟨J', t', m', hm', ht', rfl⟩
    rw [ht'] at hx h0 ⊢
    exact (hasDec_of_mem hG0 (fun j => (hm' j).2) h0).neg_val_le hG0 hx
  · exact (mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  · rw [hsum, sum_filter_ne_zero]
  · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [hsum fun j => Real.exp ((F.val (at' (t j) y) - m j) / G), ← le_div_iff₀' hG0,
      Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa [hs] using hj⟩)]
    exact (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hw

theorem hasDec_of_lt (h0 : S ≠ 0) (h : minimalDecompositionCostValue F ℓ G S y < r) : HasDec F ℓ G y S r := by
  obtain ⟨m₀, hm₀⟩ := exists_powDvdEntries (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m, hm, rfl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m₀, fun _ => ⟨h0, hm₀⟩, by simp, rfl⟩) h
  exact (hasDec_of_mem hG0 (fun j => (hm j).2) h0).mono hG0 hlt.le

end cost
end AbcFoundations.Tiling
