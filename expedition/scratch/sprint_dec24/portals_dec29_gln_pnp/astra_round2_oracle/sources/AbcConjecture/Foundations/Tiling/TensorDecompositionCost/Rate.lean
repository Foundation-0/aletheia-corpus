module

public import AbcConjecture.Foundations.Tiling.TensorDecompositionCost.Decomposition
import AbcConjecture.Foundations.Spectral.Degeneration.Interpolation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F : PFun P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s a : ℝ} (hG0 : 0 < G)
include hG0

set_option linter.unusedSectionVars false

private theorem neg_val_le_minimalDecompositionCostValue {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ minimalDecompositionCostValue F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (hasDec_of_lt hG0 (Function.ne_iff.2 ⟨x, hx⟩) hr).neg_val_le hG0 hx

private theorem neg_val_le_rate {x : ∀ v, X v} (hx : S x ≠ 0) {n : ℕ} (hn : 0 < n) :
    -(padicValRat ℓ (S x) : ℝ) ≤ minimalDecompositionCostValue F ℓ G (pw n S) y / n := by
  have hp : (pw n S fun v _ => x v) = S x ^ n := by simp [pw]
  have := neg_val_le_minimalDecompositionCostValue (F := F) (ℓ := ℓ) (y := y) hG0 (hp ▸ pow_ne_zero n hx : (pw n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith

private theorem subadditive (h0 : S ≠ 0) : Subadditive fun n => minimalDecompositionCostValue F ℓ G (pw n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := hasDec_of_lt (F := F) (ℓ := ℓ) (y := y) hG0 (tensorPow_ne_zero h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := hasDec_of_lt (F := F) (ℓ := ℓ) (y := y) hG0 (tensorPow_ne_zero h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.kr hG0 hn).hasDecomposition_of_intRestriction hG0 (tensorPow_add₂ S m n).1).minimalDecompositionCostValue_le hG0 (tensorPow_ne_zero h0 _)]

private theorem tendsto_cl (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => minimalDecompositionCostValue F ℓ G (pw n S) y / n) atTop (𝓝 (cl F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb : BddBelow (Set.range fun n : ℕ => minimalDecompositionCostValue F ℓ G (pw n S) y / n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x) : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (neg_val_le_rate hG0 hx hn)
  convert (subadditive hG0 h0).tendsto_lim hb
  rw [cl, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩

theorem eventually_hasDec (h0 : S ≠ 0) (h : cl F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, HasDec F ℓ G y (pw n S) (n * a) := by
  filter_upwards [(tendsto_cl hG0 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn hn0
  exact hasDec_of_lt hG0 (tensorPow_ne_zero h0 n) ((div_lt_iff₀' (by exact_mod_cast hn0)).1 hn)

theorem exists_hasDec (h0 : S ≠ 0) (h : cl F ℓ G S y < a) : ∃ n : ℕ, 0 < n ∧ HasDec F ℓ G y (pw n S) (n * a) :=
  ((eventually_gt_atTop 0).and (eventually_hasDec hG0 h0 h)).exists

theorem HasDec.mul_cl_le {n : ℕ} (h : HasDec F ℓ G y (pw n S) r) (h0 : S ≠ 0) : n * cl F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [pw] using h.neg_val_le hG0 (x := fun _ => Fin.elim0) (by simp [pw])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact neg_val_le_rate hG0 hx hk
  · exact div_le_div_of_nonneg_right (h.minimalDecompositionCostValue_le hG0 (tensorPow_ne_zero h0 n)) n.cast_nonneg

theorem HasDec.cl_le {n : ℕ} (h : HasDec F ℓ G y (pw n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    cl F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.mul_cl_le hG0 h0) (by exact_mod_cast hn)

private theorem exists_const (h : ∀ᶠ n : ℕ in atTop, HasDec F ℓ G y (pw n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, HasDec F ℓ G y (pw n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n : ℕ => HasDec.cost_exists_hasDec₂ (F := F) (ℓ := ℓ) (G := G) (y := y) (pw n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n : Fin N => r n - n * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono hG0 (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono hG0 (by linarith [le_max_right K 0])

private theorem hasDec_word {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ} {K : ι → ℝ}
    (h : ∀ i (n : ℕ), HasDec F ℓ G y (pw n (T i)) (n * a + K i)) {n : ℕ} (u : Fin n → ι) :
    HasDec F ℓ G y (tensorProdFamily fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e (i : ι) := Fintype.equivFin {k // u k = i}
  have hcard : ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := HasDec.hasDecomposition_kroneckerPi hG0 fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.hasDecomposition_of_intRestriction hG0 (IsIntegerRestriction.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [tensorProdFamily, tensorProdFamily, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [pw, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]

theorem cl_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (h : ∀ i, T i ≠ 0 → cl F ℓ G (T i) y ≤ s)
    (h0 : ∑ i, T i ≠ 0) : cl F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev (i : ι) : ∀ᶠ n : ℕ in atTop, HasDec F ℓ G y (pw n (T i)) (n * (s + ε)) := by
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show pw n (T i) = 0 from funext fun _ => by simp [pw, hi, hn.ne']]
      exact HasDec.zero _
    · exact eventually_hasDec hG0 hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => exists_const hG0 (hev i)
  refine Tell.le_of_mul_le_add (c := ∑ i, K i) fun n => HasDec.mul_cl_le hG0 ?_ h0
  rw [show pw n (∑ i, T i) = ∑ u : Fin n → ι, tensorProdFamily fun k => T (u k) from
    funext fun z => by simp only [pw, tensorProdFamily, Finset.sum_apply, Fintype.prod_sum]]
  refine HasDec.sum (fun u => hasDec_word hG0 hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring

end AbcFoundations.Tiling
