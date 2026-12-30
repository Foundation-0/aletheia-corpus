module

public import AbcConjecture.Foundations.Tiling.Frobenius
public import AbcConjecture.Foundations.Tiling.IteratedLimits
public import AbcConjecture.Foundations.Tiling.Realization
import AbcConjecture.Foundations.Tiling.ScaleFree.PencilImages
import AbcConjecture.Foundations.Tiling.ScaleFree.BernoulliBound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

def alphaVal {C : Type} (r : HeightedRankFunction C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open ScaleFree in
theorem alphaVal_mul {C C' : Type} {r : HeightedRankFunction C Unit} {r' : HeightedRankFunction C' Unit} {r₂ : HeightedRankFunction (C × C') Unit} {c₀ : C} {c₀' : C'}
    (h₀ : r.one ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.one ⟨(), 0⟩ ⟨c₀', 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    alphaVal r c₀ a v * alphaVal r' c₀' a' v' ≤ alphaVal r₂ (c₀, c₀') (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨ω⟩ := r₂.exists_windowRealization
  let e : ρ → Tag C := fun _ => ⟨c₀, 0⟩
  let e' : ρ' → Tag C' := fun _ => ⟨c₀', 0⟩
  let k : Tag Unit := ⟨(), 0⟩
  have he : (r.N (fun _ : ρ => k) e 1 : ℝ) = Fintype.card ρ := by rw [N_one, h₀, mul_one]
  have he' : (r'.N (fun _ : ρ' => k) e' 1 : ℝ) = Fintype.card ρ' := by rw [N_one, h₀', mul_one]
  have len {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : lenMod ω.M.toPreLen (.pow (ρ × ρ') (ω.K k)) (kron ω k a v a' v') =
        r.N (fun _ => k) a v * r'.N (fun _ => k) a' v' := by
    rw [kron, lenMod_span, mul, NNReal.coe_mul]
  have fin {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : ω.M.rel (kron ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    rel_span_ne_top ω k _ _
  have meet {ι' : Type} [Fintype ι'] (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
      lenMod ω.M.toPreLen (.pow (ρ × ρ') (ω.K k)) (kron ω k a v a' v' ⊓ kron ω k e 1 a' v') =
        alphaVal r c₀ a v * r'.N (fun _ => k) a' v' := by
    rw [lenMod_inf (T := kron ω k a v a' v' ⊔ kron ω k e 1 a' v') (by rw [kron_left]; exact fin _ _ _ _)
      (le_kron ..) (le_kron ..) le_sup_left le_sup_right, kron_left, len, len, len, he, alphaVal]
    ring
  have four := lenMod_four (le_kron ω k a v a' v') (le_kron ω k a v e' 1) (le_kron ω k e 1 a' v')
    (le_kron ω k e 1 e' 1) (by rw [kron_right, kron_right, kron_left]; exact fin _ _ _ _)
  rw [kron_right, kron_right, meet, meet, meet, he'] at four
  have unit : kron (σ := ρ) (σ' := ρ') ω k e 1 e' 1 =
      span ω k (fun _ : ρ × ρ' => ⟨(c₀, c₀'), 0⟩) (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp only [kron, e, e', Tag.mul, add_zero, Matrix.one_kronecker_one]
  have unitN := len e 1 e' 1
  rw [unit, lenMod_span, he, he'] at unitN
  rw [unit, kron, lenMod_span_inf, unitN] at four
  rw [alphaVal.eq_1 r', alphaVal.eq_1 r₂, Fintype.card_prod, Nat.cast_mul]
  linarith

section powers
variable {F : Flat} (hF : F.Homog) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem pow_bound (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, End (𝒜 σ)}
    {c₀ : C} {r : HeightedRankFunction C Unit}, ScaleFree.ScaleFreeSourceData F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * alphaVal r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero, pow_one, alphaVal] using W.bernoulli hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, mul⟩ := W.exists_sq hF
    have square := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have lowered := mul (fun i => ⟨(a i).c, l * (a i).h⟩) v (fun i => ⟨(a i).c, l * (a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at lowered
    simp only [Tag.mul] at square
    rw [lowered, NNReal.coe_mul, ← sq] at square
    have super := alphaVal_mul W.one_eq W.one_eq mul a v a v
    rw [pow_succ' 2, pow_mul, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]

private theorem alphaVal_le {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, End (𝒜 σ)} {c₀ : C}
    {r : HeightedRankFunction C Unit} (W : ScaleFree.ScaleFreeSourceData F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    alphaVal r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  set N : ℝ := ↑(r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v)
  have hN : 0 ≤ N := NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα := hN.trans_lt hlt
  have small : Tendsto (fun k : ℕ => (N / alphaVal r c₀ a v) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hα _)]
  exact pow_bound hF h0 h1 k W a v
end powers

theorem pure_scaled {F : Flat} (hF : F.Homog) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, End (𝒜 σ)} (hu : RadBdd (𝒱 : Filter S) u)
    (hb : PairBdd F (𝒱 : Filter S) u fun (_ : Unit) σ => End.plain (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).Plain) {r : HeightedRankFunction C Unit}
    (hr : IsRk F (A := fun z : ℕ × S => 𝒜 z.2) (iter hy 𝒱 : Filter (ℕ × S)) 1 (scaled u)
      (fun _ z => End.plain (𝒜 z.2)) r) (hc : ∀ c, r.BelowC c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : ScaleFree.ScaleFreeSourceData F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h := ScaleFree.N_fromCols_add_le r ⟨(), 0⟩ hc a v h0
    rw [W.N_height hF _ a v c, ScaleFree.N_one, W.one_eq] at h
    linarith
  ·
    have bound : alphaVal r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
      have cont : Continuous fun l : ℝ => Real.exp (l * c) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
        fun_prop
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, Real.exp_zero, one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (alphaVal_le hF hl.1 hl.2 W _ v).trans_eq (W.N_height hF _ a v (l * c))
    rw [alphaVal, W.N_height hF _ a v c] at bound
    linarith

end AbcFoundations.Tiling
