import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcNumberFields.E.Scale (wtN app)
open AbcNumberFields.E (IVar Off mvF)
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.G (Blk BlockVariableName)
open Function

namespace FrameWeights

section Extend
variable {A : Host} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem sum_extend_mul {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]

theorem gram_prodMap {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    gram σ' n κ (Prod.map f id p) (Prod.map f id q) = gram σ n κ p q := by
  simp only [gram, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]

theorem gam_extend (S : Window A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    Gam S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, gram σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold Gam
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact sum_extend_mul hF w _

theorem gramNorm_extend_zero (S : Window A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    gd S (Function.extend (Prod.map f id) w 0) 0 = gd S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [gd, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [gam_extend S hf]
  unfold Gam
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := sum_extend_mul hF w fun y => gram σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (gram σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [gram_prodMap hf]
  ring

end Extend

section Gain
variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem height_eq_sum_variables_orders (K : Ctx A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.hgt z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold Ctx.hgt Heights.mass
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem order_mul_size_le {K : Ctx A n} (hK : K.Nums) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (hz0 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.κ_nonneg
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.kap.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.Q_pos.le
  exact mul_le_mul h1 hz hz0 (mul_nonneg hK.Q_pos.le (by positivity))

theorem term_le {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.Nums) (R : RungLaws K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : Blk dep → ℝ≥0) (p : BlockVariableName dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * sz K dep (base K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, gram (VariableIndex K dep) n K.S.κ (Prod.map (base K dep τ) id p) y * (a0 K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.κ_nonneg
  have hJ := hK.J_pos.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJ (hK.pow_pos' 12).le
  have h60 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left hJ (hK.pow_pos' 12) (hK.pow_le_pow (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left hJ (hK.pow_pos' 13) (hK.pow_le_pow (by norm_num))
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hinner0 : 0 ≤ ∑ y, gram (VariableIndex K dep) n K.S.κ (Prod.map (base K dep τ) id p) y * (a0 K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (a0 K dep τ y).2
    unfold gram
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.Blk.j β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have hW0 : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.n_le'
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * sz K dep (base K dep τ (β, b)) ≤
      ℓ * ∑ y, gram (VariableIndex K dep) n K.S.κ (Prod.map (base K dep τ) id ((β, b), j)) y * (a0 K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, gram (VariableIndex K dep) n K.S.κ
            (Prod.map (base K dep τ) id ((β, b), j)) y * (a0 K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc hW0
      _ = _ := by ring
  cases b with
  | true =>
    have hzX : sz K dep (base K dep τ (β, true)) = K.zX := rfl
    rw [hzX]
    have hz : K.zX ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.zs.2.2.1
      have := hK.zs.2.1
      linarith
    have := order_mul_size_le hK hm0 hm (zero_le_one.trans hK.zs.1) hz
    have := mul_nonneg hℓ0 hinner0
    linarith
  | false =>
    have hrr := R.rungBounds (G.Blk.l β)
    have hsz : sz K dep (base K dep τ (β, false)) = K.zW + (rr K τ (G.Blk.l β) : ℝ) * K.L :=
      R.size_rung β _ hrr.2.1
    rw [hsz]
    set r : ℝ := (rr K τ (G.Blk.l β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hterm : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, gram (VariableIndex K dep) n K.S.κ (Prod.map (base K dep τ) id ((β, false), j)) y * (a0 K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => gram (VariableIndex K dep) n K.S.κ
        (Prod.map (base K dep τ) id ((β, false), j)) y * (a0 K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (a0 K dep τ y).2
          unfold gram
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (base K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.a0_top, gram, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, wtN, hj, hr]
      push_cast
      ring
    have hℓi : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, gram (VariableIndex K dep) n K.S.κ (Prod.map (base K dep τ) id ((β, false), j)) y * (a0 K dep τ y : ℝ) :=
      mul_le_mul hℓ hterm (mul_nonneg (mul_nonneg hm0 hκ) hr0) hℓ0
    have hz0 : 0 ≤ K.zW + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.zs.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.zs.2.2.2.2.2) (Nat.cast_nonneg _)
      have := hK.zs.1
      have := mul_nonneg hr0 (div_nonneg hJ (hK.pow_pos' 60).le)
      linarith
    have hz : K.zW + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.zs.2.2.2.2.1
      have hr2 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (rr K τ (G.Blk.l β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hrr.2.1
        have := hK.one_le_pow 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right hr2 (div_nonneg hJ (hK.pow_pos' 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.pow_mul_div K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.mul_div_le hJ (by norm_num)
      linarith
    have hc := order_mul_size_le hK hm0 hm hz0 hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.zW + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.zW + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end Gain

end FrameWeights

open FrameWeights in
theorem gramGainOf : GramGainOf := by
  intro _ hRF hGF A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := hRF K dep τ hK hS
  have hG := (hGF K dep τ hK hS).wt_nrm N s t hst
  have hF : Injective (Prod.map (base K dep τ) (id : Fin n → Fin n)) := R.base_inj.prodMap injective_id
  refine ⟨Function.extend (Prod.map (base K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [gramNorm_extend_zero K.S R.base_inj]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.Q_pos hK.lam_pos
    nlinarith
  · rw [gam_extend K.S R.base_inj]
    have hκ := K.S.κ_nonneg
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.Q_pos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.J_pos.le (hK.pow_pos' 12).le))
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.hgt (sz K dep ∘ base K dep τ) (G.wt dep s t) =
        ∑ p : BlockVariableName dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * sz K dep (base K dep τ p.1))) := by
      rw [height_eq_sum_variables_orders, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : BlockVariableName dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, gram (VariableIndex K dep) n K.S.κ (Prod.map (base K dep τ) id p) y * (a0 K dep τ y : ℝ) =
        ∑ p : BlockVariableName dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, gram (VariableIndex K dep) n K.S.κ (Prod.map (base K dep τ) id p) y * (a0 K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (term_le hK R hℓ s t p) hN0
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : BlockVariableName dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.er 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : BlockVariableName dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg hN0 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.er 10 * K.lam * K.J) := by
            rw [hK.pow_mul_div K.J (a := 2) (i := 10) (j := 12) rfl, Ctx.Nums.geomScale_eq_div_pow]
            ring
    rw [mul_sub, h1, h2]
    linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
