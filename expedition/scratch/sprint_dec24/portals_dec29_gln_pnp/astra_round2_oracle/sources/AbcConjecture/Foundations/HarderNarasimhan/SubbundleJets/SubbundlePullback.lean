module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.JetAtZero
public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.FamilyPullback

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace BundleJets
open PP.Sub FiniteLengthSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (𝔟 : Subbundle₂ M) (Λ : Lev K)

theorem length_pullback_eq_sum (e : ℕ) : lg ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, lg (𝔟.b (len Λ.q r e)) := length_pull Λ.q_pos 𝔟.b e

theorem length_pullback_succ_sub (e : ℕ) :
    lg ((𝔟.pull Λ).b (e + 1)) - lg ((𝔟.pull Λ).b e) = lg (𝔟.b (e / Λ.q + 1)) - lg (𝔟.b (e / Λ.q)) := by
  rw [length_pullback_eq_sum, length_pullback_eq_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (len_succ Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(len_succ Λ.q_pos r e).2 hr, sub_self]

theorem pull_rk : (𝔟.pull Λ).rk = 𝔟.rk := by
  simp only [Subbundle₂.rk, length_pullback_succ_sub]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => lg (𝔟.b (m + 1)) - lg (𝔟.b m)

theorem defect_pull (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).rk - lg ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.rk - lg (𝔟.b m)) := by
  rw [pull_rk, length_pullback_eq_sum, Finset.sum_congr rfl fun r _ => by rw [len_mul r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem pull_finDeg : (𝔟.pull Λ).FinDeg ↔ 𝔟.FinDeg := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← defect_pull]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).monotone_mul_rank_sub_length (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (defect_pull 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem degree_pull₂ : (𝔟.pull Λ).dg = Λ.q * 𝔟.dg := by
  by_cases h : 𝔟.FinDeg
  · have h' := ((pull_finDeg 𝔟 Λ).2 h).tendsto.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (defect_pull 𝔟 Λ)) (h.tendsto.const_mul _)
  · rw [Subbundle₂.dg, Subbundle₂.dg, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pull_finDeg 𝔟 Λ).1 h), mul_zero]

theorem evRow_block (p : K × K) (e : ℕ) (r : Fin Λ.q) : (evRow p e).submatrix id (idx e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (len Λ.q r e - 1))) • evRow (Λ.φ p.1, Λ.φ p.2) (len Λ.q r e) := by
  ext _ j
  have h := (lt_len r.2).1 (show len Λ.q r e - 1 < len Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, len Λ.q r e - 1 = j + d := ⟨len Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, evRow, idx, Matrix.smul_apply, Λ.φ_eq, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem pull_fib {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).fib p = 𝔟.fib (Λ.φ p.1, Λ.φ p.2) := by
  refine eq_of_le_of_length_le (iSup_le fun e => ?_) ?_
  · refine (congrArg (PP.Sub.map _) (pull_eq 𝔟.b e)).trans_le
      (blockSum_map_le (idx_bijective Λ.q_pos e) fun r => ?_)
    rw [evRow_block]
    exact (map_smul_le _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (evRow (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [Subbundle₂.length_fiber_eq_rank _ hp, Subbundle₂.length_fiber_eq_rank _ (φ_ne_zero Λ hp), pull_rk]

theorem rowLinearForm_pow_eq_expand (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : rowLinearForm g i ^ Λ.q = expand K Λ.q (rowLinearForm (g.map Λ.φ) i) :=
  lin_pow Λ (g i 0) (g i 1)

theorem formMat_block (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * formMat g (Λ.q * m)).submatrix (idx n r') (idx _ r) =
      (rowLinearForm g 0 ^ (r : ℕ) * rowLinearForm g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (len Λ.q r' n) (len Λ.q r (Λ.q * m)) * formMat (g.map Λ.φ) (len Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [trunc_mul_formMat, trunc_mul_formMat]
  refine cols_block (f := fun j => rowLinearForm g 0 ^ (idx _ r j : ℕ) * rowLinearForm g 1 ^ (Λ.q * m - 1 - idx _ r j))
    (natDegree_formCol_lt g r) (fun j => ?_) n r'
  have hm := len_mul r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : len Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [idx, h₁, h₂, map_mul, _root_.map_pow, ← rowLinearForm_pow_eq_expand, ← pow_mul, pow_add]
  ring

theorem pull_jet {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).jet g n = Fam.pull Λ.q (𝔟.jet (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine eq_of_le_of_length_le (iSup_le fun e => ?_) ?_
  · refine (monotone_map_trunc (chart _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (PP.Sub.map _) (comap_formMat hg _)).trans (PP.Sub.map_map _ _ _)).trans_le ?_
    refine pull_map_le Λ.q_pos fun r' r => ?_
    rw [formMat_block, ← Matrix.inv_eq_left_inv hinv]
    refine (map_smul_le _ _ _).trans ?_
    rw [← PP.Sub.map_map, ← comap_formMat hg']
    exact le_iSup (fun e => ((𝔟.b e).comap (formMat (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [length_pull Λ.q_pos, length_jet_eq_mul_rank _ hg, length_jet_eq_mul_rank _ hg', pull_rk, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_len Λ.q_pos, le_refl]

theorem nodeMat_up (s : OnePoint K) : nodeMat (Λ.up 1 s) = (nodeMat s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [nodeMat, Lev.up]

end BundleJets
end HarderNarasimhan
end AbcFoundations
