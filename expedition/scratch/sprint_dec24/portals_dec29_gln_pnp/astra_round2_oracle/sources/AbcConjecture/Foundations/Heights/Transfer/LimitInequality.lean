module

public import AbcConjecture.Foundations.Heights.Transfer.NodeIncrementLimit
public import AbcConjecture.Foundations.Heights.Transfer.ResidueBound
public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones
import AbcConjecture.Foundations.Heights.AddedLabels.Limit

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
theorem tri_red {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.Adm (y v)) :
    S.Near (fun p => S.A.reduceFiltration p.2 (S.tri (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      hS (K := AlgebraicClosure (ZMod p.2)) p.2 (N3 _) (fun v => S.A.reduceFiltration p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine near_of_le_one ((threeNodeFiber_height_and_reduction one_le_two fun v => mild_of_adm (h v)).2.mono fun p hp => ?_)
  rwa [← tri_eq] at hp
theorem end_three {Z : Fin 2 → IntVariableSeq} {z} (hZ : R.Config Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.Hat Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.mostP, Indep (fun ω α => E p α ω) (JetTheory.pair (wv (q p.1) (l₁ p.1)) (wv (q p.1) (l₂ p.1)))) ∧
      S.Near (fun p => hS (K := AlgebraicClosure (ZMod p.2)) p.2 (N3 _)
          (fun v => zl (S.ζ p) (E p) v ⊞₂ fl (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => hS (K := AlgebraicClosure (ZMod p.2)) p.2 (N3 _) (zl (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ pairLabel (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := Regime.exists_hat hZ.1 hZ.indepRes'
  obtain ⟨I, hI⟩ := hE.exists_finite_dependence_set
  have adm : ∀ v, S.Adm (S.rep (S.zc Z v)) := fun v => (S.rep_rep _).1
  choose I' hI' using fun v i => ((adm v).fin i).exists_on
  choose q odd hq using fun i => exists_odd (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => exists_fresh_name_pair (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [Regime.tendsto_J.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have md : S.Mod q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, Regime.log_q_le (hq.mono fun i h => h.2.2), S.lam_bounds] with i h lq ⟨hJ, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    md.three adm hd (fun i v => hI' v i _ ?_) (S.near_reduction_zetaLabels hZ hz hE)⟩
  · exact JetTheory.indep_of_disjoint hp dependsOn_pair ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right

theorem tendsto_norm_strongCurve_zetaLabels {Z : Fin 2 → IntVariableSeq} {z} (hZ : R.Config Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.Hat Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => HCone.nrm (hS (K := AlgebraicClosure (ZMod p.2)) p.2 (N3 _)
        (zl (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.mostP
      (𝓝 (S.LimitTripleNorm (S.data.ζ 1 (Z 0)) (S.data.ζ 1 (Z 0 + Z 1)) (S.data.ζ 1 (Z 1)))) := by
  have rep := fun v => S.rep_rep (S.zc Z v)
  have lim := (S.tendsto_norm_threeNode_div (rep 0) (rep 1) (rep 2)).comp R.tendsto_fst_mostPrimes
  have lip : S.Near (fun p => triP S.A p.2 fun v => S.A.reduceFiltration p.2 (S.rep (S.zc Z v) p.1))
      fun p => triP S.A p.2 (zl (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (hS_lip (S.A.res p.2).mass p.2 N3_injective _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.near_reduction_zetaLabels hZ hz hE v)
  refine ((S.tri_red fun v => (rep v).1).trans lip).tendsto_nrm ?_
  simp only [Arith.norm_reduceFil]
  exact lim

theorem foreign (hn : 0 < R.n) : ∀ (Z : Fin 2 → IntVariableSeq) z, R.Config Z z → (∀ α, 0 < R.sz (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.LimitTripleNorm (S.data.ζ 1 (Z 0)) (S.data.ζ 1 (Z 0 + Z 1)) (S.data.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z hZ _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, near⟩ := S.end_three hZ hz
  have e := IsLittleO.tendsto_div_nhds_zero near
  have N := S.tendsto_norm_strongCurve_zetaLabels hZ hz hE
  have k := S.kappa_tendsto.comp R.tendsto_fst_mostPrimes
  have k₁ := S.kp₁_lim.comp R.tendsto_fst_mostPrimes
  have g := R.tendsto_sqrt_inv_tt.comp R.tendsto_fst_mostPrimes
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have fano := S.fano_small (by positivity) (Regime.log_q_le (hq.mono fun i h => h.2.2))
  filter_upwards [S.isZeta, hE.1, hi, tendsto_comap.eventually R.most_mem_window, R.tendsto_fst_mostPrimes.eventually
    (hq.and (fano.and ((Regime.tendsto_J.eventually_ge_atTop 2).and (S.tendsto_lam.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, J2, l0⟩
  have J0 : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.prime_and_bounds_of_mem_window hw (by linarith)).2.2.2
  have P1 : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have q2 : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' J0]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (end_one hζ hu)
  refine div_sq_ineq l0 f₁ f₂ (end_four_five hζ hu q2 hl hi hε (one_div_le_one_div_of_le two_pos J2) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((dist_box _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end Setup

end AbcFoundations.Heights
