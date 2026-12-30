module

public import AbcConjecture.Foundations.Heights.Transfer.NodeIncrementLimit
import AbcConjecture.Foundations.Heights.PlaceTransfer.FixedPoints
import AbcConjecture.Foundations.Heights.PlaceTransfer.FourNodes
import AbcConjecture.Foundations.HarderNarasimhan.DirectSum

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
private theorem twist_𝔞_nonneg (τ : S.data.Twist) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.tendsto_log.2 dist_nonneg).trans (τ.h𝔞 ⟨0, hm⟩)

private theorem twist_bound_nonneg (τ : S.data.Twist) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [LimData.Twist.bound, hm]
  · exact mul_nonneg (by positivity) (S.twist_𝔞_nonneg τ hm)

private theorem exists_twistPts (τ : S.data.Twist) :
    ∃ (g : GroupSeq) (I : Fin τ.m → ℕ → Finset Name) (n : Fin τ.m → S.Pts),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.BdPts (τ.u k) (n k) ∧
        S.pt (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ supp (τ.u k i), ∀ h ∈ stab (fine (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.exists_fixedPts (τ.ok k)
    (fun i => (stab (fine (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n bd e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨bd k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh

theorem exists_finTwist (τ : S.data.Twist) : ∃ ν : ℕ → Arith.Twist S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.Rep y x.1 → Tendsto (fun i => S.d.Dnu (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.gain x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.Fin' (y i) ∧
      HarderNarasimhan.IsIntegerLabel (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ HCone.nrm (y i).ctr ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.Dnu (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [Degree.Dnu_triv, LimData.Twist.gain] using (Adm.tendsto_ht hy.1).1
    · filter_upwards [hy, S.scale_pos] with i hi pos
      simp only [Degree.Dnu_triv, LimData.Twist.bound, hm]
      have := S.d.D_nonneg hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.exists_twistPts τ
  choose ν blk mem pts sum using fun i =>
    exists_twist_of_blocks hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (mem_supp.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have cop : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.disj h
    have lim := (Adm.tendsto_ht hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.tendsto_sum_b (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [cop] with i hi
    rw [Degree.Dnu, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.twist_𝔞_nonneg τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.sum_dist_le (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.h𝔞 k).trans_lt ha)
    filter_upwards [hy, size, S.scales, S.twist_increment_error_le (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, hJ, _⟩ err
    have ss := S.hA.twistGain τ.m (fun k => I k i) (g i) (ν i) (blk i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => pts i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [pts i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1

theorem ss (τ : S.data.Twist) (x : S.X) : -S.D x + τ.gain x ≤ τ.bound * nrm x := by
  obtain ⟨ν, -, lim, bound⟩ := S.exists_finTwist τ
  obtain ⟨y, hy, least⟩ := S.exists_least x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.rpow_le K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.scales] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.gain x) ≤ τ.bound * (nrm x + ε) + ε := fun ε hε => by
    have norm := S.le_mul_lam hy.tendsto_nrm.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (nrm x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.scale_pos] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (nrm x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith

private theorem exp_of_le {a c : ℕ → ℕ} (hc : R.Exp (cst c)) (h : ∀ i, a i ≤ c i) : R.Exp (cst a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i

theorem ub {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.Exp (cst c)) : ∀ (τ : S.data.Twist) (A₀ A₁ : ℝ≥0) (z₀ z₁ zi y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.bdd A₀ → z₁ ∈ S.bdd A₀ → zi ∈ S.bdd A₀ → y ∈ S.bdd A₁ →
    -S.D y + τ.gain y + S.finiteIncrement a y z₀ + S.finiteIncrement b y z₁ + S.finiteIncrement c y zi + S.realIncrement a c y z₀ ≤
      (LimitPlaceIndex.fin c).depth R * (nrm y * (S.LimitTripleNorm z₀ z₁ zi + nrm y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.gain z₀) + (S.D z₁ - τ.gain z₁) + (S.D zi - τ.gain zi)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ zi y cop b₀ b₁ bi by'
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.exists_finTwist τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.exists_standard b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.exists_standard b₁
  obtain ⟨xi, ri, ei, ii⟩ := S.exists_standard bi
  obtain ⟨w, rw, ew, iw⟩ := S.exists_standard by'
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendsto_range A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendsto_range A₁
  have int : ∀ i v, HarderNarasimhan.IsIntegerLabel (![x₀ i, x₁ i, xi i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (iw i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.Fin' (![x₀ i, x₁ i, xi i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, ri.1.fin i, rw.1.fin i]
  choose h' fin' int' nrm' ineq using fun i =>
    upper_bound_at_index S.hA.abcPoint (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 cop] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendsto_realIncrement hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.le_mul_lam l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.le_mul_lam l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendsto_finiteIncrement (exp_of_le hc fun i => (hac i).2) rw r₀)).add
    (S.tendsto_finiteIncrement (exp_of_le hc hbc) rw r₁)).add (S.tendsto_finiteIncrement hc rw ri)).add real
  have right := (hc.tendsto_log.1.mul ((rw.tendsto_nrm.2.1.mul ((S.tendsto_norm_threeNode_div r₀ r₁ ri).add rw.tendsto_nrm.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim zi xi ri))
  rw [e₀, e₁, ei] at right
  rw [ew] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.le_mul_lam total (lt_add_of_pos_right _ hε)
    have ss := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.scales,
        R.rpow_le (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ hJ
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨fin' i, int' i, by linarith, (nrm' i).trans hi⟩)
    filter_upwards [ss, off, range, S.upper_bound_error_le (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.scales]
      with i ss off range err ⟨hl, hJ, _⟩
    have := ineq i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [tri]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.twist_bound_nonneg τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.sz (fun i => Real.log (c i)) * (HCone.nrm y.1 * (_ + HCone.nrm y.1) + _) + _ + _
  linarith

end Setup

end AbcFoundations.Heights
