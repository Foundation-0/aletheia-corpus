module
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalStep
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.MarkovInequality
import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.Projections
import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.Construction
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Step.Construction
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Statement
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalStep
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone Step
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.AbcNumberFields.LiftsT.seed_near (a c : ℕ) (ha : 1 ≤ a)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hal0 : a + 1 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) (hbe0 : c + 1 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G : A.M.F), AbcNumberFields.LiftsT.Seed d 𝒮 B G ((AbcNumberFields.LiftsT.er s) a) (s.lam ^ c) → dist G (prZ B.Y G) ≤ 3 * (AbcNumberFields.LiftsT.er s) a := by
  filter_upwards [AbcNumberFields.LiftsT.op_dist hA h₀ 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_fit_of_uniform_atScale n (le_trans (by norm_num) h₀),
    AbcNumberFields.LiftsT.Fit_hat,
    AbcNumberFields.LiftsT.eventually_primeCount_pos_atScale h₀,
    AbcNumberFields.LiftsT.eventually_mul_ti_one_le_er_atScale 1 a (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.ev_t 4 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam 2 1 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J 1 c (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hd fit hat hP ti er ht hl hJ hJ₁ 𝒮 j hj B G hG
  clear hal0 hbe0
  have size : s.base n C₀ ≤ s.sz n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have unif : Unif B.Y := (unif_pair_iff.1 (B.unif (s.two_le_sz ..) (s.two_le_sz ..))).2.1
  have fitY := fit _ B.Y size unif
  refine dist_fixedProj_le_bruhatTits B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.GIsNormalPoint j hj.le).eqv) fitY.1 g
  rw [show variableMap₂ g (iv B.Y) = iv (variableMap₂ g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have quarter : (AbcNumberFields.LiftsT.er s) a ≤ 1 / 4 := (er.2.1 ha).trans (by rw [AbcNumberFields.LiftsT.er, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.and hG.lift).and read).exists_good (by linarith) hP
  obtain ⟨E, hE⟩ := hat fitY p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFiltration p.1 (g • G)) (A.reduceFiltration p.1 G) ((𝒮 p).inc ((𝒮 p).T.G j E))]
omit hA in
private theorem _root_.AbcNumberFields.LiftsT.choose_nodes
    [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (r : ℕ) (z : Fin (s.nS C₀ + 1) → A.M.F)
    (err : PrimeWindow₂ C₀ s.J → (Fin (2 * r) → Fin (s.nS C₀ + 1)) → ℝ), (r : ℝ) * s.th 16 ≤ s.lam ^ 4 →
    (∀ i, OnMesh (z i) (s.th 16) (r * s.th 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.th 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (succNode ℚ ∘ σ) ∧
      nrm (loFib A.mass (succNode ℚ) (s.th 16) r z σ 0) ^ 2 -
        (𝔼 i, ip (z i) (loFib A.mass (succNode ℚ) (s.th 16) r z σ (succNode ℚ i))) ≤ 1 ∧
      Most (s.ti 1) fun p => err p σ ≤ 1 ∧ Function.Injective (succNode (Kbar p.1) ∘ σ) ∧
        ∀ v, succNode (Kbar p.1) (σ v) ≠ 0 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_sizes_Step h₀,
    AbcNumberFields.LiftsT.ev_lam_ge 11 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_primeCount_pos_atScale h₀,
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.th 16 := by rw [← NNReal.coe_pos, coe_th l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (succNode ℚ : Fin (s.nS C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have mesh : 5 * r * (s.th 16 : ℝ) ^ 2 ≤ 5 * s.ti 12 :=
    calc 5 * r * (s.th 16 : ℝ) ^ 2 = 5 * (s.th 16 * (r * s.th 16)) := by ring
      _ ≤ 5 * (s.th 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.ti 12 := by rw [coe_th l₀.le, ti_add_mul_lam_pow l₀ 12 4]
  have exch := (lo_exchange A.mass pos (spread_of_injective inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans mesh
  have low : ∀ σ, -s.lam ^ 8 ≤ nrm (loFib A.mass (succNode ℚ) (s.th 16) r z σ 0) ^ 2 -
      (𝔼 i, ip (z i) (loFib A.mass (succNode ℚ) (s.th 16) r z σ (succNode ℚ i))) +
      leaveOneOutDegree A.mass (succNode ℚ) (s.th 16) r z σ := fun σ => by
    have : (𝔼 i, ip (z i) (loFib A.mass (succNode ℚ) (s.th 16) r z σ (succNode ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (abs_coneInner_le _ _)).trans
        (mul_le_mul (((hz i).2.nrm_le A.mass).1.trans hr) (((loFib_range A.mass σ _).nrm_le A.mass).1.trans hr)
          (nrm_nonneg _) (by positivity))
    linarith [leaveOneOutDegree_nonneg A.mass (ν := succNode ℚ) (ϑ := s.th 16) (z := z) σ,
      sq_nonneg (nrm (loFib A.mass (succNode ℚ) (s.th 16) r z σ 0))]
  have mean : ∀ p : PrimeWindow₂ C₀ s.J, (𝔼 σ, (err p σ + 2 * worse (succNode (Kbar p.1)) σ)) ≤ 6 * s.ti 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have rare : (𝔼 σ : Fin (2 * r) → Fin (s.nS C₀ + 1), worse (succNode (Kbar p.1)) σ) ≤ _ :=
      expect_worse (spread_mod (K := Kbar p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.ti 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.ti 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.ti; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans mesh, rare.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := Most.choice' _ (fun σ p => err p σ + 2 * worse (succNode (Kbar p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (worse_nonneg σ))) exch (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (Most.of_forall le_rfl mean)
  have t₁ : s.ti 12 * s.lam ^ 11 = s.ti 1 := ti_add_mul_lam_pow l₀ 1 11
  have t₂ : s.ti 1 * s.lam = 1 := by rw [Sc.ti, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.ti 12 ≤ s.ti 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.ti 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.ti 12 + (5 * s.ti 12 + s.lam ^ 8) / s.lam ^ 11) / s.ti 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.ti 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : Most (s.ti 1) fun p => err p σ ≤ 1 ∧ Function.Injective (succNode (Kbar p.1) ∘ σ) ∧
      ∀ v, succNode (Kbar p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [worse_nonneg (ν := succNode (Kbar p.1)) σ], good_of_worse_lt (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.exists_good (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [leaveOneOutDegree_nonneg A.mass (ν := succNode ℚ) (ϑ := s.th 16) (z := z) σ]
omit hA in
private theorem _root_.AbcNumberFields.LiftsT.exists_shadows (a' : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hal0 : 2 * a' + 3 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), AbcNumberFields.LiftsT.Seed d 𝒮 B G ς D' → AbcNumberFields.LiftsT.State d 𝒮 B y R D ε →
    AbcNumberFields.LiftsT.Label d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → nrm y ≤ 2 * (AbcNumberFields.LiftsT.tt s) * s.lam → (r : ℝ) * s.th 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : PrimeWindow₂ C₀ s.J → (Fin (2 * r) → Fin (s.nS C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.th 16 : ℝ) ^ 2) ∧ Most (ε + ς + s.ti 16) fun p =>
        InRange (u p) (R + 2 * s.lam * (AbcNumberFields.LiftsT.tt s)) ∧
        Sh (𝒮 p).T j (ε * s.lam + (AbcNumberFields.LiftsT.er s) a' * s.lam) (readOn B.X (prZ B.X (u p))) ∧
        ∀ σ, Function.Injective (succNode (Kbar p.1) ∘ σ) →
          dist (loFib (A.res p.1).mass (succNode _) (s.th 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).inc (u p)) ≤ √(err p σ) + (ε * s.lam + hiN (AbcNumberFields.LiftsT.eta s) s.lam * ς + 3 * s.ti 16) + 1 := by
  classical
  filter_upwards [AbcNumberFields.LiftsT.step_loc n h₀ a' (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_t 3 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam_ge 0 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  clear hal0
  obtain ⟨bad, card, good⟩ := (hy.shadow.and hG.lift).and hz.red
  have one : ∀ p : PrimeWindow₂ C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.nS C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.th 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ bad →
        InRange u (R + 2 * s.lam * (AbcNumberFields.LiftsT.tt s)) ∧ Sh (𝒮 p).T j (ε * s.lam + (AbcNumberFields.LiftsT.er s) a' * s.lam) (readOn B.X (prZ B.X u)) ∧
        ∀ σ, Function.Injective (succNode (Kbar p.1) ∘ σ) →
          dist (loFib (A.res p.1).mass (succNode _) (s.th 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).inc u) ≤ √(err σ) + (ε * s.lam + hiN (AbcNumberFields.LiftsT.eta s) s.lam * ς + 3 * s.ti 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ bad
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, near⟩, lift⟩, red⟩ := good p hp
    have size : nrm (yo B.X) ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 * s.lam := by
      have h₁ := nrm_le_add_dist ((𝒮 p).inc (yo B.X)) (A.reduceFiltration p.1 y)
      rw [((𝒮 p).inc_mean _).2, (mean_reduction_and_norm_reduction p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * (AbcNumberFields.LiftsT.tt s) + ε) * s.lam ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN (AbcNumberFields.LiftsT.eta s) s.lam * ς + 3 * s.ti 16) r (A.reduceFiltration p.1 z₀) sh range size hz.low hr
      ((inRange_reduction_and_onMesh_reduction p.1).2 hz.mesh) fun E hE => by
        have box := dist_box (A.reduceFiltration p.1 y) (hiN (AbcNumberFields.LiftsT.eta s) s.lam • A.reduceFiltration p.1 G) ((𝒮 p).inc (yo B.X))
          (hiN (AbcNumberFields.LiftsT.eta s) s.lam • (𝒮 p).inc ((𝒮 p).T.G j E))
        rw [HCone.dist_smul] at box
        rw [(𝒮 p).inc_box, (𝒮 p).inc_smul]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN (AbcNumberFields.LiftsT.eta s) s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, bad, card, e₂⟩
private theorem _root_.AbcNumberFields.LiftsT.nrm_drop (a c : ℕ) (ha : 1 ≤ a)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hal0 : a + 1 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) (hbe0 : c + 1 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), AbcNumberFields.LiftsT.Seed d 𝒮 B G ((AbcNumberFields.LiftsT.er s) a) (s.lam ^ c) →
    AbcNumberFields.LiftsT.State d 𝒮 B y R D ε → AbcNumberFields.LiftsT.Label d C₀ s y G R D' r z₀ → nrm y ≤ 2 * (AbcNumberFields.LiftsT.tt s) * s.lam → nrm u ≤ s.lam ^ 4 →
    u.mean = z₀.mean → ip z₀ (prZ B.Y G) ≤ ip u (prZ B.Y G) → dist y' (prZ B.X u.ctr) ≤ s.ti 16 →
    Ψ ≤ nrm z₀ ^ 2 - nrm u ^ 2 + 2 → nrm y' ^ 2 ≤ nrm y ^ 2 - Ψ + 40 * (AbcNumberFields.LiftsT.er s) a * s.lam ^ 2 := by
  filter_upwards [AbcNumberFields.LiftsT.seed_near (n := n) hA h₀ a c ha (AbcNumberFields.LiftsT.lv (by intro _ _; omega)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_t 3 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam 140 1 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_lam_ge 10 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_one_le a (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale]
    with s seed ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos near hΨ
  clear hal0 hbe0
  have l₀ : 0 < s.lam := by linarith
  have ϱ := AbcNumberFields.LiftsT.hiN_le_two_mul_lam_of_one_le l₀.le (by linarith)
  have t₁ : s.ti 1 * s.lam = 1 := by rw [Sc.ti, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.ti 2 * s.lam = s.ti 1 := by simpa using ti_add_mul_lam_pow l₀ 1 1
  have t₃ : s.ti 3 * s.lam = s.ti 2 := by simpa using ti_add_mul_lam_pow l₀ 2 1
  have t₄ : s.ti 16 ≤ s.ti 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.ti 16 * s.lam ^ 4 ≤ s.ti 1 := (ti_add_mul_lam_pow l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have p₁₆ := anti.2.2.1 16
  have tenth : 10 * s.ti 1 ≤ 1 := by nlinarith
  have mesh : 3 * s.ti 16 ≤ s.ti 2 := by nlinarith
  have nG : nrm G ≤ (AbcNumberFields.LiftsT.tt s) + 1 := (hG.rat.range.nrm_le A.mass).1
  have total : nrm y + hiN (AbcNumberFields.LiftsT.eta s) s.lam * nrm G + 1 ≤ 7 * (AbcNumberFields.LiftsT.tt s) * s.lam := by
    have := mul_le_mul ϱ nG (nrm_nonneg G) (by positivity)
    nlinarith
  have pot := potential B (s.two_le_sz ..) (s.two_le_sz ..) hy.rat.mean hG.rat.mean hy.nearK (seed 𝒮 j hj B G hG)
    hG.off (hz.near.trans mesh) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.ti 2 * (7 * (AbcNumberFields.LiftsT.tt s) * s.lam) ≤ 1 :=
    calc 20 * s.ti 2 * (7 * (AbcNumberFields.LiftsT.tt s) * s.lam) = s.ti 2 * s.lam * (140 * (AbcNumberFields.LiftsT.tt s) ^ 1) := by ring
      _ ≤ s.ti 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN (AbcNumberFields.LiftsT.eta s) s.lam : ℝ) ^ 2 * (3 * (AbcNumberFields.LiftsT.er s) a) ^ 2 ≤ 36 * (AbcNumberFields.LiftsT.er s) a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (hiN (AbcNumberFields.LiftsT.eta s) s.lam : ℝ) ^ 2 * (9 * (AbcNumberFields.LiftsT.er s) a * (AbcNumberFields.LiftsT.er s) a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * (AbcNumberFields.LiftsT.er s) a * 1) := by gcongr; exact anti.2.1 (Nat.zero_le a)
      _ = 36 * (AbcNumberFields.LiftsT.er s) a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ (AbcNumberFields.LiftsT.er s) a * s.lam ^ 2 := by nlinarith
  have close : nrm y' ≤ nrm (prZ B.X u) + 3 * s.ti 16 := by
    have h₁ := (dist_proj_proj_le₂ B.X u.ctr u).trans_eq (dist_centered_self u)
    rw [mean] at h₁
    linarith [nrm_le_add_dist y' (prZ B.X u.ctr), nrm_le_add_dist (prZ B.X u.ctr) (prZ B.X u), hz.mean]
  have short : nrm (prZ B.X u) ≤ s.lam ^ 4 := (nrm_proj_le (cone_fix B.X).1 (cone_fix B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (nrm_nonneg _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short p₁₆.le
  have e₆ : s.ti 16 * s.ti 16 ≤ s.ti 1 * s.ti 1 :=
    mul_self_le_mul_self p₁₆.le (anti.2.2.2 (by norm_num))
  have e₇ : s.ti 1 * (10 * s.ti 1) ≤ s.ti 1 * 1 := by gcongr
  linarith
theorem _root_.AbcNumberFields.LiftsT.g_step (a' : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hal0 : 2 * a' + 3 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∃ a : ℕ, a = a' + 1 ∧ (∀ c : ℕ, c + 95 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be → ∃ C' : ℕ, C' = c + 622 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G y : A.M.F) (R D ε : ℝ), AbcNumberFields.LiftsT.Seed d 𝒮 B G ((AbcNumberFields.LiftsT.er s) a) (s.lam ^ c) → AbcNumberFields.LiftsT.State d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → nrm y ≤ 2 * (AbcNumberFields.LiftsT.tt s) * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ AbcNumberFields.LiftsT.State d 𝒮 B y' (R + 4 * s.lam * (AbcNumberFields.LiftsT.tt s)) (D + s.lam ^ C') (ε + (AbcNumberFields.LiftsT.er s) a') ∧
      nrm y' ^ 2 ≤ nrm y ^ 2 - Ψ + (AbcNumberFields.LiftsT.er s) a' * s.lam ^ 2 ∧ AbcNumberFields.LiftsT.Moves B y G ((AbcNumberFields.LiftsT.er s) a') (3 * √Ψ + 1))) := by
  refine ⟨a' + 1, by omega, fun c hbe0 => ?_⟩
  obtain ⟨C₁, eqn1, label⟩ := AbcNumberFields.LiftsT.exists_label_Step hA h₀ c (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  obtain ⟨C₂, eqn2, proj⟩ := AbcNumberFields.LiftsT.op_proj (n := n) hA h₀ 16 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 43, by omega, ?_⟩
  filter_upwards [label,
    proj,
    AbcNumberFields.LiftsT.exists_shadows (d := d) (n := n) h₀ a' (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.choose_nodes (A := A) h₀,
    AbcNumberFields.LiftsT.ev_fibres hA h₀,
    AbcNumberFields.LiftsT.nrm_drop (n := n) hA h₀ (a' + 1) c (by omega) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_sizes_Step h₀,
    AbcNumberFields.LiftsT.ev_t 2 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam 4 1 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_lam_ge 10 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_J 3 (C₁ + 42) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J_ge 2 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale 40 0 a' (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_one_le (a' + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_mul_ti_one_le_er_atScale 4 (a' + 1) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))]
    with s label proj shadows nodes fibres drop sizes ht hl hl' hJ hJ' anti er one ti
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  clear hal0 hbe0 eqn1 eqn2
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pw : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.th 16 := by rw [← NNReal.coe_pos, coe_th l₀.le]; exact anti.2.2.1 16
  have tenth : ∀ k, 1 ≤ k → s.ti k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.ti, pow_one, one_div]; gcongr)
  have t₁₆ := tenth 16 (by norm_num)
  have lt : 20 ≤ s.lam * (AbcNumberFields.LiftsT.tt s) := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at er hl
  have er₀ := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.th 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * (AbcNumberFields.LiftsT.tt s)) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, pw (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.th 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := shadows 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (g_step_range _).2 hz.mesh) e₀ e₁
  have c₁ := pw (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := pw (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := fibres r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.mesh hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := expect_dist_sq (W := A.toLeveledPartitionPartyModel) (succNode ℚ) (s.th 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := loFib A.mass (succNode ℚ) (s.th 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).mean = z₀.mean := loFib_mean A.mass pos inj z₀ hz.mesh (fun i a => A.act_length _ _ _) 0
  have small : |(ξ 0).mean| ≤ 2 * s.ti 16 := mean ▸ hz.mean
  have range : InRange (ξ 0) (r * s.th 16) := loFib_range A.mass σ 0
  obtain ⟨y', rat, near, lift⟩ := proj 𝒮 B.X (ξ 0).ctr _ _ uo ⟨_, dependsOn_coord _ _⟩ (IsRat.ctr hA fin range)
    (by linarith [pw (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.nS C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (succNode ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, pw (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), pw (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (Hadamard.dist_proj_le ((cone_fix B.X).1.cconv (cone_fix B.X).2) y' (fix_proj₂ B.X _)).trans
      (near.trans (anti.2.2.2 (by norm_num)))
  ·
    have unif : Unif B.X := (unif_pair_iff.1 (B.unif (s.two_le_sz ..) (s.two_le_sz ..))).1
    refine (((shadow.and good).and red).and lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (readOn_eqv unif (fix_proj₂ B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.prZ B.X).mono (by linarith)
    have d₁ := (lipschitz_dist_reduction_le p.1 (ξ 0).ctr (ξ 0)).trans_eq (dist_centered_self _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have d₄ : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have d₅ := mul_le_mul_of_nonneg_right (AbcNumberFields.LiftsT.hiN_le_two_mul_lam_of_one_le l₀.le (by linarith)) er₀.le
    have d₆ := mul_le_mul_of_nonneg_right er l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [tenth 21 (by norm_num)]
  ·
    have product : ip z₀ (prZ B.Y G) ≤ ip (ξ 0) (prZ B.Y G) :=
      loFib_pos A.mass pos inj z₀ _ hz.mesh (fun i a => by
        rw [g_ind, ← inner_smul_invariant (B.g (i + 1)) (Fil.ind (z₀.step a)), fix_proj₂ B.Y G _ (B.shiftCoordSnd _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.nrm_le A.mass).1.trans hr') mean product
      near (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right er (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.and red).and hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have few : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, pw (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := move_at p.1 few (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.reduceFiltration p.1 z₀)]
    linarith [tenth 21 (by norm_num)]
end AbcFoundations.JetTheory
