module

public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalStep
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.MarkovInequality
import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.Projections
import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.Construction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Step

theorem Most.choice' {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → PrimeWindow₂ C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : Most ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ Most (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (PrimeWindow₂ C₀ J)
  set good : Finset (PrimeWindow₂ C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine Scale.card_filter_lt_le _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have markov : Most ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine of_finset _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact PrimeWindow₂.card_le good
  exact (markov.and hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem seed_near (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G : A.M.F), Seed d 𝒮 B G (s.er a) (s.lam ^ c) → dist G (prZ B.Y G) ≤ 3 * s.er a := by
  filter_upwards [op_dist hA h₀ 1, eventually_fit_of_unif n (le_trans (by norm_num) h₀), Fit.hat, eventually_primeCount_pos h₀, eventually_mul_tinyError_le_error 1 a,
    eventually_error_pos_antitone, ev_t 4, ev_lam 2 1, ev_J 1 c, ev_J_ge 1] with s hd fit hat hP ti er ht hl hJ hJ₁ 𝒮 j hj B G hG
  have size : s.base n C₀ ≤ s.sz n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have unif : Unif B.Y := (unif_pair_iff.1 (B.unif (s.two_le_sz ..) (s.two_le_sz ..))).2.1
  have fitY := fit _ B.Y size unif
  refine dist_fixedProj_le_bruhatTits B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.GIsNormalPoint j hj.le).eqv) fitY.1 g
  rw [show variableMap₂ g (iv B.Y) = iv (variableMap₂ g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have quarter : s.er a ≤ 1 / 4 := (er.2.1 ha).trans (by rw [Sc.er, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.and hG.lift).and read).exists_good (by linarith) hP
  obtain ⟨E, hE⟩ := hat fitY p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFiltration p.1 (g • G)) (A.reduceFiltration p.1 G) ((𝒮 p).inc ((𝒮 p).T.G j E))]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem potential {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.mean = 0) (hG : G.mean = 0) (hyX : dist y (prZ B.X y) ≤ κ)
    (hGY : dist G (prZ B.Y G) ≤ ε) (off : ∃ I, LivesOn I G ∧ nm q B.lX ∉ I) (hz : dist z₀ (y ⊞₂ ϱ • G) ≤ κ)
    (pos : ip z₀ (prZ B.Y G) ≤ ip u (prZ B.Y G)) (hu : |u.mean| ≤ κ) (hκ : κ ≤ 1) (hm : nrm y + ϱ * nrm G + 1 ≤ m) :
    nrm (prZ B.X u) ^ 2 ≤ nrm y ^ 2 - (nrm z₀ ^ 2 - nrm u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (unif_pair_iff.1 (B.unif hq hq')).2.2
  have κ₀ : 0 ≤ κ := dist_nonneg.trans hz
  have ϱ₀ : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨cX, clX⟩ := cone_fix (X := A.M.F) B.X
  obtain ⟨cY, clY⟩ := cone_fix (X := A.M.F) B.Y
  have orth : ∀ x : A.M.F, ip x (prZ B.X y) = 0 → |ip x y| ≤ nrm x * κ := fun x hx => by
    simpa [hx] using (abs_coneInner_sub_le x y (prZ B.X y)).trans (mul_le_mul_of_nonneg_left hyX (nrm_nonneg x))
  have hyG : |ip G y| ≤ nrm G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact orth G (inner_eq_zero_of_inN_of_livesOn (Finset.disjoint_singleton_right.2 hX) (inInvariantPolarCone_of_mean_eq_zero₂ hG) hI
      (livesOn_proj (dependsOn_coord q B.lX) y))
  have hyG' := orth _ (N_var indep.symm (inInvariantPolarCone_of_mean_eq_zero₂ (mean_proj_eq_zero B.Y hG)) (fix_proj₂ _ _) (fix_proj₂ _ _))
  have pyth : nrm (prZ B.Y G) ^ 2 = nrm G ^ 2 - dist G (prZ B.Y G) ^ 2 := nrm_proj_sq cY clY G
  have short : nrm (prZ B.Y G) ≤ nrm G := nrm_proj_le cY clY G
  have low : ϱ * nrm (prZ B.Y G) ^ 2 - 2 * κ * nrm (prZ B.Y G) ≤ ip u (prZ B.Y G) := by
    have self : ip G (prZ B.Y G) = nrm (prZ B.Y G) ^ 2 := (proj_cone cY clY G).2.1
    have box := coneInner_box_superadditive (prZ B.Y G) y (ϱ • G)
    have lip := (product_sub_product_le (prZ B.Y G) (y ⊞₂ ϱ • G) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (nrm_nonneg _))
    rw [coneInner_smul_right, coneInner_comm _ G, self] at box
    rw [coneInner_comm _ z₀] at lip
    linarith [(abs_le.1 hyG').1]
  have projY : _ ≤ nrm (prZ B.Y u) ^ 2 := sq_le_nrm_proj cY clY (fix_proj₂ B.Y G) ϱ₀ (by positivity) low
  have split : nrm (prZ B.X u) ^ 2 + nrm (prZ B.Y u) ^ 2 ≤ nrm u ^ 2 + nrm (pr0 u) ^ 2 :=
    two isCone_isRenamingInvariant.1 isCone_isRenamingInvariant.2 cX clX cY clY (fun x hx => by
      rw [show Hadamard.proj _ x = pr0 x from proj_eq_projInvariant_of_indep indep hx]
      exact (proj_cone isCone_isRenamingInvariant.1 isCone_isRenamingInvariant.2 x).1) u
  have inv : nrm (pr0 u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) ((norm_projInvariant_le_abs_mean u).trans hu) 2
  have boxsq := nrm_box_sq y (ϱ • G)
  have boxle := nrm_box_le y (ϱ • G)
  rw [nrm_smul] at boxsq boxle
  rw [coneInner_smul_right, coneInner_comm y] at boxsq
  have up : nrm z₀ ^ 2 ≤ (nrm (y ⊞₂ ϱ • G) + κ) ^ 2 :=
    pow_le_pow_left₀ (nrm_nonneg _) ((nrm_le_add_dist _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (prZ B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg hGY 2
  have y₀ := nrm_nonneg y
  have G₀ : 0 ≤ ϱ * nrm G := mul_nonneg ϱ₀ (nrm_nonneg G)
  have e₁ : κ * (ϱ * nrm (prZ B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * nrm (y ⊞₂ ϱ • G) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * ip G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hyG).2 ϱ₀
    have : κ * (ϱ * nrm G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [pyth] at projY
  linarith
omit hA in
private theorem choose_nodes : ∀ᶠ s : Sc in adm, ∀ (r : ℕ) (z : Fin (s.nS C₀ + 1) → A.M.F)
    (err : PrimeWindow₂ C₀ s.J → (Fin (2 * r) → Fin (s.nS C₀ + 1)) → ℝ), (r : ℝ) * s.th 16 ≤ s.lam ^ 4 →
    (∀ i, OnMesh (z i) (s.th 16) (r * s.th 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.th 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (succNode ℚ ∘ σ) ∧
      nrm (loFib A.mass (succNode ℚ) (s.th 16) r z σ 0) ^ 2 -
        (𝔼 i, ip (z i) (loFib A.mass (succNode ℚ) (s.th 16) r z σ (succNode ℚ i))) ≤ 1 ∧
      Most (s.ti 1) fun p => err p σ ≤ 1 ∧ Function.Injective (succNode (Kbar p.1) ∘ σ) ∧
        ∀ v, succNode (Kbar p.1) (σ v) ≠ 0 := by
  filter_upwards [ev_sizes h₀, ev_lam_ge 11, eventually_primeCount_pos h₀, eventually_error_pos_antitone] with s sizes hl hP anti r z err hr hz e₀ e₁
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
private theorem exists_shadows (a' : ℕ) : ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), Seed d 𝒮 B G ς D' → State d 𝒮 B y R D ε →
    Label d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → nrm y ≤ 2 * s.t * s.lam → (r : ℝ) * s.th 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : PrimeWindow₂ C₀ s.J → (Fin (2 * r) → Fin (s.nS C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.th 16 : ℝ) ^ 2) ∧ Most (ε + ς + s.ti 16) fun p =>
        InRange (u p) (R + 2 * s.lam * s.t) ∧
        Sh (𝒮 p).T j (ε * s.lam + s.er a' * s.lam) (readOn B.X (prZ B.X (u p))) ∧
        ∀ σ, Function.Injective (succNode (Kbar p.1) ∘ σ) →
          dist (loFib (A.res p.1).mass (succNode _) (s.th 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).inc (u p)) ≤ √(err p σ) + (ε * s.lam + hiN s.eta s.lam * ς + 3 * s.ti 16) + 1 := by
  classical
  filter_upwards [step_loc n h₀ a', ev_t 3, ev_lam_ge 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨bad, card, good⟩ := (hy.shadow.and hG.lift).and hz.red
  have one : ∀ p : PrimeWindow₂ C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.nS C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.th 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ bad →
        InRange u (R + 2 * s.lam * s.t) ∧ Sh (𝒮 p).T j (ε * s.lam + s.er a' * s.lam) (readOn B.X (prZ B.X u)) ∧
        ∀ σ, Function.Injective (succNode (Kbar p.1) ∘ σ) →
          dist (loFib (A.res p.1).mass (succNode _) (s.th 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).inc u) ≤ √(err σ) + (ε * s.lam + hiN s.eta s.lam * ς + 3 * s.ti 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ bad
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, near⟩, lift⟩, red⟩ := good p hp
    have size : nrm (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := nrm_le_add_dist ((𝒮 p).inc (yo B.X)) (A.reduceFiltration p.1 y)
      rw [((𝒮 p).inc_mean _).2, (mean_reduction_and_norm_reduction p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.eta s.lam * ς + 3 * s.ti 16) r (A.reduceFiltration p.1 z₀) sh range size hz.low hr
      ((inRange_reduction_and_onMesh_reduction p.1).2 hz.mesh) fun E hE => by
        have box := dist_box (A.reduceFiltration p.1 y) (hiN s.eta s.lam • A.reduceFiltration p.1 G) ((𝒮 p).inc (yo B.X))
          (hiN s.eta s.lam • (𝒮 p).inc ((𝒮 p).T.G j E))
        rw [HCone.dist_smul] at box
        rw [(𝒮 p).inc_box, (𝒮 p).inc_smul]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN s.eta s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, bad, card, e₂⟩
private theorem nrm_drop (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), Seed d 𝒮 B G (s.er a) (s.lam ^ c) →
    State d 𝒮 B y R D ε → Label d C₀ s y G R D' r z₀ → nrm y ≤ 2 * s.t * s.lam → nrm u ≤ s.lam ^ 4 →
    u.mean = z₀.mean → ip z₀ (prZ B.Y G) ≤ ip u (prZ B.Y G) → dist y' (prZ B.X u.ctr) ≤ s.ti 16 →
    Ψ ≤ nrm z₀ ^ 2 - nrm u ^ 2 + 2 → nrm y' ^ 2 ≤ nrm y ^ 2 - Ψ + 40 * s.er a * s.lam ^ 2 := by
  filter_upwards [seed_near hA h₀ a c ha, ev_t 3, ev_lam 140 1, ev_lam_ge 10, ev_one_le a, eventually_error_pos_antitone]
    with s seed ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos near hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := upperEnd_le_two_mul l₀.le (by linarith)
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
  have nG : nrm G ≤ s.t + 1 := (hG.rat.range.nrm_le A.mass).1
  have total : nrm y + hiN s.eta s.lam * nrm G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ nG (nrm_nonneg G) (by positivity)
    nlinarith
  have pot := potential B (s.two_le_sz ..) (s.two_le_sz ..) hy.rat.mean hG.rat.mean hy.nearK (seed 𝒮 j hj B G hG)
    hG.off (hz.near.trans mesh) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.ti 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.ti 2 * (7 * s.t * s.lam) = s.ti 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.ti 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN s.eta s.lam : ℝ) ^ 2 * (3 * s.er a) ^ 2 ≤ 36 * s.er a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (hiN s.eta s.lam : ℝ) ^ 2 * (9 * s.er a * s.er a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.er a * 1) := by gcongr; exact anti.2.1 (Nat.zero_le a)
      _ = 36 * s.er a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.er a * s.lam ^ 2 := by nlinarith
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
theorem g_step (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G y : A.M.F) (R D ε : ℝ), Seed d 𝒮 B G (s.er a) (s.lam ^ c) → State d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → nrm y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ State d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.er a') ∧
      nrm y' ^ 2 ≤ nrm y ^ 2 - Ψ + s.er a' * s.lam ^ 2 ∧ Moves B y G (s.er a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := exists_label hA h₀ c
  obtain ⟨C₂, proj⟩ := op_proj (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, exists_shadows (d := d) (n := n) h₀ a', choose_nodes (A := A) h₀, ev_fibres hA h₀,
    nrm_drop (n := n) hA h₀ (a' + 1) c (by omega), ev_sizes h₀, ev_t 2, ev_lam 4 1, ev_lam_ge 10, ev_J 3 (C₁ + 42),
    ev_J_ge 2, eventually_error_pos_antitone, eventually_mul_pow_mul_error_le 40 0 a', ev_one_le (a' + 1), eventually_mul_tinyError_le_error 4 (a' + 1)]
    with s label proj shadows nodes fibres drop sizes ht hl hl' hJ hJ' anti er one ti
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pw : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.th 16 := by rw [← NNReal.coe_pos, coe_th l₀.le]; exact anti.2.2.1 16
  have tenth : ∀ k, 1 ≤ k → s.ti k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.ti, pow_one, one_div]; gcongr)
  have t₁₆ := tenth 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at er hl
  have er₀ := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.th 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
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
    have d₅ := mul_le_mul_of_nonneg_right (upperEnd_le_two_mul l₀.le (by linarith)) er₀.le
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
