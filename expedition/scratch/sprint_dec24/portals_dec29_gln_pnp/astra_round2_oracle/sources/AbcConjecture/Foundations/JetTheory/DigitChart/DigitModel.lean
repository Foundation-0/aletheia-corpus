module

public import AbcConjecture.Foundations.JetTheory.DigitChart.Plane
public import AbcConjecture.Foundations.JetTheory.DigitChart.NearCurves

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {η l : ℝ}

theorem windowIndicator_eq_zero_or_one (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  by_cases h : μ ∈ win η l <;> simp [windowIndicator, h]
theorem isBoundedBorelProfile_complA (η l : ℝ) : IsBoundedBorelProfile p (1 - windowIndicator η l) := (IsBoundedBorelProfile.const 1).sub (isBoundedBorelProfile_windowIndicator (p := p) η l).1
omit [Fact p.Prime] in
theorem IsBoundedBorelProfile.ite {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : IsBoundedBorelProfile p γ) (c : Prop) [Decidable c] :
    IsBoundedBorelProfile p (if c then γ else 0) := by
  split_ifs
  exacts [h, IsBoundedBorelProfile.const 0]
private def lowDigitProfile (η l : ℝ) (j i : ℕ) : ℝ → ℝ≥0 := if i < j then windowIndicator η l else 0
private def endDigitProfile (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0) + fun i => if i = j then γ * windowIndicator η l else 0
private theorem isBoundedBorelProfile_low (j i : ℕ) : IsBoundedBorelProfile p (lowDigitProfile η l j i) := (isBoundedBorelProfile_windowIndicator η l).ite _
private theorem isBoundedBorelProfile_end {γ} (hγ : IsBoundedBorelProfile p γ) (j i : ℕ) : IsBoundedBorelProfile p (endDigitProfile η l j γ i) :=
  ((hγ.mul (isBoundedBorelProfile_complA η l)).ite _).add ((hγ.mul (isBoundedBorelProfile_windowIndicator η l)).ite _)
private theorem levelDigitProfile_eq (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) :
    levelDigitProfile η l j ϱ γ = endDigitProfile η l j γ + ϱ • lowDigitProfile η l j := by
  funext i
  simp only [levelDigitProfile, endDigitProfile, lowDigitProfile, Pi.add_apply, Pi.smul_apply, smul_ite, _root_.smul_zero]
  abel
private theorem levelDigitProfile_zero (j : ℕ) (ϱ : ℝ≥0) : levelDigitProfile η l j ϱ 0 = ϱ • lowDigitProfile η l j := by
  funext i
  simp [levelDigitProfile_eq, endDigitProfile]
private theorem low_mul_end (j : ℕ) (γ : ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) : lowDigitProfile η l j i μ * endDigitProfile η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [lowDigitProfile, endDigitProfile, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [lowDigitProfile, h.not_gt]
private theorem low_add_compl (j : ℕ) : (lowDigitProfile η l j + fun i => 1 - lowDigitProfile η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [lowDigitProfile]
  split_ifs
  · rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> simp [e]
  · exact zero_le_one

variable [W.IsDense]
theorem digitSum_single₂ {n k : ℕ} (hk : k < n) {L : NameSampleSpace → ZMod (p ^ n)} (hL : Unif L) (γ : ℝ → ℝ≥0) :
    digitSum D n (fun i => if i = k then γ else 0) L = D.band γ (dig p k ∘ L) := by
  have := (flat_pair (D.band γ (dig p k ∘ L)) 0).finsetBoxSum_single₂
    (u := fun i => D.band (if i = k then γ else 0) (dig p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.zero (hL.comp (balanced_digit (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this

variable {j : ℕ} {E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair E₁ E₂))
private def digitModelOnLine (D : Digits W) (η l : ℝ) (γ : ℝ → ℝ≥0) (E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))) (v : OnePoint (ZMod p)) :
    W.M.F := digitSum D _ (endDigitProfile η l j γ) (flatLine E₁ E₂ v)
include hE

private theorem digitModelOnLine_eq {γ} (hγ : IsBoundedBorelProfile p γ) (v) : digitModelOnLine D η l γ E₁ E₂ v =
    D.band (γ * (1 - windowIndicator η l)) (planeLine (dig p 0 ∘ E₁) (dig p 0 ∘ E₂) v) ⊞₂
      D.band (γ * windowIndicator η l) (planeLine (dig p j ∘ E₁) (dig p j ∘ E₂) v) := by
  have unif := (unif_pair_iff.1 (unif_flatLine v hE)).1
  rw [digitModelOnLine, endDigitProfile, (digitSum_add (fun _ => (hγ.mul (isBoundedBorelProfile_complA η l)).ite _)
    (fun _ => (hγ.mul (isBoundedBorelProfile_windowIndicator η l)).ite _) 0 unif).1, digitSum_single₂ j.succ_pos unif,
    digitSum_single₂ j.lt_succ_self unif, digit_comp_flatLine _ _ _ j.succ_pos, digit_comp_flatLine _ _ _ j.lt_succ_self]

private theorem digitModelSum_eq (v) : DigitModelSum D η l j E₁ E₂ =
    digitSum D _ (lowDigitProfile η l j) (flatLine E₁ E₂ v) ⊞₂ digitSum D _ (lowDigitProfile η l j) (colineVar E₁ E₂ v) := by
  obtain ⟨h₁, h₂, -⟩ := unif_pair_iff.1 hE
  rw [digitSum_plane v hE (isBoundedBorelProfile_low j), DigitModelSum, LevelAuxiliaryPoint, digitSum_up j.le_succ (fun _ => isBoundedBorelProfile_windowIndicator η l) h₁,
    digitSum_up j.le_succ (fun _ => isBoundedBorelProfile_windowIndicator η l) h₂]
  rfl

private theorem exists_digitModelSum_opp {γ} (hγ : IsBoundedBorelProfile p γ) : ∃ V', Fil.Opp (DigitModelSum D η l j E₁ E₂) V' ∧
    (InInvariantPolarCone (DigitModelSum D η l j E₁ E₂) ∧ OnFin (DigitModelSum D η l j E₁ E₂)) ∧ (InInvariantPolarCone V' ∧ OnFin V') ∧
    ∀ v, Fil.Keeps (DigitModelSum D η l j E₁ E₂) V' (digitModelOnLine D η l γ E₁ E₂ v) ∧
      ip (DigitModelSum D η l j E₁ E₂) (digitModelOnLine D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := unif_pair_iff.1 hE
  have low := isBoundedBorelProfile_low (p := p) (η := η) (l := l) j
  have compl : ∀ i, IsBoundedBorelProfile p (1 - lowDigitProfile η l j i) := fun i => (IsBoundedBorelProfile.const 1).sub (low i).1
  choose 𝒦 h𝒦 using fun v => exists_digitCone D (unif_two.2 (unif_flatLine v hE))
  have on : ∀ v, ∀ z ∈ 𝒦 v, InInvariantPolarCone z ∧ B.LivesOnBlock z := fun v z hz => ⟨(h𝒦 v).inN z hz, (((h𝒦 v).fix z hz).mono
    (Z' := pair E₁ E₂) fun ω ω' e => ((sameLow_flatLine E₁ E₂ v).ker ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have plane : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedBorelProfile p (δ i)) → ∀ v, digitSum D _ δ E₁ ⊞₂ digitSum D _ δ E₂ ∈ 𝒦 v :=
    fun hδ v => by
      rw [← digitSum_plane v hE hδ]
      exact (h𝒦 v).flat.box _ ((h𝒦 v).digitSum_pair_mem hδ).1 _ ((h𝒦 v).digitSum_pair_mem hδ).2
  have eV : DigitModelSum D η l j E₁ E₂ = _ := (digitModelSum_eq hE OnePoint.infty).trans (digitSum_plane _ hE low)
  have mV : ∀ v, DigitModelSum D η l j E₁ E₂ ∈ 𝒦 v := fun v => eV ▸ plane low v
  have sum : DigitModelSum D η l j E₁ E₂ ⊞₂ (digitSum D _ (fun i => 1 - lowDigitProfile η l j i) E₁ ⊞₂
      digitSum D _ (fun i => 1 - lowDigitProfile η l j i) E₂) = B.top W := by
    obtain ⟨𝒦₀, h₀⟩ := exists_digitCone D (unif_two.2 hE)
    rw [eV, h₀.flat.box_box_comm (h₀.digitSum_pair_mem low).1 (h₀.digitSum_pair_mem low).2 (h₀.digitSum_pair_mem compl).1
      (h₀.digitSum_pair_mem compl).2,
      hB.top, (varFiltration_pair h₁₂).1, ← digitSum_one (D := D) h₁, ← digitSum_one (D := D) h₂, ← low_add_compl (η := η) (l := l),
      (digitSum_add low compl 0 h₁).1, (digitSum_add low compl 0 h₂).1]
  obtain ⟨opp, inN, on', keeps⟩ := cmp (on _ _ (mV OnePoint.infty)) (on _ _ (plane compl OnePoint.infty)) sum
  refine ⟨_, opp, (on _ _ (mV OnePoint.infty)).imp_right Blk.LivesOnBlock.onFin, ⟨inN, on'.onFin⟩, fun v => ⟨?_, ?_⟩⟩
  · have mz : digitModelOnLine D η l γ E₁ E₂ v ∈ 𝒦 v := (h𝒦 v).digitSum (isBoundedBorelProfile_end hγ j) 0
    rw [keeps _ (on v _ mz).2, ← sum, (h𝒦 v).flat.add _ (mV v) _ (plane compl v) _ mz]
  · obtain ⟨u₁, u₂, u₁₂⟩ := unif_pair_iff.1 (unif_flatLine v hE)
    have zero : ∀ i μ, (lowDigitProfile η l j i μ * endDigitProfile η l j γ i μ : ℝ) = 0 := fun i μ => by
      exact_mod_cast low_mul_end j γ i μ
    rw [digitModelSum_eq hE v, coneInner_comm, digitModelOnLine, (h𝒦 v).flat.add _ ((h𝒦 v).digitSum_pair_mem low).1 _ ((h𝒦 v).digitSum_pair_mem low).2 _
      ((h𝒦 v).digitSum_pair_mem (isBoundedBorelProfile_end hγ j)).1, coneInner_comm]
    refine (congrArg₂ (· + ·) (digitSum_add low (isBoundedBorelProfile_end hγ j) 0 u₁).2.2 (N_var u₁₂
      ((isNormalPoint_digitSum (isBoundedBorelProfile_end hγ j)).inN _ u₁) ((isNormalPoint_digitSum (isBoundedBorelProfile_end hγ j)).eqv.fix u₁)
      ((isNormalPoint_digitSum low).eqv.fix u₂))).trans ?_
    simp [zero]

private theorem nrm_digitModelSum (h : Par p η l) : nrm (DigitModelSum D η l j E₁ E₂) ^ 2 = 2 * (j * wd η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := unif_pair_iff.1 hE
  have low := isBoundedBorelProfile_low (p := p) (η := η) (l := l) j
  have sq : ∀ L, Unif L → nrm (digitSum D (j + 1) (lowDigitProfile η l j) L) ^ 2 = j * wd η := fun L hL => by
    simpa [dg, levelDigitProfile_zero, coneInner_self] using
      inner_digitPoint₂ (D := D) h (ϱ := 1) (ϱ' := 1) (γ := 0) (γ' := 0) (IsBoundedBorelProfile.const 0) (IsBoundedBorelProfile.const 0) hL
  rw [digitModelSum_eq hE OnePoint.infty, digitSum_plane _ hE low, nrm_box_sq, sq _ h₁, sq _ h₂,
    N_var h₁₂ ((isNormalPoint_digitSum low).inN _ h₁) ((isNormalPoint_digitSum low).eqv.fix h₁) ((isNormalPoint_digitSum low).eqv.fix h₂)]
  ring

private theorem digit_curve_eq_digitModelCurve {γ} (hγ : IsBoundedBorelProfile p γ) (C : Finset (OnePoint (ZMod p))) (s) :
    hR p C (digitModelOnLine D η l γ E₁ E₂) s = digitModelCurve D η l j γ C E₁ E₂ s ∧ InInvariantPolarCone (digitModelCurve D η l j γ C E₁ E₂ s) ∧
      nrm (digitModelCurve D η l j γ C E₁ E₂ s) ^ 2 = ∫ μ, (curve_formula_nrm C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (isBoundedBorelProfile_windowIndicator η l)
  have hC := hγ.mul (isBoundedBorelProfile_complA η l)
  have first := unif_digit_pair hE j.succ_pos
  have last := unif_digit_pair hE j.lt_succ_self
  rw [strongFiber_congr (fun v _ => digitModelOnLine_eq hE hγ v), digitModelCurve]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum : γ * (1 - windowIndicator η l) + γ * windowIndicator η l = γ := funext fun μ => by
      rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> simp [e]
    rw [← curve_add D first hC C s hA fun μ => by rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> simp [e],
      strongFiber_congr fun v _ => (D.add hC hA (unif_pair_iff.1 (unif_line first v).1).1).symm, sum]
    exact ⟨rfl, inInvariantPolarCone_curve D first hγ C s, curve_nrm D first hγ C s⟩
  · have ind : Indep (pair (dig p 0 ∘ E₁) (dig p 0 ∘ E₂)) (pair (dig p j ∘ E₁) (dig p j ∘ E₂)) :=
      indep_coords (unif_digits (unif_two.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have inN := inInvariantPolarCone_curve D first hC C s
    have fix := curve_fix D first hC C s
    have fix' := curve_fix D last hA C s
    obtain ⟨Q0, int, -⟩ := (curve_formula_nrm C).choose_spec
    refine ⟨D.curve_formula first ind hC C _ (fun v _ => fix_pair_band_lineV D last hA v) s,
      (N_box_var ind inN fix fix').2 (inInvariantPolarCone_curve D last hA C s), ?_⟩
    rw [nrm_box_sq, N_var ind inN fix fix', curve_nrm D first hC, curve_nrm D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.m_mass.1 D.m_mass.2.1) (int _ hA _ D.m_mass.1 D.m_mass.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases windowIndicator_eq_zero_or_one η l μ with e | e <;> simp [e, Q0]

theorem digit_label_curve_norm_le_and_near (h : Par p η l) {ϱ : ℝ≥0} {γ} (hγ : IsBoundedBorelProfile p γ) {q y : UniformVariablePoint W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (nq : ∀ L, Unif L → Near (ResidueFiltrationSum W (j + 1) L) (q L) (dg D η l j ϱ γ L))
    (ny : ∀ L, Unif L → Near (ResidueFiltrationSum W (j + 1) L) (y L) (dg D η l j ϱ 0 L)) (C : Finset (OnePoint (ZMod p))) (s) :
    nrm (hR p C (lab q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * wd η) + ∫ μ, (curve_formula_nrm C).choose μ (γ μ) ∂logMeasure₂ p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * wd η) + ∫ μ, (curve_formula_nrm C).choose μ (γ μ) ∂logMeasure₂ p ≤
        nrm (hR p C (lab q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      Near (XiV W (j + 1) ![E₁, E₂]) (hR p C (lab q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • DigitModelSum D η l j E₁ E₂ ⊞₂ digitModelCurve D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, InInvariantPolarCone (hR p C (lab q y E₁ E₂) s ⊞₂ t • XiV W (j + 1) ![E₁, E₂])) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.p7
  have low := isBoundedBorelProfile_low (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := exists_indep Unit (unif_two.2 hE).1
  obtain ⟨B, hB, -⟩ := (unif_two.2 hE).exists_blk ind.symm
  obtain ⟨Ξ', opp, nΞ, nΞ', -, keep⟩ := exists_residueRay_opposite_highDigits (W := W) (unif_two.2 hE) hB
  obtain ⟨V', oppV, nV, nV', keepV⟩ := exists_digitModelSum_opp (D := D) (η := η) (l := l) hE hγ
  obtain ⟨curve, inN, nrmχ⟩ := digit_curve_eq_digitModelCurve (D := D) (η := η) (l := l) hE hγ C s
  have near : ∀ v ∈ C, Near (XiV W (j + 1) ![E₁, E₂]) (lab q y E₁ E₂ v)
      (digitModelOnLine D η l γ E₁ E₂ v ⊞₂ ϱ • DigitModelSum D η l j E₁ E₂) := fun v _ => by
    obtain ⟨u₁, u₂, -⟩ := unif_pair_iff.1 (unif_line hE v).1
    obtain ⟨w₁, w₂, -⟩ := unif_pair_iff.1 (unif_flatLine v hE)
    obtain ⟨𝒦, h𝒦⟩ := exists_digitCone D (unif_two.2 (unif_flatLine v hE))
    have := chart_line v hE hp (isBoundedBorelProfile_levelDigitProfile hγ) (isBoundedBorelProfile_levelDigitProfile (γ := 0) (IsBoundedBorelProfile.const 0)) (hq.fix u₁) (hy.fix u₂)
      (nq _ u₁) (ny _ u₂)
    rw [levelDigitProfile_eq, levelDigitProfile_zero,
      (digitSum_add (γ' := ϱ • lowDigitProfile η l j) (isBoundedBorelProfile_end hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (digitSum_add low low ϱ w₁).2.1, (digitSum_add low low ϱ w₂).2.1] at this
    rwa [digitModelSum_eq hE v, smul_box, ← h𝒦.flat.assoc (x := digitModelOnLine D η l γ E₁ E₂ v) (h𝒦.digitSum_pair_mem (isBoundedBorelProfile_end hγ j)).1
      (h𝒦.flat.smul ϱ _ (h𝒦.digitSum_pair_mem low).1) (h𝒦.flat.smul ϱ _ (h𝒦.digitSum_pair_mem low).2)]
  have cone := (fibCone_keeps W.mass opp).cone
  have kept : ∀ v ∈ C, Fil.Keeps (XiV W (j + 1) ![E₁, E₂]) Ξ' (digitModelOnLine D η l γ E₁ E₂ v ⊞₂ ϱ • DigitModelSum D η l j E₁ E₂) := by
    intro v _
    have pr : ∀ i, FunOf (pair (dig p i ∘ E₁) (dig p i ∘ E₂)) fun ω α => dig p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedBorelProfile p (δ i)) → ∀ v, digitSum D _ δ (flatLine E₁ E₂ v) ∈
        {x | Fil.Keeps (XiV W (j + 1) ![E₁, E₂]) Ξ' x} := fun hδ v => cone.finsetBoxSum₂ fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [digit_comp_flatLine _ _ _ hi]
      exact keep i hi _ ((fix_pair_band_lineV D (unif_digit_pair hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (isBoundedBorelProfile_end hγ j) v) _ (cone.smul _ _ ?_)
    rw [digitModelSum_eq hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.finsetBoxSum₂ fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).fix ((unif_pair_iff.1 hE).1.comp (balanced_digit (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq : hR p C (fun v => digitModelOnLine D η l γ E₁ E₂ v ⊞₂ ϱ • DigitModelSum D η l j E₁ E₂) s =
      digitModelCurve D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • DigitModelSum D η l j E₁ E₂ := by
    rw [strongFiber_box_smul_level oppV fun v _ => (keepV v).1, curve]
  have sq : nrm (digitModelCurve D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • DigitModelSum D η l j E₁ E₂) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * wd η) + ∫ μ, (curve_formula_nrm C).choose μ (γ μ) ∂logMeasure₂ p := by
    have orth : ip (digitModelCurve D η l j γ C E₁ E₂ s) (DigitModelSum D η l j E₁ E₂) = 0 := by
      rw [← curve, coneInner_comm, inner_strongFiber_eq_sum oppV fun v _ => (keepV v).1]
      exact Finset.sum_eq_zero fun v _ => (keepV v).2
    rw [nrm_box_sq, coneInner_smul_right, orth, nrmχ, nrm_smul, mul_pow, nrm_digitModelSum hE h, D.m_log hp]
    push_cast
    ring
  obtain ⟨le, near'⟩ := curve_near_of_labels opp C kept near s
  have keptC := keeps_strongFiber opp kept s
  rw [eq] at le near' keptC
  rw [← sq, box_comm (_ • _)]
  refine ⟨pow_le_pow_left₀ (nrm_nonneg _) le 2, fun ge h3 hs => ?_⟩
  have near'' := near' ((sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 ge) h3 hs
  refine ⟨near'', near''.inN opp keptC (N'_shift oppV nV nV' inN (curve ▸ keeps_strongFiber oppV (fun v _ => (keepV v).1) s) _).1
    fun u hu => ?_⟩
  exact (N'_inv opp (nΞ.imp_right Blk.LivesOnBlock.onFin) (nΞ'.imp_right Blk.LivesOnBlock.onFin) hu).imp_right And.left

end AbcFoundations.JetTheory
