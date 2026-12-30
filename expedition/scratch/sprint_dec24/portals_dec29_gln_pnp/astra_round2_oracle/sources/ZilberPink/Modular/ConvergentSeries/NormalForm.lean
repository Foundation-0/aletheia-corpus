import Mathlib
import ZilberPink.Modular.ConvergentSeries.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.B.MonomialNormalForm

open scoped NNReal ENNReal

noncomputable section

def deg {Nu : Type} [Fintype Nu] (f : Nu →₀ ℕ) : ℕ := ∑ j, f j

theorem deg_add {Nu : Type} [Fintype Nu] (f g : Nu →₀ ℕ) : deg (f + g) = deg f + deg g := by
  simp [deg, Finset.sum_add_distrib]

def lsum {Nu : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → Nu →₀ ℕ) : Nu →₀ ℕ := ∑ i, χ i • b i

theorem lsum_zero {Nu : Type} {r : ℕ} (b : Fin r → Nu →₀ ℕ) : lsum 0 b = 0 := by
  simp [lsum]

theorem lsum_add_single {Nu : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → Nu →₀ ℕ) (i : Fin r) :
    lsum (χ + Pi.single i 1) b = lsum χ b + b i := by
  simp only [lsum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

def lamPow {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) : ℂ := ∏ i, lam i ^ χ i

theorem lamPow_zero {r : ℕ} (lam : Fin r → ℂ) : lamPow lam 0 = 1 := by
  simp [lamPow]

theorem lamPow_add_single {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) (i : Fin r) :
    lamPow lam (χ + Pi.single i 1) = lamPow lam χ * lam i := by
  simp only [lamPow, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem monoidMonomial_add_complex {σ : Type} [Fintype σ] (x : σ → ℂ) (a b : σ →₀ ℕ) :
    ZilberPinkModular.B.monoidMonomial x (a + b) = ZilberPinkModular.B.monoidMonomial x a * ZilberPinkModular.B.monoidMonomial x b := by
  simp [ZilberPinkModular.B.monoidMonomial, pow_add, Finset.prod_mul_distrib]

theorem kap_add {Nu : Type} {ℓ : ℕ} (κ : Nu → Fin ℓ → ℚ) (a b : Nu →₀ ℕ) :
    ZilberPinkModular.F.kap κ (a + b) = ZilberPinkModular.F.kap κ a + ZilberPinkModular.F.kap κ b := by
  unfold ZilberPinkModular.F.kap
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ m n => by simp [add_smul])

theorem wf_of_monomial {Nu : Type} [Finite Nu] (lt : (Nu →₀ ℕ) → (Nu →₀ ℕ) → Prop)
    [IsStrictTotalOrder (Nu →₀ ℕ) lt] (hadd : ∀ a b c, lt a b → lt (a + c) (b + c))
    (h0 : ∀ b, b ≠ 0 → lt 0 b) : WellFounded lt := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hdesc : ∀ m k, lt (f (m + k + 1)) (f m) := by
    intro m k
    induction k with
    | zero => simpa using hf m
    | succ k ih => exact _root_.trans (hf (m + k + 1)) ih
  obtain ⟨m, n, hmn, hle⟩ := (wellQuasiOrdered_le (α := Nu →₀ ℕ)) f
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  have hlt : lt (f n) (f m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    exact hdesc m k
  by_cases hd0 : d = 0
  · rw [hd0, add_zero] at hd
    rw [hd] at hlt
    exact irrefl _ hlt
  · have h1 := hadd 0 d (f m) (h0 d hd0)
    rw [zero_add, add_comm, ← hd] at h1
    exact irrefl _ (_root_.trans h1 hlt)

theorem exists_gens {Nu : Type} [Finite Nu] (E : Set (Nu →₀ ℕ)) :
    ∃ G : Finset (Nu →₀ ℕ), (∀ g ∈ G, g ∈ E) ∧ ∀ b ∈ E, ∃ g ∈ G, g ≤ b := by
  classical
  have hfin : {m | Minimal (· ∈ E) m}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain
      (fun a ha b hb hab hle => hab (le_antisymm hle (hb.2 ha.1 hle)))
  refine ⟨hfin.toFinset, fun g hg => ((hfin.mem_toFinset).1 hg).1, fun b hb => ?_⟩
  obtain ⟨g, hgb, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E) b hb
  exact ⟨g, (hfin.mem_toFinset).2 hg, hgb⟩

theorem normal_form {Nu : Type} [Fintype Nu] {r : ℕ} (lt : (Nu →₀ ℕ) → (Nu →₀ ℕ) → Prop)
    (hwf : WellFounded lt) (hadd : ∀ a b c, lt a b → lt (a + c) (b + c))
    (E : Set (Nu →₀ ℕ)) (bs bs' : Fin r → Nu →₀ ℕ) (hgen : ∀ b ∈ E, ∃ i, bs i ≤ b)
    (hlt : ∀ i, lt (bs' i) (bs i)) (b : Nu →₀ ℕ) :
    ∃ (χ : Fin r → ℕ) (b0 : Nu →₀ ℕ), b0 ∉ E ∧ b + lsum χ bs' = b0 + lsum χ bs ∧
      deg b ≤ deg b0 + (∑ i, deg (bs i)) * ∑ i, χ i ∧
      ∀ (ν : Nu → ℂ) (lam : Fin r → ℂ), (∀ i, ZilberPinkModular.B.monoidMonomial ν (bs i) = lam i * ZilberPinkModular.B.monoidMonomial ν (bs' i)) →
        ZilberPinkModular.B.monoidMonomial ν b = lamPow lam χ * ZilberPinkModular.B.monoidMonomial ν b0 := by
  induction b using hwf.induction with
  | _ b ih =>
  by_cases hb : b ∈ E
  · obtain ⟨i, hi⟩ := hgen b hb
    obtain ⟨δ, hδ⟩ := exists_add_of_le hi
    have hc : lt (bs' i + δ) b := by
      rw [hδ]
      exact hadd _ _ δ (hlt i)
    obtain ⟨χ, b0, hb0, hid, hdeg, hmon⟩ := ih (bs' i + δ) hc
    refine ⟨χ + (Pi.single i 1 : Fin r → ℕ), b0, hb0, ?_, ?_, ?_⟩
    · rw [lsum_add_single, lsum_add_single, hδ]
      calc bs i + δ + (lsum χ bs' + bs' i) = (bs' i + δ + lsum χ bs') + bs i := by abel
        _ = (b0 + lsum χ bs) + bs i := by rw [hid]
        _ = b0 + (lsum χ bs + bs i) := by abel
    · have e1 : deg b = deg (bs i) + deg δ := by rw [hδ]; exact deg_add _ _
      have e2 : deg (bs' i + δ) = deg (bs' i) + deg δ := deg_add _ _
      have e3 : deg (bs i) ≤ ∑ k, deg (bs k) :=
        Finset.single_le_sum (f := fun k => deg (bs k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have e4 : ∑ k, (χ + (Pi.single i 1 : Fin r → ℕ)) k = ∑ k, χ k + 1 := by
        simp [Finset.sum_add_distrib]
      rw [e4, mul_add, mul_one]
      generalize (∑ k, deg (bs k)) * ∑ k, χ k = t at *
      generalize ∑ k, deg (bs k) = C at *
      omega
    · intro ν lam hrel
      rw [lamPow_add_single, hδ, monoidMonomial_add_complex, hrel i, mul_assoc, ← monoidMonomial_add_complex, hmon ν lam hrel]
      ring
  · refine ⟨0, b, hb, by simp [lsum_zero], by simp, fun ν lam _ => by simp [lamPow_zero]⟩

def nuOf {Y Nu : Type} [Finite Nu] (γ : Y ⊕ Nu →₀ ℕ) : Nu →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => γ (Sum.inr j))

def eMap {Y Nu : Type} [Finite Y] [Finite Nu] {r : ℕ} (chi : (Nu →₀ ℕ) → Fin r → ℕ)
    (b0f : (Nu →₀ ℕ) → Nu →₀ ℕ) (γ : Y ⊕ Nu →₀ ℕ) : Y ⊕ (Fin r ⊕ Nu) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun y => γ (Sum.inl y)) (Sum.elim (chi (nuOf γ)) (fun j => b0f (nuOf γ) j)))

def relabelSeries {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  Function.extend e (fun γ => MvPowerSeries.coeff γ Φ) 0

theorem coeff_relabelSeries_apply {σ τ : Type} {e : (σ →₀ ℕ) → (τ →₀ ℕ)} (he : Function.Injective e)
    (Φ : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff (e γ) (relabelSeries e Φ) = MvPowerSeries.coeff γ Φ := by
  rw [MvPowerSeries.coeff_apply]
  exact he.extend_apply _ _ _

theorem coeff_relabelSeries_of_not_mem_range {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ)
    (γ' : τ →₀ ℕ) (h : ¬ ∃ γ, e γ = γ') : MvPowerSeries.coeff γ' (relabelSeries e Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply]
  unfold relabelSeries
  rw [Function.extend_apply' _ _ _ h]
  rfl

theorem nuPart_eMap {Y Nu : Type} [Finite Y] [Finite Nu] {r : ℕ} (chi : (Nu →₀ ℕ) → Fin r → ℕ)
    (b0f : (Nu →₀ ℕ) → Nu →₀ ℕ) (γ : Y ⊕ Nu →₀ ℕ) :
    ZilberPinkModular.B.nuPart (eMap chi b0f γ) = b0f (nuOf γ) := by
  ext j
  simp only [ZilberPinkModular.B.nuPart, Finsupp.snd_sumFinsuppEquivProdFinsupp]
  rfl


theorem eMap_inj {Y Nu : Type} [Fintype Y] [Fintype Nu] {r : ℕ} (chi : (Nu →₀ ℕ) → Fin r → ℕ)
    (b0f : (Nu →₀ ℕ) → Nu →₀ ℕ) (bs bs' : Fin r → Nu →₀ ℕ)
    (hid : ∀ b, b + lsum (chi b) bs' = b0f b + lsum (chi b) bs) :
    Function.Injective (eMap (Y := Y) chi b0f) := by
  intro γ1 γ2 h
  have hY : ∀ y, γ1 (Sum.inl y) = γ2 (Sum.inl y) := fun y => DFunLike.congr_fun h (Sum.inl y)
  have hchi : chi (nuOf γ1) = chi (nuOf γ2) :=
    funext fun i => DFunLike.congr_fun h (Sum.inr (Sum.inl i))
  have hb0 : b0f (nuOf γ1) = b0f (nuOf γ2) :=
    Finsupp.ext fun j => DFunLike.congr_fun h (Sum.inr (Sum.inr j))
  have hnu : nuOf γ1 = nuOf γ2 := by
    have h1 := hid (nuOf γ1)
    have h2 := hid (nuOf γ2)
    rw [hchi, hb0, ← h2] at h1
    exact add_right_cancel h1
  ext k
  rcases k with y | j
  · exact hY y
  · exact DFunLike.congr_fun hnu j

theorem wt_eq_coe {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    ZilberPinkModular.B.wt ρ α = ((∏ i, ρ i ^ α i : ℝ≥0) : ℝ≥0∞) := by
  simp [ZilberPinkModular.B.wt]

theorem wt_le {Y Nu : Type} [Fintype Y] [Fintype Nu] {r : ℕ} (chi : (Nu →₀ ℕ) → Fin r → ℕ)
    (b0f : (Nu →₀ ℕ) → Nu →₀ ℕ) (C : ℕ)
    (hdeg : ∀ b, deg b ≤ deg (b0f b) + C * ∑ i, chi b i)
    (ρ0 : Y ⊕ Nu → ℝ≥0) (s : ℝ≥0) (hs1 : s ≤ 1) (hs : ∀ k, s ≤ ρ0 k) (γ : Y ⊕ Nu →₀ ℕ) :
    ZilberPinkModular.B.wt (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : Nu => s)))
      (eMap chi b0f γ) ≤ ZilberPinkModular.B.wt ρ0 γ := by
  rw [wt_eq_coe, wt_eq_coe, ENNReal.coe_le_coe]
  have hd := hdeg (nuOf γ)
  have e1 : (∏ k, (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : Nu => s)) k)
      ^ (eMap chi b0f γ k)) =
      s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, chi (nuOf γ) i + deg (b0f (nuOf γ)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pow_add, pow_add, pow_mul]
    rfl
  have e2 : (∏ k, s ^ γ k) = s ^ (∑ a, γ (Sum.inl a) + deg (nuOf γ)) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_sum_type]
    rfl
  rw [e1]
  calc s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, chi (nuOf γ) i + deg (b0f (nuOf γ))))
      ≤ s ^ (∑ a, γ (Sum.inl a) + deg (nuOf γ)) :=
        pow_le_pow_of_le_one (zero_le) hs1 (by omega)
    _ = ∏ k, s ^ γ k := e2.symm
    _ ≤ ∏ k, ρ0 k ^ γ k :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun k _ => pow_le_pow_left₀ (zero_le) (hs k) _)

theorem monomial_eMap_eq_monomial {Y Nu : Type} [Fintype Y] [Fintype Nu] {r : ℕ} (chi : (Nu →₀ ℕ) → Fin r → ℕ)
    (b0f : (Nu →₀ ℕ) → Nu →₀ ℕ) (y : Y → ℂ) (lam : Fin r → ℂ) (ν : Nu → ℂ) (γ : Y ⊕ Nu →₀ ℕ)
    (hm : ZilberPinkModular.B.monoidMonomial ν (nuOf γ) = lamPow lam (chi (nuOf γ)) * ZilberPinkModular.B.monoidMonomial ν (b0f (nuOf γ))) :
    ZilberPinkModular.B.monoidMonomial (Sum.elim y (Sum.elim lam ν)) (eMap chi b0f γ) = ZilberPinkModular.B.monoidMonomial (Sum.elim y ν) γ := by
  have h1 : ZilberPinkModular.B.monoidMonomial (Sum.elim y ν) γ = (∏ a, y a ^ γ (Sum.inl a)) * ZilberPinkModular.B.monoidMonomial ν (nuOf γ) := by
    simp only [ZilberPinkModular.B.monoidMonomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have h2 : ZilberPinkModular.B.monoidMonomial (Sum.elim y (Sum.elim lam ν)) (eMap chi b0f γ) =
      (∏ a, y a ^ γ (Sum.inl a)) * (lamPow lam (chi (nuOf γ)) * ZilberPinkModular.B.monoidMonomial ν (b0f (nuOf γ))) := by
    simp only [ZilberPinkModular.B.monoidMonomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, lamPow]; rfl
  rw [h1, h2, hm]

theorem prod_min_le {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ≥0) (k : ι) :
    ∏ i, min 1 (ρ i) ≤ ρ k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hp : ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _)
  calc min 1 (ρ k) * ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ min 1 (ρ k) * 1 := by gcongr
    _ ≤ ρ k := by rw [mul_one]; exact min_le_right _ _

end

end ZilberPinkModular.B.MonomialNormalForm

namespace ZilberPinkModular.B

open scoped NNReal ENNReal

theorem convergent_series_normal_form : ZilberPinkModular.B.B8 := by
  intro Y Nu _ _ ℓ lt hlt hadd h0 κ
  have := hlt
  classical
  have hwf := MonomialNormalForm.wf_of_monomial lt hadd h0
  let E : Set (Nu →₀ ℕ) := {b | ∃ b', lt b' b ∧ ZilberPinkModular.F.kap κ b' = ZilberPinkModular.F.kap κ b}
  obtain ⟨G, hGE, hG⟩ := MonomialNormalForm.exists_gens E
  let bs : Fin G.card → Nu →₀ ℕ := fun i => (G.equivFin.symm i : Nu →₀ ℕ)
  have hbsE : ∀ i, ∃ b', lt b' (bs i) ∧ ZilberPinkModular.F.kap κ b' = ZilberPinkModular.F.kap κ (bs i) :=
    fun i => hGE _ (G.equivFin.symm i).2
  choose bs' hbs' using hbsE
  have hgen : ∀ b ∈ E, ∃ i, bs i ≤ b := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := hG b hb
    exact ⟨G.equivFin ⟨g, hg⟩, by simpa [bs] using hgb⟩
  have hdist : ∀ b1 b2, b1 ∉ E → b2 ∉ E → ZilberPinkModular.F.kap κ b1 = ZilberPinkModular.F.kap κ b2 → b1 = b2 := by
    intro b1 b2 h1 h2 hk
    refine Std.Trichotomous.trichotomous (r := lt) b1 b2 ?_ ?_
    · intro h
      apply h2
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨b1, h, hk⟩
    · intro h
      apply h1
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨b2, h, hk.symm⟩
  refine ⟨G.card, bs, bs', fun i => ⟨(hbs' i).1, (hbs' i).2.symm⟩, ?_⟩
  intro Φ hΦ
  choose chi b0f hb0E hid hdeg hmon using
    MonomialNormalForm.normal_form lt hwf hadd E bs bs' hgen (fun i => (hbs' i).1)
  have he : Function.Injective (MonomialNormalForm.eMap (Y := Y) chi b0f) := MonomialNormalForm.eMap_inj chi b0f bs bs' hid
  have hr : ∀ γ'', MvPowerSeries.coeff γ'' (MonomialNormalForm.relabelSeries (MonomialNormalForm.eMap (Y := Y) chi b0f) Φ) ≠ 0 →
      ∃ a, MonomialNormalForm.eMap (Y := Y) chi b0f a = γ'' := by
    intro γ'' h
    by_contra hn
    exact h (MonomialNormalForm.coeff_relabelSeries_of_not_mem_range _ Φ γ'' hn)
  refine ⟨MonomialNormalForm.relabelSeries (MonomialNormalForm.eMap (Y := Y) chi b0f) Φ, ?_, ?_, ?_⟩
  · rw [ZilberPinkModular.B.ConvergentSeries, Set.mem_ofPred_eq] at hΦ ⊢
    obtain ⟨ρ0, hpos, hfin⟩ := hΦ
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ ∀ k, s ≤ ρ0 k :=
      ⟨_, Finset.prod_pos (fun k _ => lt_min one_pos (hpos k)),
        Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _),
        MonomialNormalForm.prod_min_le ρ0⟩
    refine ⟨Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin G.card => s ^ (∑ i, MonomialNormalForm.deg (bs i)))
      (fun _ : Nu => s)), ?_, ?_⟩
    · intro k
      rcases k with y | i | j
      · exact hs0
      · exact pow_pos hs0 _
      · exact hs0
    · refine lt_of_le_of_lt ?_ hfin
      unfold ZilberPinkModular.B.wnorm
      rw [← he.tsum_eq]
      · refine ENNReal.tsum_le_tsum fun γ => ?_
        rw [MonomialNormalForm.coeff_relabelSeries_apply he]
        have hw := MonomialNormalForm.wt_le chi b0f _ hdeg ρ0 s hs1 hs γ
        gcongr
      · intro γ' hγ'
        by_contra hn
        apply hγ'
        simp [MonomialNormalForm.coeff_relabelSeries_of_not_mem_range _ Φ γ' hn]
  · intro γ γ' h1 h2 hk
    obtain ⟨a, rfl⟩ := hr γ h1
    obtain ⟨a', rfl⟩ := hr γ' h2
    rw [MonomialNormalForm.nuPart_eMap, MonomialNormalForm.nuPart_eMap] at hk ⊢
    exact hdist _ _ (hb0E _) (hb0E _) hk
  · refine ⟨1, one_pos, le_rfl, 0, ?_⟩
    intro y lam ν _ _ _ hrel
    unfold ZilberPinkModular.B.ev ZilberPinkModular.B.evA
    rw [← he.tsum_eq]
    · refine tsum_congr fun γ => ?_
      rw [MonomialNormalForm.coeff_relabelSeries_apply he, MonomialNormalForm.monomial_eMap_eq_monomial chi b0f y lam ν γ (hmon _ ν lam hrel)]
    · intro γ' hγ'
      by_contra hn
      apply hγ'
      simp [MonomialNormalForm.coeff_relabelSeries_of_not_mem_range _ Φ γ' hn]

end ZilberPinkModular.B
