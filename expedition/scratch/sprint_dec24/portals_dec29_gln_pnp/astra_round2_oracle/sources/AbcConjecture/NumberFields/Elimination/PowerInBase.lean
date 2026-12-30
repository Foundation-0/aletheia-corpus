import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination
import AbcConjecture.Foundations.WittJets.WittPolynomials.MonomialCount

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

private theorem cast_weight {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem weight_mapDomain {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem weight_eq_deg {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : Mon (constDepth r (m + 1))) :
    ((weight (fun v : Var (constDepth r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * deg p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [deg]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, deg_add, mul_add]
  | single v k =>
    have hv : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, Elimination.deg_single, dv, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at hv ⊢
    rw [← Nat.add_sub_cancel' hv, pow_add]
    field_simp

theorem powerInBaseOf : PowerInBaseOf := by
  intro hdet hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ hδγ he hmeet
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpm : 0 < p ^ m := pow_pos hp0 m
  have hpmR : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpm
  set w : Var (constDepth r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ Var (constDepth r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (O K (constDepth r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : Mon (constDepth r (m + 1)) | deg p 1 I ≤ c})
  have hUDI : ∀ Q' ∈ U, Q' ∈ DerivativeIdeal₂ p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (DerivativeIdeal₂ p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact Elimination.D_mem hI Q) hQ'
  have hUdeg : ∀ Q' ∈ U, Q' ∈ weightedDegreeLE p (constDepth r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := weightedDegreeLE p (constDepth r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : deg p 1 a ≤ γ - deg p 1 I := D_dLe I hQ ha
      show deg p 1 a ≤ γ
      linarith [Elimination.deg_one_nonneg (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : FibreData w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((finite_deg_le (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_, fun v => ?_, ?_⟩
    · have h1 : deg p 1 a ≤ γ := hUdeg Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [weight_eq_deg, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 hpmR.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) hpm
    · have hv : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv]
    · obtain ⟨R, hR, hR0, hRS⟩ := hmeet
      refine ⟨R, ?_, hR0, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hδγ) hpm
  have hJ : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ DerivativeIdeal₂ p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine Elimination.DI_le_DI_of_le ?_ Q (D_mem_derivativeIdeal (hUDI Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (weight_mapDomain w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, weight_eq_deg, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 hpmR]
  obtain ⟨R, hR0, hRS, hRJ, hRw⟩ :=
    hdet (Var (constDepth r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m) (DerivativeIdeal₂ p (c + δ) Q) hfd hlt hJ
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have hwpos : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with hTdef
  have hT : 0 < T := by
    rw [hTdef]
    exact_mod_cast Nat.mul_pos hδ hpm
  have hAeq : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, hTdef, hwr, ← cast_weight, Nat.cast_le]
  have hfin : A.Finite := hAeq ▸ finite_weight_le hwpos T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ => hAeq ▸ (le_of_lt hβ : weight wr β ≤ T)
  have hcount := count_ge hwpos hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => hwpos v
  have hbox : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have hge : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [hTdef]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at hcount
    exact hcount.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have hmain : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hbox]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) hge k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, hR0, by rwa [hrange] at hRS, hRJ, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast hRw a ha
  rw [weight_eq_deg, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show deg p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ hpmR
  calc (p : ℝ) ^ m * deg p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end AbcNumberFields.Elimination
