import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws
import AbcConjecture.Preliminaries.WittJets.Carry

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem deg_natCast_mul_pow_eq {σ : Type} (c : σ → ℕ) (a : Mon (fun _ : σ => n)) :
    deg p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : Var (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [deg]
  | add a b ha hb =>
    simp only [deg, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [deg, Finsupp.weight_single, dv, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem mem_dLe_of_mem_filLe_natWeight {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : O K (fun _ : σ => n)}
    (h : Q ∈ (WittJetsTheory.filLe K fun v : Var (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ weightedDegreeLE p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_dLe.2 fun a ha => ?_
  have h1 := WittJetsTheory.mem_filLe.1 h a ha
  rw [WittJetsTheory.weight_cast] at h1
  have h2 : ((Finsupp.weight (fun v : Var (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), deg_natCast_mul_pow_eq]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem weight_add_mul_eq {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring

theorem weight_const_zero {σ : Type} (a : σ →₀ ℕ) : Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]

theorem weight_ite_eq_apply {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp

variable {ι φ : Type} {s : ℕ}

def indQNat : Tw' ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

theorem intCast_components_mem_filLe (u : Var (fun _ : Tw' ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WittJetsTheory.ComponentsInFiltration (p := p) (WittJetsTheory.filLe K u) 0 m (c : WittVector p (O K (fun _ : Tw' ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (O K (fun _ : Tw' ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast, ← map_intCast (C : K →+* O K (fun _ : Tw' ι φ s => n))]
  exact WittJetsTheory.C_mem_filLe u _

theorem universal_inl_components_mem_filLe (u : Var (fun _ : Tw' ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K u) γ m (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [uni, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittJetsTheory.filLe_mono u (h j hj) (WittJetsTheory.X_mem_filLe u _)
  · exact zero_mem _

theorem nu_components_mem_filLe (u : Var (fun _ : Tw' ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(tT, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K u) γ m (nuH (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [nuH, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittJetsTheory.filLe_mono u (h j hj) (WittJetsTheory.X_mem_filLe u _)
  · exact zero_mem _

theorem inverseSeries_components_mem_filLe (u : Var (fun _ : Tw' ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (kk m : ℕ)
    (hν : WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K u) γ m (nuH (ι := ι) (φ := φ) (s := s) p K n)) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K u) (((n : ℤ) - 1) * γ) m (bK (ι := ι) (φ := φ) (s := s) p K n kk) := by
  unfold bK
  refine WittJetsTheory.ComponentsInFiltration.sum fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((intCast_components_mem_filLe u m _).mul (hν.pow i)).of_eq (zero_add _)).mono (WittJetsTheory.filLe_mono u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem coeff_universal_mul_inverseSeries_mem_filLe (u : Var (fun _ : Tw' ι φ s => n) → ℤ) (γx : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι)
    (kk j : ℕ) (hx : WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K u) γx j (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l)))
    (hν : WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K u) γ j (nuH (ι := ι) (φ := φ) (s := s) p K n)) :
    (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l) * bK p K n kk).coeff j ∈
      (WittJetsTheory.filLe K u).F ((γx + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (inverseSeries_components_mem_filLe u hγ kk j hν)) j le_rfl

theorem homogenisingSubst_eq_aeval (k : ℕ) (τ : ι → ℝ) :
    homogenisingSubst (s := s) (φ := φ) p K n k τ = aeval fun v : Var (fun _ : ι => n) =>
      (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl v.1.1) * bK p K n (kap n k τ v.1.1)).coeff v.1.2 := rfl

theorem homogenisingSubst_X (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    homogenisingSubst (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : Var (fun _ : ι => n))) =
      (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l) * bK p K n (kap n k τ l)).coeff j :=
  aeval_X _ _

theorem homogenisingSubst_monomial_mem_filLe (k : ℕ) (τ : ι → ℝ) (u : Var (fun _ : Tw' ι φ s => n) → ℤ)
    (G : Var (fun _ : ι => n) → ℤ)
    (hG : ∀ v : Var (fun _ : ι => n), (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl v.1.1) *
      bK p K n (kap n k τ v.1.1)).coeff v.1.2 ∈ (WittJetsTheory.filLe K u).F (G v))
    (a : Mon (fun _ : ι => n)) (c : K) :
    homogenisingSubst (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (WittJetsTheory.filLe K u).F (Finsupp.weight G a) := by
  rw [homogenisingSubst_eq_aeval]
  have hC : ∀ c : K, algebraMap K (O K (fun _ : Tw' ι φ s => n)) c ∈ (WittJetsTheory.filLe K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WittJetsTheory.C_mem_filLe u c
  exact WittJetsTheory.Fil.aeval_le (WittJetsTheory.filLe K u) (WittJetsTheory.filLe_mono u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem homogenisingSubst_mem_filLe_zero (k : ℕ) (τ : ι → ℝ) (u : Var (fun _ : Tw' ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(tT, j), hj.2⟩ ≤ 0) (P : O K (fun _ : ι => n)) :
    homogenisingSubst (s := s) (φ := φ) p K n k τ P ∈ (WittJetsTheory.filLe K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : Var (fun _ : ι => n), (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl v.1.1) *
      bK p K n (kap n k τ v.1.1)).coeff v.1.2 ∈ (WittJetsTheory.filLe K u).F ((fun _ => 0) v) := fun v =>
    WittJetsTheory.filLe_mono u (le_of_eq (by simp))
      (coeff_universal_mul_inverseSeries_mem_filLe u 0 le_rfl v.1.1 _ v.1.2
        (universal_inl_components_mem_filLe u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (nu_components_mem_filLe u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := homogenisingSubst_monomial_mem_filLe k τ u _ hG a (P.coeff a)
  rwa [weight_const_zero] at h

theorem homogenisingSubst_monomial_mem_weightedDegreeLE (k : ℕ) (τ : ι → ℝ) (cw : Tw' ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, cw (Sum.inl l) ≤ c l) (hg : cw tT ≤ g) (a : Mon (fun _ : ι => n)) (c₀ : K) :
    homogenisingSubst (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ weightedDegreeLE p _ K (fun l => (cw l : ℝ))
      (deg p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * deg p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : Var (fun _ : Tw' ι φ s => n) → ℤ := fun v => ((cw v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : Var (fun _ : ι => n), (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl v.1.1) *
      bK p K n (kap n k τ v.1.1)).coeff v.1.2 ∈ (WittJetsTheory.filLe K u).F
        ((fun v : Var (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    WittJetsTheory.filLe_mono u (le_of_eq (by push_cast; ring))
      (coeff_universal_mul_inverseSeries_mem_filLe u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (universal_inl_components_mem_filLe u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (nu_components_mem_filLe u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := mem_dLe_of_mem_filLe_natWeight cw (homogenisingSubst_monomial_mem_filLe k τ u _ hG a c₀)
  rw [weight_add_mul_eq, WittJetsTheory.weight_cast, WittJetsTheory.weight_cast] at h
  refine mem_dLe.2 fun b hb => (mem_dLe.1 h b hb).trans (le_of_eq ?_)
  have Ec := deg_natCast_mul_pow_eq (p := p) c a
  have Eg := deg_natCast_mul_pow_eq (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -Ec - ((n : ℝ) - 1) * Eg

theorem coeff_zero_inverseSeries (hn : 0 < n) (kk : ℕ) : (bK (ι := ι) (φ := φ) (s := s) p K n kk).coeff 0 = 1 := by
  let c₀ : WittVector p (O K (fun _ : Tw' ι φ s => n)) →+* O K (fun _ : Tw' ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (nuH p K n) = 0 := by simp [c₀, nuH]
  have e : (bK (ι := ι) (φ := φ) (s := s) p K n kk).coeff 0 = c₀ (bK p K n kk) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, bK, map_sum, Finset.sum_range_succ']
  simp [hν]

theorem coeff_zero_uni_of_pos {σ : Type} (hn : 0 < n) (l : σ) :
    (uni p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : Var (fun _ : σ => n)) := by
  simp only [uni, WittVector.coeff_mk]
  exact dif_pos hn

theorem homogenisingSubst_comp_bar (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (homogenisingSubst (s := s) (φ := φ) p K n k τ).comp (bar p (fun _ : ι => n) K) =
      (bar p (fun _ : Tw' ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : homogenisingSubst (s := s) (φ := φ) p K n k τ ((uni p (fun _ : ι => n) K l).coeff 0) =
      (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (coeff_zero_uni_of_pos hn l)).trans (homogenisingSubst_X k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, coeff_zero_inverseSeries hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, bar, bar, aeval_X, aeval_X, map_pow, e]

end

open Classical in
theorem phiLaws : PhiLaws := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := homogenisingSubst_mem_filLe_zero (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = t0 n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := WittJetsTheory.mem_filLe.1 h b hb
    rw [weight_ite_eq_apply] at h1
    show b (t0 n hn) = 0
    omega
  ·
    have h := homogenisingSubst_mem_filLe_zero (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((indQNat (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ)) (fun l j hj => by simp [indQNat])
      (fun j hj => by simp [indQNat, tT]) P
    have h' := mem_dLe_of_mem_filLe_natWeight indQNat h
    have hω : ∀ l, placeTowerIndicator (ι := ι) (φ := φ) (s := s) l ≤ (indQNat l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [placeTowerIndicator, indQNat]
    refine mem_dLe.2 fun b hb => (deg_mono hω b).trans ((mem_dLe.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, omH (ι := ι) (φ := φ) (s := s) n k τ l ≤ (omN n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [omH, omN]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : homogenisingSubst (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weightedDegreeLE p _ K (fun l => (omN n k τ l : ℝ))
        (deg p (fun l => (kap n k τ l : ℝ)) a + ((n : ℝ) - 1) * deg p 1 a) := by
      have := homogenisingSubst_monomial_mem_weightedDegreeLE (s := s) (φ := φ) (p := p) (K := K) k τ (omN n k τ) (kap n k τ) 1
        (fun l => le_rfl) (by simp [omN, tT]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine mem_dLe.2 fun b hb => (deg_mono hω b).trans ((mem_dLe.1 h b hb).trans ?_)
    exact add_le_add (mem_dLe.1 he a ha) (mul_le_mul_of_nonneg_left (mem_dLe.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : homogenisingSubst (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weightedDegreeLE p _ K 1
        (deg p 1 a + ((n : ℝ) - 1) * deg p 1 a) := by
      have := homogenisingSubst_monomial_mem_weightedDegreeLE (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1) (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine mem_dLe.2 fun b hb => (mem_dLe.1 h b hb).trans ?_
    calc deg p 1 a + ((n : ℝ) - 1) * deg p 1 a = n * deg p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (mem_dLe.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (homogenisingSubst_comp_bar hn k τ) _

end AbcNumberFields.E.Homog
