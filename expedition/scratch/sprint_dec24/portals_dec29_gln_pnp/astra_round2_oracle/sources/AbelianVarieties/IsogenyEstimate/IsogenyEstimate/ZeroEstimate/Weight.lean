import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

section Graded

variable {σ : Type}

def BoundedWeightPolynomials (A : Set σ) (g : σ → ℕ) (N : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {s | (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N}

variable {A : Set σ} {g : σ → ℕ}

theorem gr_mono {N N' : ℕ} (h : N ≤ N') {p : MvPolynomial σ ℂ} (hp : p ∈ BoundedWeightPolynomials A g N) :
    p ∈ BoundedWeightPolynomials A g N' := by
  rw [BoundedWeightPolynomials, mem_restrictSupport_iff] at hp ⊢
  intro s hs
  exact ⟨(hp hs).1, (hp hs).2.trans h⟩

theorem gr_mul {N N' : ℕ} {p q : MvPolynomial σ ℂ} (hp : p ∈ BoundedWeightPolynomials A g N) (hq : q ∈ BoundedWeightPolynomials A g N') :
    p * q ∈ BoundedWeightPolynomials A g (N + N') := by
  classical
  rw [BoundedWeightPolynomials, mem_restrictSupport_iff] at hp hq ⊢
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp [(hp ha).1 x hx, (hq hb).1 x hx]
  · rw [map_add]
    exact Nat.add_le_add (hp ha).2 (hq hb).2

theorem gr_C (c : ℂ) : (C c : MvPolynomial σ ℂ) ∈ BoundedWeightPolynomials A g 0 := by
  classical
  rw [BoundedWeightPolynomials, mem_restrictSupport_iff]
  intro s hs
  rw [C_apply] at hs
  have := support_monomial_subset hs
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem gr_X {x : σ} (hx : x ∈ A) : (X x : MvPolynomial σ ℂ) ∈ BoundedWeightPolynomials A g (g x) := by
  classical
  rw [BoundedWeightPolynomials, mem_restrictSupport_iff]
  intro s hs
  rw [support_X, Finset.coe_singleton, Set.mem_singleton_iff] at hs
  subst hs
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hy hx
  · rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

theorem gr_pow {N : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ BoundedWeightPolynomials A g N) (n : ℕ) :
    p ^ n ∈ BoundedWeightPolynomials A g (n * N) := by
  induction n with
  | zero => simpa using gr_C (A := A) (g := g) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact gr_mul ih hp

theorem gr_prod {ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℂ) (a : ι → ℕ)
    (h : ∀ i ∈ t, f i ∈ BoundedWeightPolynomials A g (a i)) : (∏ i ∈ t, f i) ∈ BoundedWeightPolynomials A g (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using gr_C (A := A) (g := g) 1
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact gr_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem gr_map {τ : Type} {B : Set τ} {g' : τ → ℕ} {N N' : ℕ}
    (φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (h : ∀ (s : σ →₀ ℕ) (c : ℂ), (∀ x, x ∉ A → s x = 0) → Finsupp.weight g s ≤ N →
      φ (monomial s c) ∈ BoundedWeightPolynomials B g' N') {p : MvPolynomial σ ℂ} (hp : p ∈ BoundedWeightPolynomials A g N) :
    φ p ∈ BoundedWeightPolynomials B g' N' := by
  rw [BoundedWeightPolynomials, mem_restrictSupport_iff] at hp
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs => h s _ (hp hs).1 (hp hs).2

theorem gr_pderiv {N : ℕ} (x : σ) {p : MvPolynomial σ ℂ} (hp : p ∈ BoundedWeightPolynomials A g N) :
    pderiv x p ∈ BoundedWeightPolynomials A g N := by
  classical
  refine gr_map (B := A) (g' := g) (pderiv x).toLinearMap (fun s c hA hw => ?_) hp
  show pderiv x (monomial s c) ∈ _
  rw [pderiv_monomial, BoundedWeightPolynomials, mem_restrictSupport_iff]
  intro t ht
  have ht' := support_monomial_subset ht
  rw [Finset.mem_singleton] at ht'
  subst ht'
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [hA y hy]
  · refine le_trans ?_ hw
    have hle : s - Finsupp.single x 1 ≤ s := tsub_le_self
    have := congrArg (Finsupp.weight g) (add_tsub_cancel_of_le hle)
    rw [map_add] at this
    omega

theorem gr_aeval {N : ℕ} (P : Polynomial ℂ) {q : MvPolynomial σ ℂ} (hq : q ∈ BoundedWeightPolynomials A g 0) :
    Polynomial.aeval q P ∈ BoundedWeightPolynomials A g N := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact gr_mono (Nat.zero_le _) (by simpa using gr_pow hq i)

theorem gr_iff {N : ℕ} {p : MvPolynomial σ ℂ} :
    p ∈ BoundedWeightPolynomials A g N ↔ ∀ s ∈ p.support, (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N := by
  rw [BoundedWeightPolynomials, mem_restrictSupport_iff]
  rfl

end Graded

def AllowedVariables (J : Finset (Fin 4)) : Set (Fin 8 ⊕ Fin 8) := {x | ∀ k, x = Sum.inl k → k ∈ CoordinateVariables J}

def gVariableWeight : Fin 8 ⊕ Fin 8 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem castAdd_mem_variables_of_mem {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.castAdd 4 i ∈ CoordinateVariables J :=
  ⟨i, hi, Or.inl rfl⟩

theorem natAdd_mem_variables_of_mem {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.natAdd 4 i ∈ CoordinateVariables J :=
  ⟨i, hi, Or.inr rfl⟩

theorem gX_mem_gr_one {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : leftXVariable i ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight 1 :=
  gr_X (g := gVariableWeight) (fun k hk => by cases hk; exact castAdd_mem_variables_of_mem hi)

theorem gY_mem_gr_one {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : leftYVariable i ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight 1 :=
  gr_X (g := gVariableWeight) (fun k hk => by cases hk; exact natAdd_mem_variables_of_mem hi)

theorem aX_mem_boundedWeightPolynomials {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : aX i ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N :=
  gr_mono (Nat.zero_le _) (gr_X (g := gVariableWeight) (fun k hk => by cases hk))

theorem aY_mem_gr {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : aY i ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N :=
  gr_mono (Nat.zero_le _) (gr_X (g := gVariableWeight) (fun k hk => by cases hk))

theorem xnum_mem_gr_three (l : ℂ) {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) :
    chordNumeratorX l i ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight 3 := by
  have h1 : leftYVariable i - aY i ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight 1 := Submodule.sub_mem _ (gY_mem_gr_one hi) (aY_mem_gr i)
  have h2 : leftXVariable i - aX i ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight 1 := Submodule.sub_mem _ (gX_mem_gr_one hi) (aX_mem_boundedWeightPolynomials i)
  have h3 : MvPolynomial.C (a2 l) + leftXVariable i + aX i ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (gr_mono (Nat.zero_le _) (gr_C _)) (gX_mem_gr_one hi))
      (aX_mem_boundedWeightPolynomials i)
  have := gr_mul h3 (gr_pow h2 2)
  exact Submodule.sub_mem _ (gr_mono (by norm_num) (gr_pow h1 2)) this

theorem Num_gr (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ)
    (hF : ∀ i, F.degreeOf i < D) : Num l J D F ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight (12 * D) := by
  refine Submodule.sum_mem _ fun m hm => ?_
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (if i ∈ J then (leftXVariable i - aX i) ^ (2 * D - 2 * m i) * chordNumeratorX l i ^ m i else aX i ^ m i) ∈
        BoundedWeightPolynomials (AllowedVariables J) gVariableWeight (3 * D) := by
    intro i _
    have hmi : m i < D := lt_of_le_of_lt (monomial_le_degreeOf i hm) (hF i)
    split_ifs with hi
    · have h2 : leftXVariable i - aX i ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight 1 := Submodule.sub_mem _ (gX_mem_gr_one hi) (aX_mem_boundedWeightPolynomials i)
      refine gr_mono ?_ (gr_mul (gr_pow h2 _) (gr_pow (xnum_mem_gr_three l hi) _))
      omega
    · exact gr_mono (Nat.zero_le _) (by simpa using gr_pow (aX_mem_boundedWeightPolynomials (J := J) (N := 0) i) (m i))
  have := gr_prod Finset.univ _ (fun _ => 3 * D) hfac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h12 : 4 * (3 * D) = 12 * D := by ring
  rw [h12] at this
  simpa using gr_mul (gr_C (A := AllowedVariables J) (g := gVariableWeight) (F.coeff m)) this

theorem aDerivation_mem_boundedWeightPolynomials {l : ℂ} (Λ : Lat l) {J : Finset (Fin 4)} {N : ℕ} (i : Fin 4) {q : DoubledPolyRing}
    (hq : q ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N) : dAI Λ i q ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N := by
  simp only [dAI, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · rw [two_mul, add_mul]
    have := gr_mul (aY_mem_gr (J := J) (N := 0) i) (gr_pderiv (Sum.inr (Fin.castAdd 4 i)) hq)
    rw [zero_add] at this
    exact Submodule.add_mem _ this this
  · have := gr_mul (gr_aeval (N := 0) (Polynomial.derivative (Λ.fc i)) (aX_mem_boundedWeightPolynomials (J := J) (N := 0) i))
      (gr_pderiv (Sum.inr (Fin.natAdd 4 i)) hq)
    rwa [zero_add] at this

theorem dAv_gr {l : ℂ} (Λ : Lat l) {J : Finset (Fin 4)} {N : ℕ} (v : Fin 4 → ℂ) {q : DoubledPolyRing}
    (hq : q ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N) : aDirectionalDerivation Λ v q ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N := by
  have key : ∀ t : Finset (Fin 4), (∑ i ∈ t, v i • dAI Λ i) q ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (aDerivation_mem_boundedWeightPolynomials Λ j hq)) ih
  exact key Finset.univ

theorem aIteratedDerivation_mem_boundedWeightPolynomials {l : ℂ} (Λ : Lat l) {J : Finset (Fin 4)} {N : ℕ} (κ : Fin 2 → ℕ) {q : DoubledPolyRing}
    (hq : q ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N) : aIteratedDerivation Λ κ q ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N := by
  have it : ∀ (v : Fin 4 → ℂ) (k : ℕ) (r : DoubledPolyRing), r ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N →
      (⇑(aDirectionalDerivation Λ v))^[k] r ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N := by
    intro v k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply']
      exact dAv_gr Λ v (ih r hr)
  exact it _ _ _ (it _ _ _ hq)

theorem spec_inl (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inl k)) = X k := by
  simp [spec]

theorem spec_inr (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inr k)) = C (a k) := by
  simp [spec]

theorem spec_gr {J : Finset (Fin 4)} {N : ℕ} (a : Fin 8 → ℂ) {q : DoubledPolyRing}
    (hq : q ∈ BoundedWeightPolynomials (AllowedVariables J) gVariableWeight N) : spec a q ∈ BoundedWeightPolynomials (CoordinateVariables J) (fun _ => 1) N := by
  classical
  refine gr_map (spec a).toLinearMap (fun s c hA hw => ?_) hq
  show spec a (monomial s c) ∈ _
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hfac : ∀ x ∈ s.support, spec a (X x ^ s x) ∈ BoundedWeightPolynomials (CoordinateVariables J) (fun _ => 1) (s x * gVariableWeight x) := by
    intro x _
    rw [map_pow]
    rcases x with k | k
    · rw [spec_inl]
      by_cases hk : k ∈ CoordinateVariables J
      · have := gr_pow (gr_X (A := CoordinateVariables J) (g := fun _ => 1) hk) (s (Sum.inl k))
        simpa only [gVariableWeight, Sum.elim_inl] using this
      · have h0 : s (Sum.inl k) = 0 := hA _ (fun h => hk (h k rfl))
        rw [h0, pow_zero, zero_mul]
        simpa using gr_C (A := CoordinateVariables J) (g := fun _ => 1) (1 : ℂ)
    · rw [spec_inr]
      have := gr_pow (gr_C (A := CoordinateVariables J) (g := fun _ => 1) (a k)) (s (Sum.inr k))
      simpa only [gVariableWeight, Sum.elim_inr, mul_zero] using this
  have := gr_prod s.support _ _ hfac
  have hw' : ∑ x ∈ s.support, s x * gVariableWeight x = Finsupp.weight gVariableWeight s := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hw'] at this
  have hC : spec a (C c) = C c := by rw [spec, aeval_C, algebraMap_eq]
  rw [hC]
  have h2 := gr_mul (gr_C (A := CoordinateVariables J) (g := fun _ => 1) c) this
  rw [zero_add] at h2
  exact gr_mono hw h2

theorem gr_supported {J : Finset (Fin 4)} {N : ℕ} {b : Pol} (hb : b ∈ BoundedWeightPolynomials (CoordinateVariables J) (fun _ => 1) N) :
    b ∈ MvPolynomial.supported ℂ (CoordinateVariables J) ∧ b.totalDegree ≤ N := by
  rw [gr_iff] at hb
  constructor
  · rw [mem_supported]
    intro k hk
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hk
    obtain ⟨d, hd, hkd⟩ := hk
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hkd) ((hb d hd).1 k hn)
  · rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have := (hb d hd).2
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this

end

end IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

theorem Z3a_holds : Z.Z3a := by
  intro l Λ F D n p J Γ p1 hF b hb
  obtain ⟨κ, z, _, _, rfl⟩ := hb
  exact gr_supported (spec_gr _ (aIteratedDerivation_mem_boundedWeightPolynomials Λ κ (Num_gr l J D F hF)))

end IsogenyEstimate.TranscendenceArgument
