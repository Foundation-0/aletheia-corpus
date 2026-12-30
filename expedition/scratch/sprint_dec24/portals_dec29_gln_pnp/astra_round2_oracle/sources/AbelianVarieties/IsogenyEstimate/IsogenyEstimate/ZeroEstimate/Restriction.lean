import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.TaylorRingHom
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Curves
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.FlowsAlongLines
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z

noncomputable section

section Gen

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

theorem derivationWord_map {n : ℕ} (δ : Fin n → Derivation ℂ B B) (δ' : Fin n → Derivation ℂ B' B')
    (φ : B' → B) (h : ∀ j b, φ (δ' j b) = δ j (φ b)) (μ : Fin n →₀ ℕ) (b : B') :
    derivationWord δ μ (φ b) = φ (derivationWord δ' μ b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CommutingDerivationTaylor.derivationWord_succ, CommutingDerivationTaylor.derivationWord_succ,
      ih (fun j => δ j.succ) (fun j => δ' j.succ) (fun j b => h j.succ b)]
    have hc : Function.Semiconj φ (δ' 0) (δ 0) := fun b => h 0 b
    exact ((hc.iterate_right (μ 0)) _).symm

theorem derivationWord_single {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (μ : Fin n →₀ ℕ) (j : Fin n) (b : B) :
    derivationWord δ (μ + Finsupp.single j 1) b = derivationWord δ μ (δ j b) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [CommutingDerivationTaylor.derivationWord_succ, CommutingDerivationTaylor.derivationWord_succ]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 : (μ + Finsupp.single 0 1).tail = μ.tail := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, (Fin.succ_ne_zero k).symm]
      have h2 : (μ + Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 + 1 := by simp
      rw [h1, h2, Function.iterate_succ_apply,
        derivationWord_map (fun j => δ j.succ) (fun j => δ j.succ) (δ 0) (fun k b => hc 0 k.succ b)]
    · have h1 : (μ + Finsupp.single j.succ 1).tail = μ.tail + Finsupp.single j 1 := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h2 : (μ + Finsupp.single j.succ 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 := by
        simp [Finsupp.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h1, h2, ih (fun j => δ j.succ) (fun a b c => hc a.succ b.succ c)]

theorem fac_single {n : ℕ} (μ : Fin n →₀ ℕ) (j : Fin n) :
    (∏ k, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ)) =
      ((μ j : ℂ) + 1) * ∏ k, ((μ k).factorial : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((μ k).factorial : ℂ)) (Finset.mem_univ j)]
  have hrest : ∏ k ∈ Finset.univ.erase j, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ) =
      ∏ k ∈ Finset.univ.erase j, ((μ k).factorial : ℂ) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ j := Finset.ne_of_mem_erase hk
    simp [Finsupp.single_apply, hk'.symm]
  rw [hrest]
  simp [Nat.factorial_succ]
  ring

theorem pderiv_derivationTaylorSeries {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (α : B →+* ℂ) (j : Fin n) (b : B) :
    MvPowerSeries.pderiv j (derivationTaylorSeries₂ δ α b) = derivationTaylorSeries₂ δ α (δ j b) := by
  ext μ
  rw [MvPowerSeries.coeff_pderiv]
  show derivationTaylorSeries₂ δ α b (μ + Finsupp.single j 1 : Fin n →₀ ℕ) * ((μ j : ℂ) + 1) = derivationTaylorSeries₂ δ α (δ j b) μ
  unfold derivationTaylorSeries₂
  rw [derivationWord_single δ hc, fac_single]
  have h1 : ((μ j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h2 : (∏ k, ((μ k).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem iter_semiconj {X Y : Type} (f : X → Y) (g : X → X) (g' : Y → Y)
    (h : ∀ x, g' (f x) = f (g x)) (k : ℕ) (x : X) : g'^[k] (f x) = f (g^[k] x) := by
  have hc : Function.Semiconj f g g' := fun x => (h x).symm
  exact ((hc.iterate_right k) x).symm

theorem constantCoeff_derivationTaylorSeries {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) :
    MvPowerSeries.constantCoeff (derivationTaylorSeries₂ δ α b) = α b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show derivationTaylorSeries₂ δ α b 0 = α b
  unfold derivationTaylorSeries₂ derivationWord
  simp

theorem derivationWord_kill {n : ℕ} (δ : Fin n → Derivation ℂ B B) (g : B) (h : ∀ j, δ j g = 0)
    (μ : Fin n →₀ ℕ) : derivationWord δ μ g = g ∨ derivationWord δ μ g = 0 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [CommutingDerivationTaylor.derivationWord_succ]
    have hz : ∀ k, (⇑(δ 0))^[k] (0 : B) = 0 := fun k => Function.iterate_fixed (map_zero _) k
    rcases ih (fun j => δ j.succ) (fun j => h j.succ) μ.tail with e | e <;> rw [e]
    · rcases Nat.eq_zero_or_pos (μ 0) with h0 | h0
      · left; rw [h0]; rfl
      · right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hk, Function.iterate_succ_apply, h 0, hz]
    · right; exact hz _

theorem derivationTaylorSeries_eq_zero {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (g : B)
    (h : ∀ j, δ j g = 0) (hα : α g = 0) : derivationTaylorSeries₂ δ α g = 0 := by
  ext μ
  show derivationTaylorSeries₂ δ α g μ = 0
  unfold derivationTaylorSeries₂
  rcases derivationWord_kill δ g h μ with e | e <;> rw [e] <;> simp [hα]

theorem ps_unique {n : ℕ} {X : Type} (δ : Fin n → X → X) (Φ1 Φ2 : X → MvPowerSeries (Fin n) ℂ)
    (h1 : ∀ j b, MvPowerSeries.pderiv j (Φ1 b) = Φ1 (δ j b))
    (h2 : ∀ j b, MvPowerSeries.pderiv j (Φ2 b) = Φ2 (δ j b))
    (h0 : ∀ b, MvPowerSeries.constantCoeff (Φ1 b) = MvPowerSeries.constantCoeff (Φ2 b))
    (b : X) : Φ1 b = Φ2 b := by
  ext μ
  revert b
  refine Finsupp.induction μ ?_ ?_
  · intro b
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · intro a k f _ _ ih
    have key : ∀ t : ℕ, ∀ b, MvPowerSeries.coeff (Finsupp.single a t + f) (Φ1 b) =
        MvPowerSeries.coeff (Finsupp.single a t + f) (Φ2 b) := by
      intro t
      induction t with
      | zero => simpa using ih
      | succ t iht =>
        intro b
        have e1 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h1 a b)
        have e2 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h2 a b)
        rw [MvPowerSeries.coeff_pderiv] at e1 e2
        have hs : Finsupp.single a t + f + Finsupp.single a 1 = Finsupp.single a (t + 1) + f := by
          rw [Finsupp.single_add]; abel
        rw [hs] at e1 e2
        have hne : (((Finsupp.single a t + f : Fin n →₀ ℕ) a : ℕ) : ℂ) + 1 ≠ 0 :=
          Nat.cast_add_one_ne_zero _
        have := e1.trans ((iht (δ a b)).trans e2.symm)
        exact mul_right_cancel₀ hne this
    exact key k

end Gen

section Res

variable {k : ℕ}

def restrictFirstVariable (f : MvPowerSeries (Fin (k + 1)) ℂ) : MvPowerSeries (Fin k) ℂ :=
  fun μ => MvPowerSeries.coeff (Finsupp.cons 0 μ) f

def res1 (k : ℕ) : MvPowerSeries (Fin (k + 1)) ℂ →+* MvPowerSeries (Fin k) ℂ where
  toFun f := restrictFirstVariable f
  map_one' := by
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) 1 = MvPowerSeries.coeff μ 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have : (Finsupp.cons 0 μ = 0) ↔ μ = 0 := by
      constructor
      · intro h
        ext i
        have := congrArg (fun s => s i.succ) h
        simpa [Finsupp.cons_succ] using this
      · intro h; rw [h, Finsupp.cons_zero_zero]
    simp only [this]
  map_mul' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f * g) = _
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_nbij' (fun p => (Finsupp.cons 0 p.1, Finsupp.cons 0 p.2))
      (fun q => (q.1.tail, q.2.tail)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal, CommutingDerivationTaylor.cons_add_cons, hp']
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← CommutingDerivationTaylor.tail_add', hq',
        Finsupp.tail_cons]
    · intro p _
      simp [Finsupp.tail_cons]
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h0 : q.1 0 + q.2 0 = 0 := by
        have := congrArg (fun s => s 0) hq'
        simpa [Finsupp.cons_zero] using this
      have a0 : q.1 0 = 0 := by omega
      have b0 : q.2 0 = 0 := by omega
      ext1
      · show Finsupp.cons 0 q.1.tail = q.1
        rw [← a0, Finsupp.cons_tail]
      · show Finsupp.cons 0 q.2.tail = q.2
        rw [← b0, Finsupp.cons_tail]
    · intro p _
      rfl
  map_zero' := by
    ext μ
    rfl
  map_add' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f + g) = _
    rw [map_add]
    rfl

theorem coeff_res1 (f : MvPowerSeries (Fin (k + 1)) ℂ) (μ : Fin k →₀ ℕ) :
    MvPowerSeries.coeff μ (res1 k f) = MvPowerSeries.coeff (Finsupp.cons 0 μ) f := rfl

end Res

end

end IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

namespace IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

theorem fin8_cases (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  revert k; decide

theorem der_comm_of_X {σ : Type} (D1 D2 : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (h : ∀ k, D1 (D2 (X k)) = D2 (D1 (X k))) (p : MvPolynomial σ ℂ) : D1 (D2 p) = D2 (D1 p) := by
  have hz : ⁅D1, D2⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, h k, sub_self]; rfl
  have := congrArg (fun D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) => D p) hz
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

theorem der_two_mul {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (p : A) :
    D (2 * p) = 2 * D p := by
  rw [two_mul, map_add, two_mul]

section DerivationsAlong

variable {l : ℂ} (Λ : Lat l)

def gBlockDerivation (i : Fin 4) : Derivation ℂ DoubledPolyRing DoubledPolyRing :=
  (2 * leftYVariable i) • MvPolynomial.pderiv (Sum.inl (Fin.castAdd 4 i)) +
    (Polynomial.aeval (leftXVariable i) (Polynomial.derivative (Λ.fc i))) •
      MvPolynomial.pderiv (Sum.inl (Fin.natAdd 4 i))

def gDirectionalDerivation (v : Fin 4 → ℂ) : Derivation ℂ DoubledPolyRing DoubledPolyRing := ∑ i, v i • gBlockDerivation Λ i

theorem gDirectionalDerivation_gX (v : Fin 4 → ℂ) (i : Fin 4) : gDirectionalDerivation Λ v (leftXVariable i) = v i • (2 * leftYVariable i) := by
  simp only [gDirectionalDerivation, gBlockDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, leftXVariable,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, leftYVariable]

theorem gDirectionalDerivation_gY (v : Fin 4 → ℂ) (i : Fin 4) :
    gDirectionalDerivation Λ v (leftYVariable i) = v i • Polynomial.aeval (leftXVariable i) (Polynomial.derivative (Λ.fc i)) := by
  simp only [gDirectionalDerivation, gBlockDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, leftYVariable,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, leftXVariable]

theorem gDirectionalDerivation_aX (v : Fin 4 → ℂ) (i : Fin 4) : gDirectionalDerivation Λ v (aX i) = 0 := by
  simp only [gDirectionalDerivation, gBlockDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aX,
    MvPolynomial.pderiv_X]
  simp

theorem gDirectionalDerivation_aY (v : Fin 4 → ℂ) (i : Fin 4) : gDirectionalDerivation Λ v (aY i) = 0 := by
  simp only [gDirectionalDerivation, gBlockDerivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aY,
    MvPolynomial.pderiv_X]
  simp

theorem aDirectionalDerivation_aX (v : Fin 4 → ℂ) (i : Fin 4) : aDirectionalDerivation Λ v (aX i) = v i • (2 * aY i) := by
  simp only [aDirectionalDerivation, dAI, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aX,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, aY]

theorem aDirectionalDerivation_aY (v : Fin 4 → ℂ) (i : Fin 4) :
    aDirectionalDerivation Λ v (aY i) = v i • Polynomial.aeval (aX i) (Polynomial.derivative (Λ.fc i)) := by
  simp only [aDirectionalDerivation, dAI, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aY,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, aX]

theorem aDirectionalDerivation_gX (v : Fin 4 → ℂ) (i : Fin 4) : aDirectionalDerivation Λ v (leftXVariable i) = 0 := by
  simp only [aDirectionalDerivation, dAI, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, leftXVariable,
    MvPolynomial.pderiv_X]
  simp

theorem aDirectionalDerivation_gY (v : Fin 4 → ℂ) (i : Fin 4) : aDirectionalDerivation Λ v (leftYVariable i) = 0 := by
  simp only [aDirectionalDerivation, dAI, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, leftYVariable,
    MvPolynomial.pderiv_X]
  simp

def IsCurveDerivation (D : Derivation ℂ DoubledPolyRing DoubledPolyRing) (c : Fin 4 ⊕ Fin 4 → ℂ) : Prop :=
  ∀ i, D (leftXVariable i) = c (Sum.inl i) • (2 * leftYVariable i) ∧
    D (leftYVariable i) = c (Sum.inl i) • Polynomial.aeval (leftXVariable i) (Polynomial.derivative (Λ.fc i)) ∧
    D (aX i) = c (Sum.inr i) • (2 * aY i) ∧
    D (aY i) = c (Sum.inr i) • Polynomial.aeval (aX i) (Polynomial.derivative (Λ.fc i))

theorem isCurveDerivation_gDirectionalDerivation (v : Fin 4 → ℂ) : IsCurveDerivation Λ (gDirectionalDerivation Λ v) (Sum.elim v 0) := fun i =>
  ⟨gDirectionalDerivation_gX Λ v i, gDirectionalDerivation_gY Λ v i, by rw [gDirectionalDerivation_aX]; simp, by rw [gDirectionalDerivation_aY]; simp⟩

theorem isCurveDerivation_aDirectionalDerivation (v : Fin 4 → ℂ) : IsCurveDerivation Λ (aDirectionalDerivation Λ v) (Sum.elim 0 v) := fun i =>
  ⟨by rw [aDirectionalDerivation_gX]; simp, by rw [aDirectionalDerivation_gY]; simp, aDirectionalDerivation_aX Λ v i, aDirectionalDerivation_aY Λ v i⟩

theorem comm_of_isCurveDerivation {D1 D2 : Derivation ℂ DoubledPolyRing DoubledPolyRing} {c1 c2 : Fin 4 ⊕ Fin 4 → ℂ}
    (h1 : IsCurveDerivation Λ D1 c1) (h2 : IsCurveDerivation Λ D2 c2) (p : DoubledPolyRing) : D1 (D2 p) = D2 (D1 p) := by
  refine der_comm_of_X D1 D2 (fun k => ?_) p
  rcases k with k | k <;> rcases fin8_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show D1 (D2 (leftXVariable i)) = D2 (D1 (leftXVariable i))
    rw [(h2 i).1, (h1 i).1, Derivation.map_smul, Derivation.map_smul, der_two_mul, der_two_mul, (h1 i).2.1, (h2 i).2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (leftYVariable i)) = D2 (D1 (leftYVariable i))
    rw [(h2 i).2.1, (h1 i).2.1, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).1, (h2 i).1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (aX i)) = D2 (D1 (aX i))
    rw [(h2 i).2.2.1, (h1 i).2.2.1, Derivation.map_smul, Derivation.map_smul, der_two_mul, der_two_mul, (h1 i).2.2.2,
      (h2 i).2.2.2]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (aY i)) = D2 (D1 (aY i))
    rw [(h2 i).2.2.2, (h1 i).2.2.2, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).2.2.1, (h2 i).2.2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem curve_g {D : Derivation ℂ DoubledPolyRing DoubledPolyRing} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : IsCurveDerivation Λ D c)
    (i : Fin 4) : D (leftYVariable i ^ 2 - Polynomial.aeval (leftXVariable i) (Λ.fc i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).1, (h i).2.1]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem curve_a {D : Derivation ℂ DoubledPolyRing DoubledPolyRing} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : IsCurveDerivation Λ D c)
    (i : Fin 4) : D (aY i ^ 2 - Polynomial.aeval (aX i) (Λ.fc i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).2.2.1, (h i).2.2.2]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem directionalDerivation_comm (v w : Fin 4 → ℂ) (p : Pol) : Λ.dv v (Λ.dv w p) = Λ.dv w (Λ.dv v p) := by
  refine der_comm_of_X _ _ (fun k => ?_) p
  rcases fin8_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show Λ.dv v (Λ.dv w (xv i)) = Λ.dv w (Λ.dv v (xv i))
    rw [MinimalPrimeChain.directionalDerivation_abscissa, MinimalPrimeChain.directionalDerivation_abscissa, Derivation.map_smul, Derivation.map_smul, der_two_mul, der_two_mul,
      MinimalPrimeChain.dv_yv_eq_smul_aeval_derivative, MinimalPrimeChain.dv_yv_eq_smul_aeval_derivative]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show Λ.dv v (Λ.dv w (yv i)) = Λ.dv w (Λ.dv v (yv i))
    rw [MinimalPrimeChain.dv_yv_eq_smul_aeval_derivative, MinimalPrimeChain.dv_yv_eq_smul_aeval_derivative, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval,
      Derivation.map_aeval, MinimalPrimeChain.directionalDerivation_abscissa, MinimalPrimeChain.directionalDerivation_abscissa]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem directionalDerivation_curve_equation (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.dv v (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, MinimalPrimeChain.directionalDerivation_abscissa, MinimalPrimeChain.dv_yv_eq_smul_aeval_derivative]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem specialization_gX (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (leftXVariable i) = xv i := by simp [spec, leftXVariable, xv]
theorem specialization_gY (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (leftYVariable i) = yv i := by simp [spec, leftYVariable, yv]
theorem specialization_aX (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (aX i) = C (Q (Fin.castAdd 4 i)) := by
  simp [spec, aX]
theorem specialization_aY (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (aY i) = C (Q (Fin.natAdd 4 i)) := by
  simp [spec, aY]

theorem spec_gen (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (k : Fin 8 ⊕ Fin 8) :
    spec Q (gDirectionalDerivation Λ v (X k)) = Λ.dv v (spec Q (X k)) := by
  rcases k with k | k <;> rcases fin8_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show spec Q (gDirectionalDerivation Λ v (leftXVariable i)) = Λ.dv v (spec Q (leftXVariable i))
    rw [gDirectionalDerivation_gX, specialization_gX, MinimalPrimeChain.directionalDerivation_abscissa, map_smul, map_mul, specialization_gY, map_ofNat]
  · show spec Q (gDirectionalDerivation Λ v (leftYVariable i)) = Λ.dv v (spec Q (leftYVariable i))
    rw [gDirectionalDerivation_gY, specialization_gY, MinimalPrimeChain.dv_yv_eq_smul_aeval_derivative, map_smul, ← Polynomial.aeval_algHom_apply, specialization_gX]
  · show spec Q (gDirectionalDerivation Λ v (aX i)) = Λ.dv v (spec Q (aX i))
    rw [gDirectionalDerivation_aX, specialization_aX, map_zero, MvPolynomial.derivation_C]
  · show spec Q (gDirectionalDerivation Λ v (aY i)) = Λ.dv v (spec Q (aY i))
    rw [gDirectionalDerivation_aY, specialization_aY, map_zero, MvPolynomial.derivation_C]

theorem spec_dGv (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (h : DoubledPolyRing) :
    spec Q (gDirectionalDerivation Λ v h) = Λ.dv v (spec Q h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.algHom_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, spec_gen, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

def evalAtPointPair (P Q : Fin 8 → ℂ) : DoubledPolyRing →ₐ[ℂ] ℂ := MvPolynomial.aeval (Sum.elim P Q)

theorem eval_spec (P Q : Fin 8 → ℂ) (h : DoubledPolyRing) :
    MvPolynomial.aeval P (spec Q h) = evalAtPointPair P Q h := by
  have e : (MvPolynomial.aeval P).comp (spec Q) = evalAtPointPair P Q := by
    apply MvPolynomial.algHom_ext
    intro k
    rcases k with k | k <;> simp [spec, evalAtPointPair]
  exact DFunLike.congr_fun e h

theorem aeval_fc_eq_cubic {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Λ.fc i) = (t + algebraMap ℂ A (a2 l / 3)) ^ 3 -
      algebraMap ℂ A ((Λ.blk i).g₂ / 4) * (t + algebraMap ℂ A (a2 l / 3)) -
        algebraMap ℂ A ((Λ.blk i).g₃ / 4) := by
  simp [Lat.fc, shiftedWeierstrassCubic]

theorem aeval_derivative_cubic {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Polynomial.derivative (Λ.fc i)) =
      3 * (t + algebraMap ℂ A (a2 l / 3)) ^ 2 - algebraMap ℂ A ((Λ.blk i).g₂ / 4) := by
  simp only [Lat.fc, shiftedWeierstrassCubic, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_mul, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, map_natCast, Nat.cast_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero,
    sub_zero, mul_one, zero_add, map_ofNat]

def dd (i : Fin 4) : DoubledPolyRing := leftXVariable i - aX i

def chordNumeratorY (l : ℂ) (i : Fin 4) : DoubledPolyRing :=
  -(leftYVariable i * dd i ^ 3 + (leftYVariable i - aY i) * (chordNumeratorX l i - leftXVariable i * dd i ^ 2))

theorem C_a2 : (C (a2 l) : DoubledPolyRing) = 3 * C (a2 l / 3) := by
  rw [← map_ofNat (C : ℂ →+* DoubledPolyRing) 3, ← map_mul]
  congr 1
  ring

theorem poly_I1 {D : Derivation ℂ DoubledPolyRing DoubledPolyRing} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : IsCurveDerivation Λ D c) (i : Fin 4) :
    dd i * D (chordNumeratorX l i) - 2 * chordNumeratorX l i * D (dd i) -
        2 * C (c (Sum.inl i) + c (Sum.inr i)) * chordNumeratorY l i =
      (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (aY i - leftYVariable i)) *
          (leftYVariable i ^ 2 - Polynomial.aeval (leftXVariable i) (Λ.fc i)) -
        (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (aY i - leftYVariable i)) *
          (aY i ^ 2 - Polynomial.aeval (aX i) (Λ.fc i)) := by
  simp only [chordNumeratorX, dd, chordNumeratorY, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [aeval_fc_eq_cubic, aeval_derivative_cubic, MvPolynomial.algebraMap_eq, C_a2, map_add]
  ring

theorem poly_I2 {D : Derivation ℂ DoubledPolyRing DoubledPolyRing} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : IsCurveDerivation Λ D c) (i : Fin 4) :
    dd i * D (chordNumeratorY l i) - 3 * chordNumeratorY l i * D (dd i) -
        C (c (Sum.inl i) + c (Sum.inr i)) *
          (3 * (chordNumeratorX l i + C (a2 l / 3) * dd i ^ 2) ^ 2 - C ((Λ.blk i).g₂ / 4) * dd i ^ 4) =
      ((-3) * (C ((Λ.blk i).g₃ / 4)) * (C (c (Sum.inl i))) + (-3) * (C (c (Sum.inr i))) * (C (a2 l / 3))^3 + (-3) * (C (c (Sum.inr i))) * (aX i)^3 + (-3) * (C (c (Sum.inr i))) * (leftYVariable i)^2 + (3) * (C ((Λ.blk i).g₃ / 4)) * (C (c (Sum.inr i))) + (3) * (C (c (Sum.inr i))) * (leftXVariable i)^3 + (3) * (C (c (Sum.inl i))) * (C (a2 l / 3))^3 + (3) * (C (c (Sum.inl i))) * (leftYVariable i)^2 + (-9) * (C (c (Sum.inr i))) * (aX i) * (C (a2 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (a2 l / 3)) * (aX i)^2 + (-6) * (C (c (Sum.inr i))) * (aX i) * (leftXVariable i)^2 + (-6) * (C (c (Sum.inl i))) * (aY i) * (leftYVariable i) + (-3) * (C ((Λ.blk i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (a2 l / 3)) + (-3) * (C ((Λ.blk i).g₂ / 4)) * (C (c (Sum.inl i))) * (aX i) + (-3) * (C (c (Sum.inl i))) * (C (a2 l / 3)) * (leftXVariable i)^2 + (-3) * (C (c (Sum.inl i))) * (aX i) * (leftXVariable i)^2 + (3) * (C ((Λ.blk i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (a2 l / 3)) + (3) * (C ((Λ.blk i).g₂ / 4)) * (C (c (Sum.inr i))) * (aX i) + (3) * (C (c (Sum.inr i))) * (C (a2 l / 3)) * (leftXVariable i)^2 + (3) * (C (c (Sum.inr i))) * (leftXVariable i) * (aX i)^2 + (6) * (C (c (Sum.inr i))) * (aY i) * (leftYVariable i) + (6) * (C (c (Sum.inl i))) * (C (a2 l / 3)) * (aX i)^2 + (6) * (C (c (Sum.inl i))) * (leftXVariable i) * (aX i)^2 + (9) * (C (c (Sum.inl i))) * (aX i) * (C (a2 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (a2 l / 3)) * (aX i) * (leftXVariable i) + (6) * (C (c (Sum.inl i))) * (C (a2 l / 3)) * (aX i) * (leftXVariable i)) * (leftYVariable i ^ 2 - Polynomial.aeval (leftXVariable i) (Λ.fc i)) +
        ((-3) * (C ((Λ.blk i).g₃ / 4)) * (C (c (Sum.inr i))) + (-3) * (C (c (Sum.inl i))) * (C (a2 l / 3))^3 + (-3) * (C (c (Sum.inl i))) * (leftXVariable i)^3 + (-3) * (C (c (Sum.inl i))) * (aY i)^2 + (3) * (C ((Λ.blk i).g₃ / 4)) * (C (c (Sum.inl i))) + (3) * (C (c (Sum.inr i))) * (C (a2 l / 3))^3 + (3) * (C (c (Sum.inr i))) * (aY i)^2 + (3) * (C (c (Sum.inl i))) * (aX i)^3 + (-9) * (C (c (Sum.inl i))) * (leftXVariable i) * (C (a2 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (aY i) * (leftYVariable i) + (-6) * (C (c (Sum.inl i))) * (C (a2 l / 3)) * (leftXVariable i)^2 + (-6) * (C (c (Sum.inl i))) * (leftXVariable i) * (aX i)^2 + (-3) * (C ((Λ.blk i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (a2 l / 3)) + (-3) * (C ((Λ.blk i).g₂ / 4)) * (C (c (Sum.inr i))) * (leftXVariable i) + (-3) * (C (c (Sum.inr i))) * (C (a2 l / 3)) * (aX i)^2 + (-3) * (C (c (Sum.inr i))) * (leftXVariable i) * (aX i)^2 + (3) * (C ((Λ.blk i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (a2 l / 3)) + (3) * (C ((Λ.blk i).g₂ / 4)) * (C (c (Sum.inl i))) * (leftXVariable i) + (3) * (C (c (Sum.inl i))) * (C (a2 l / 3)) * (aX i)^2 + (3) * (C (c (Sum.inl i))) * (aX i) * (leftXVariable i)^2 + (6) * (C (c (Sum.inr i))) * (C (a2 l / 3)) * (leftXVariable i)^2 + (6) * (C (c (Sum.inr i))) * (aX i) * (leftXVariable i)^2 + (6) * (C (c (Sum.inl i))) * (aY i) * (leftYVariable i) + (9) * (C (c (Sum.inr i))) * (leftXVariable i) * (C (a2 l / 3))^2 + (-6) * (C (c (Sum.inl i))) * (C (a2 l / 3)) * (aX i) * (leftXVariable i) + (6) * (C (c (Sum.inr i))) * (C (a2 l / 3)) * (aX i) * (leftXVariable i)) * (aY i ^ 2 - Polynomial.aeval (aX i) (Λ.fc i)) := by
  simp only [chordNumeratorX, dd, chordNumeratorY, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [aeval_fc_eq_cubic, aeval_derivative_cubic, MvPolynomial.algebraMap_eq, C_a2, map_add]
  ring

end DerivationsAlong

theorem add_pt (L : PeriodPair) (c a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) (hne : U.xL L c a ≠ U.xL L c b) :
    U.xL L c (a + b) = ((U.yL L a - U.yL L b) / (U.xL L c a - U.xL L c b)) ^ 2 - c -
        U.xL L c a - U.xL L c b ∧
      U.yL L (a + b) = -((U.yL L a - U.yL L b) / (U.xL L c a - U.xL L c b) *
        (U.xL L c (a + b) - U.xL L c a) + U.yL L a) := by
  have key := (U2_holds L c).1 a b
  rw [WeierstrassUniformization.psi_some L c ha, WeierstrassUniformization.psi_some L c hb, WeierstrassUniformization.psi_some L c hab,
    WeierstrassCurve.Affine.Point.add_of_X_ne hne] at key
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at key
  obtain ⟨k1, k2⟩ := key
  rw [WeierstrassCurve.Affine.slope_of_X_ne hne] at k1 k2
  have k1' : U.xL L c (a + b) = ((U.yL L a - U.yL L b) / (U.xL L c a - U.xL L c b)) ^ 2 - c -
      U.xL L c a - U.xL L c b := by
    rw [k1]; simp only [WeierstrassCurve.Affine.addX, U.LatticeCubicCurve]; ring
  refine ⟨k1', ?_⟩
  rw [k2, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← k1,
    WeierstrassCurve.Affine.negY]
  simp only [U.LatticeCubicCurve]; ring

section Pts

variable {l : ℂ} (Λ : Lat l)

theorem lat_add (i : Fin 4) (a b : ℂ) (ha : a ∉ (Λ.blk i).lattice) (hb : b ∉ (Λ.blk i).lattice)
    (hab : a + b ∉ (Λ.blk i).lattice) (hne : Λ.xz i a ≠ Λ.xz i b) :
    Λ.xz i (a + b) = ((Λ.yz i a - Λ.yz i b) ^ 2 - (a2 l + Λ.xz i a + Λ.xz i b) *
        (Λ.xz i a - Λ.xz i b) ^ 2) * ((Λ.xz i a - Λ.xz i b)⁻¹) ^ 2 ∧
      Λ.yz i (a + b) = -(Λ.yz i a * (Λ.xz i a - Λ.xz i b) ^ 3 + (Λ.yz i a - Λ.yz i b) *
        (((Λ.yz i a - Λ.yz i b) ^ 2 - (a2 l + Λ.xz i a + Λ.xz i b) * (Λ.xz i a - Λ.xz i b) ^ 2) -
          Λ.xz i a * (Λ.xz i a - Λ.xz i b) ^ 2)) * ((Λ.xz i a - Λ.xz i b)⁻¹) ^ 3 := by
  obtain ⟨h1, h2⟩ := add_pt (Λ.blk i) (a2 l) a b ha hb hab hne
  have hd : Λ.xz i a - Λ.xz i b ≠ 0 := sub_ne_zero.mpr hne
  have e1 : Λ.xz i (a + b) = ((Λ.yz i a - Λ.yz i b) / (Λ.xz i a - Λ.xz i b)) ^ 2 - a2 l -
      Λ.xz i a - Λ.xz i b := h1
  have e2 : Λ.yz i (a + b) = -((Λ.yz i a - Λ.yz i b) / (Λ.xz i a - Λ.xz i b) *
      (Λ.xz i (a + b) - Λ.xz i a) + Λ.yz i a) := h2
  refine ⟨?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [e2, e1]; field_simp; ring

theorem curve_pt (i : Fin 4) (w : ℂ) (hw : w ∉ (Λ.blk i).lattice) :
    Λ.yz i w ^ 2 = Polynomial.eval (Λ.xz i w) (Λ.fc i) :=
  (MinimalPrimeChain.cubic_eval_weierstrassP_eq_sq _ _ _ hw).symm

end Pts

end

end IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

namespace IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

def psiGen (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : DoubledPolyRing →+* MvPowerSeries (Fin n) ℂ) :
    Fin 8 → MvPowerSeries (Fin n) ℂ := fun k =>
  Fin.addCases (motive := fun _ => MvPowerSeries (Fin n) ℂ)
    (fun i => if i ∈ J then Ω (chordNumeratorX l i) * (Ω (dd i))⁻¹ ^ 2 else Ω (aX i))
    (fun i => if i ∈ J then Ω (chordNumeratorY l i) * (Ω (dd i))⁻¹ ^ 3 else Ω (aY i)) k

def AdditionSeriesHom (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : DoubledPolyRing →+* MvPowerSeries (Fin n) ℂ) :
    Pol →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  MvPolynomial.aeval (psiGen l J Ω)

section Psi

variable {l : ℂ} (Λ : Lat l) {n : ℕ} (J : Finset (Fin 4))

def DoubledCurveIdeal : Ideal DoubledPolyRing :=
  Ideal.span {p | (∃ i ∈ J, p = leftYVariable i ^ 2 - Polynomial.aeval (leftXVariable i) (Λ.fc i)) ∨
    ∃ i, p = aY i ^ 2 - Polynomial.aeval (aX i) (Λ.fc i)}

theorem gCurve_mem_doubledCurveIdeal {i : Fin 4} (hi : i ∈ J) : leftYVariable i ^ 2 - Polynomial.aeval (leftXVariable i) (Λ.fc i) ∈ DoubledCurveIdeal Λ J :=
  Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)

theorem aCurve_mem_doubledCurveIdeal (i : Fin 4) : aY i ^ 2 - Polynomial.aeval (aX i) (Λ.fc i) ∈ DoubledCurveIdeal Λ J :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)


theorem additionSeriesHom_abscissa (Ω : DoubledPolyRing →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    AdditionSeriesHom l J Ω (xv i) = if i ∈ J then Ω (chordNumeratorX l i) * (Ω (dd i))⁻¹ ^ 2 else Ω (aX i) := by
  unfold AdditionSeriesHom xv
  rw [MvPolynomial.aeval_X]
  simp only [psiGen, Fin.addCases_left]

theorem additionSeriesHom_ordinate (Ω : DoubledPolyRing →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    AdditionSeriesHom l J Ω (yv i) = if i ∈ J then Ω (chordNumeratorY l i) * (Ω (dd i))⁻¹ ^ 3 else Ω (aY i) := by
  unfold AdditionSeriesHom yv
  rw [MvPolynomial.aeval_X]
  simp only [psiGen, Fin.addCases_right]

theorem psi_inter (Ω : DoubledPolyRing →+* MvPowerSeries (Fin n) ℂ)
    (δ2 : Fin n → Derivation ℂ DoubledPolyRing DoubledPolyRing) (c : Fin n → Fin 4 ⊕ Fin 4 → ℂ)
    (vec : Fin n → Fin 4 → ℂ) (hCD : ∀ j, IsCurveDerivation Λ (δ2 j) (c j))
    (hvec : ∀ j i, vec j i = c j (Sum.inl i) + c j (Sum.inr i))
    (hoff : ∀ j, ∀ i ∉ J, c j (Sum.inl i) = 0)
    (hΩ : ∀ j H, MvPowerSeries.pderiv j (Ω H) = Ω (δ2 j H))
    (hΩC : ∀ a, Ω (C a) = algebraMap ℂ _ a) (hkill : ∀ p ∈ DoubledCurveIdeal Λ J, Ω p = 0)
    (hu : ∀ i ∈ J, MvPowerSeries.constantCoeff (Ω (dd i)) ≠ 0) (j : Fin n) (b : Pol) :
    MvPowerSeries.pderiv j (AdditionSeriesHom l J Ω b) = AdditionSeriesHom l J Ω (Λ.dv (vec j) b) := by
  have gen : ∀ k, MvPowerSeries.pderiv j (AdditionSeriesHom l J Ω (X k)) =
      AdditionSeriesHom l J Ω (Λ.dv (vec j) (X k)) := by
    intro k
    rcases fin8_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hk : (X (Fin.castAdd 4 i) : Pol) = xv i := rfl
      rw [hk, MinimalPrimeChain.directionalDerivation_abscissa, map_smul, map_mul, map_ofNat, additionSeriesHom_abscissa, additionSeriesHom_ordinate]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi]
        have hinv : Ω (dd i) * (Ω (dd i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : dd i * δ2 j (chordNumeratorX l i) - 2 * chordNumeratorX l i * δ2 j (dd i) -
            2 * C (c j (Sum.inl i) + c j (Sum.inr i)) * chordNumeratorY l i ∈ DoubledCurveIdeal Λ J := by
          rw [poly_I1 Λ (hCD j) i]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (gCurve_mem_doubledCurveIdeal Λ J hi))
            (Ideal.mul_mem_left _ _ (aCurve_mem_doubledCurveIdeal Λ J i))
        have key := hkill _ mem
        simp only [map_sub, map_mul, map_ofNat, hΩC] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', hΩ, hΩ,
          hvec j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          pow_one] at key ⊢
        linear_combination ((Ω (dd i))⁻¹ ^ 3) * key +
          (-(Ω (δ2 j (chordNumeratorX l i))) * (Ω (dd i))⁻¹ ^ 2) * hinv
      · rw [if_neg hi, if_neg hi, hΩ, (hCD j i).2.2.1, hvec, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, hΩC, map_mul, map_ofNat, Algebra.smul_def]
    · have hk : (X (Fin.natAdd 4 i) : Pol) = yv i := rfl
      rw [hk, MinimalPrimeChain.dv_yv_eq_smul_aeval_derivative, map_smul, ← Polynomial.aeval_algHom_apply, additionSeriesHom_abscissa, additionSeriesHom_ordinate]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi, aeval_derivative_cubic]
        have hinv : Ω (dd i) * (Ω (dd i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : dd i * δ2 j (chordNumeratorY l i) - 3 * chordNumeratorY l i * δ2 j (dd i) -
            C (c j (Sum.inl i) + c j (Sum.inr i)) *
              (3 * (chordNumeratorX l i + C (a2 l / 3) * dd i ^ 2) ^ 2 - C ((Λ.blk i).g₂ / 4) * dd i ^ 4) ∈
              DoubledCurveIdeal Λ J := by
          rw [poly_I2 Λ (hCD j) i]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (gCurve_mem_doubledCurveIdeal Λ J hi))
            (Ideal.mul_mem_left _ _ (aCurve_mem_doubledCurveIdeal Λ J i))
        have key := hkill _ mem
        simp only [map_sub, map_mul, map_ofNat, map_add, map_pow, hΩC] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', hΩ, hΩ,
          hvec j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          map_add] at key ⊢
        linear_combination ((Ω (dd i))⁻¹ ^ 4) * key +
          (-(algebraMap ℂ _ ((Λ.blk i).g₂ / 4)) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (dd i)) ^ 3 * (Ω (dd i))⁻¹ ^ 3 + (Ω (dd i)) ^ 2 * (Ω (dd i))⁻¹ ^ 2 +
              Ω (dd i) * (Ω (dd i))⁻¹ + 1) +
            3 * (algebraMap ℂ _ (a2 l / 3)) ^ 2 * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (dd i)) ^ 3 * (Ω (dd i))⁻¹ ^ 3 + (Ω (dd i)) ^ 2 * (Ω (dd i))⁻¹ ^ 2 +
              Ω (dd i) * (Ω (dd i))⁻¹ + 1) +
            6 * algebraMap ℂ _ (a2 l / 3) * Ω (chordNumeratorX l i) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
              (Ω (dd i) * (Ω (dd i))⁻¹ ^ 3 + (Ω (dd i))⁻¹ ^ 2) -
            Ω (δ2 j (chordNumeratorY l i)) * (Ω (dd i))⁻¹ ^ 3) * hinv
      · rw [if_neg hi, if_neg hi, aeval_derivative_cubic, hΩ, (hCD j i).2.2.2, hvec, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, hΩC, aeval_derivative_cubic]
        simp only [MvPolynomial.algebraMap_eq, map_sub, map_mul, map_pow, map_add, map_ofNat, hΩC,
          Algebra.smul_def]
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, gen k, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem psi_const (Ω : DoubledPolyRing →+* MvPowerSeries (Fin n) ℂ) (R : Fin 8 → ℂ)
    (h : ∀ k, MvPowerSeries.constantCoeff (psiGen l J Ω k) = R k) (b : Pol) :
    MvPowerSeries.constantCoeff (AdditionSeriesHom l J Ω b) = MvPolynomial.aeval R b := by
  have e : (MvPowerSeries.constantCoeff).comp (AdditionSeriesHom l J Ω).toRingHom =
      (MvPolynomial.aeval R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPowerSeries.algebraMap_apply]
    · intro k
      simp [AdditionSeriesHom, h k]
  exact DFunLike.congr_fun e b

end Psi

end

end IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

namespace IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

theorem derivationTaylorSeries_smul {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (φ : B →ₐ[ℂ] ℂ) (a : ℂ) (b : B) :
    derivationTaylorSeries₂ δ φ.toRingHom (a • b) = a • derivationTaylorSeries₂ δ φ.toRingHom b := by
  ext μ
  rw [MvPowerSeries.coeff_smul]
  show derivationTaylorSeries₂ δ φ.toRingHom (a • b) μ = a * derivationTaylorSeries₂ δ φ.toRingHom b μ
  rw [CommutingDerivationTaylor.derivationTaylorSeries_apply, CommutingDerivationTaylor.derivationTaylorSeries_apply, CommutingDerivationTaylor.scaledDerivationWord_smul]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul]

theorem expHom_C {n : ℕ} (δ : Fin n → Derivation ℂ DoubledPolyRing DoubledPolyRing) (φ : DoubledPolyRing →ₐ[ℂ] ℂ) (a : ℂ) :
    CommutingDerivationTaylor.expHom δ φ.toRingHom (C a) = algebraMap ℂ _ a := by
  have e : (C a : DoubledPolyRing) = a • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [e]
  show derivationTaylorSeries₂ δ φ.toRingHom (a • 1) = _
  rw [derivationTaylorSeries_smul]
  show a • CommutingDerivationTaylor.expHom δ φ.toRingHom 1 = _
  rw [map_one, Algebra.algebraMap_eq_smul_one]

def res2 (k : ℕ) : MvPowerSeries (Fin (k + 2)) ℂ →+* MvPowerSeries (Fin k) ℂ :=
  (res1 k).comp (res1 (k + 1))

theorem restrictTwo_derivationTaylorSeries {B : Type} [CommRing B] [Algebra ℂ B] {k : ℕ} (δ : Fin (k + 2) → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : res2 k (derivationTaylorSeries₂ δ α b) = derivationTaylorSeries₂ (fun j => δ j.succ.succ) α b := by
  ext μ
  show derivationTaylorSeries₂ δ α b (Finsupp.cons 0 (Finsupp.cons 0 μ)) = derivationTaylorSeries₂ (fun j => δ j.succ.succ) α b μ
  unfold derivationTaylorSeries₂
  rw [CommutingDerivationTaylor.derivationWord_succ, CommutingDerivationTaylor.derivationWord_succ]
  simp only [Finsupp.cons_zero, Finsupp.tail_cons, Function.iterate_zero, id, Fin.prod_univ_succ,
    Finsupp.cons_succ, Nat.factorial_zero, Nat.cast_one, one_mul]

section Spans

variable {k : ℕ}

def IteratedPartialDerivative₂ (a b : ℕ) (f : MvPowerSeries (Fin (k + 2)) ℂ) : MvPowerSeries (Fin (k + 2)) ℂ :=
  (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a]
    ((⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] f)

def G2 (a b : ℕ) (g : MvPowerSeries (Fin (k + 2)) ℂ) : Ideal (MvPowerSeries (Fin (k + 2)) ℂ) :=
  Ideal.span {x | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ x = IteratedPartialDerivative₂ a' b' g}

theorem G2_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (g : MvPowerSeries (Fin (k + 2)) ℂ) :
    G2 a b g ≤ G2 a' b' g :=
  Ideal.span_mono fun _ ⟨a'', b'', h1, h2, hx⟩ => ⟨a'', b'', h1.trans ha, h2.trans hb, hx⟩

theorem ps_pderiv_comm {σ : Type} (i j : σ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  classical
  by_cases h : i = j
  · subst h; rfl
  ext μ
  simp only [MvPowerSeries.coeff_pderiv]
  rw [show μ + Finsupp.single i 1 + Finsupp.single j 1 = μ + Finsupp.single j 1 + Finsupp.single i 1
    by abel]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
  ring

theorem span_step0 {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ G2 a b g) :
    MvPowerSeries.pderiv (0 : Fin (k + 2)) x ∈ G2 (a + 1) b g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    exact Ideal.subset_span ⟨a' + 1, b', by omega, hb, by
      simp only [IteratedPartialDerivative₂, Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (G2_mono (Nat.le_succ a) le_rfl g hy'))

theorem span_step1 {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ G2 a b g) :
    MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ) x ∈ G2 a (b + 1) g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    refine Ideal.subset_span ⟨a', b' + 1, ha, by omega, ?_⟩
    have hc : Function.Commute ⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ))
        ⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))) := fun f => ps_pderiv_comm _ _ f
    simp only [IteratedPartialDerivative₂]
    rw [(hc.iterate_right a') _, Function.iterate_succ_apply']
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (G2_mono le_rfl (Nat.le_succ b) g hy'))

theorem mul_mem_G2 (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) : IteratedPartialDerivative₂ a b (f * g) ∈ G2 a b g := by
  have hb : ∀ b, (⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] (f * g) ∈ G2 0 b g := by
    intro b
    induction b with
    | zero =>
      exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨0, 0, le_rfl, le_rfl, rfl⟩)
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact span_step1 ih
  induction a with
  | zero => exact hb b
  | succ a ih =>
    show (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a + 1] _ ∈ _
    rw [Function.iterate_succ_apply']
    exact span_step0 ih

theorem res2_mem (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) :
    res2 k (IteratedPartialDerivative₂ a b (f * g)) ∈
      Ideal.span {y | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ y = res2 k (IteratedPartialDerivative₂ a' b' g)} := by
  have h := Ideal.mem_map_of_mem (res2 k) (mul_mem_G2 f g a b)
  rw [G2, Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨x, ⟨a', b', ha, hb, rfl⟩, rfl⟩
  exact ⟨a', b', ha, hb, rfl⟩

end Spans

end

end IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

namespace IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

def abscissaDiffProdPow (J : Finset (Fin 4)) (D : ℕ) : DoubledPolyRing := ∏ i ∈ J, dd i ^ (2 * D)

theorem num_rel {l : ℂ} {n : ℕ} (Ω : DoubledPolyRing →+* MvPowerSeries (Fin n) ℂ)
    (hΩC : ∀ a, Ω (C a) = algebraMap ℂ _ a) (J : Finset (Fin 4)) (D : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (hdeg : ∀ i, F.degreeOf i < D)
    (hinv : ∀ i ∈ J, Ω (dd i) * (Ω (dd i))⁻¹ = 1) :
    Ω (Num l J D F) = Ω (abscissaDiffProdPow J D) * AdditionSeriesHom l J Ω (abscissaPolynomialInclusion F) := by
  have hF : AdditionSeriesHom l J Ω (abscissaPolynomialInclusion F) = ∑ μ ∈ F.support, algebraMap ℂ _ (F.coeff μ) *
      ∏ i, (psiGen l J Ω (Fin.castAdd 4 i)) ^ μ i := by
    rw [abscissaPolynomialInclusion, AdditionSeriesHom, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have hden : Ω (abscissaDiffProdPow J D) = ∏ i, (if i ∈ J then Ω (dd i) ^ (2 * D) else 1) := by
    rw [abscissaDiffProdPow, map_prod, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [map_pow]
  rw [hF, IsogenyEstimate.TranscendenceArgument.Z.Num, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  rw [map_mul, hΩC, hden, map_prod]
  rw [show (∏ i, (if i ∈ J then Ω (dd i) ^ (2 * D) else 1)) *
      (algebraMap ℂ _ (F.coeff μ) * ∏ i, psiGen l J Ω (Fin.castAdd 4 i) ^ μ i) =
      algebraMap ℂ _ (F.coeff μ) * ∏ i, ((if i ∈ J then Ω (dd i) ^ (2 * D) else 1) *
        psiGen l J Ω (Fin.castAdd 4 i) ^ μ i) by rw [Finset.prod_mul_distrib]; ring]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hμi : μ i < D := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hμ) (hdeg i)
  simp only [psiGen, Fin.addCases_left]
  split_ifs with hi
  · rw [map_mul, map_pow, map_pow]
    rw [show Ω (dd i) ^ (2 * D) = Ω (dd i) ^ (2 * D - 2 * μ i) * Ω (dd i) ^ (2 * μ i) by
      rw [← pow_add]; congr 1; omega]
    have h1 := hinv i hi
    calc Ω (dd i) ^ (2 * D - 2 * μ i) * Ω (chordNumeratorX l i) ^ μ i
        = Ω (dd i) ^ (2 * D - 2 * μ i) * Ω (chordNumeratorX l i) ^ μ i *
            (Ω (dd i) * (Ω (dd i))⁻¹) ^ (2 * μ i) := by rw [h1, one_pow, mul_one]
      _ = _ := by ring
  · rw [map_pow, one_mul]

section Local

variable {l : ℂ} (Λ : Lat l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

def vecs : Fin (m + 2) → Fin 4 → ℂ := Fin.cons Λ.w1 (Fin.cons Λ.w2 u)

def δR : Fin (m + 2) → Derivation ℂ Pol Pol := fun j => Λ.dv (vecs Λ u j)

def derivationCoefficients : Fin (m + 2) → Fin 4 ⊕ Fin 4 → ℂ :=
  Fin.cons (Sum.elim 0 Λ.w1) (Fin.cons (Sum.elim 0 Λ.w2) (fun j => Sum.elim (u j) 0))

def δ2 : Fin (m + 2) → Derivation ℂ DoubledPolyRing DoubledPolyRing :=
  Fin.cons (aDirectionalDerivation Λ Λ.w1) (Fin.cons (aDirectionalDerivation Λ Λ.w2) (fun j => gDirectionalDerivation Λ (u j)))

theorem isCurveDerivation_doubledFamily (j : Fin (m + 2)) : IsCurveDerivation Λ (δ2 Λ u j) (derivationCoefficients Λ u j) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [δ2, derivationCoefficients, Fin.cons_zero]; exact isCurveDerivation_aDirectionalDerivation Λ Λ.w1
  · simp only [δ2, derivationCoefficients, Fin.cons_zero, Fin.cons_succ]; exact isCurveDerivation_aDirectionalDerivation Λ Λ.w2
  · simp only [δ2, derivationCoefficients, Fin.cons_succ]; exact isCurveDerivation_gDirectionalDerivation Λ (u j)

theorem vecs_split (j : Fin (m + 2)) (i : Fin 4) :
    vecs Λ u j i = derivationCoefficients Λ u j (Sum.inl i) + derivationCoefficients Λ u j (Sum.inr i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [vecs, derivationCoefficients, Fin.cons_zero, Fin.cons_succ]

theorem curveDerivationCoeff_eq_zero_of_not_mem (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ cS J) (j : Fin (m + 2)) :
    ∀ i ∉ J, derivationCoefficients Λ u j (Sum.inl i) = 0 := by
  intro i hi
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp [derivationCoefficients]
  · simp [derivationCoefficients]
  · simp only [derivationCoefficients, Fin.cons_succ, Sum.elim_inl]; exact hu j i hi

theorem δ2_comm (i j : Fin (m + 2)) (b : DoubledPolyRing) :
    δ2 Λ u i (δ2 Λ u j b) = δ2 Λ u j (δ2 Λ u i b) :=
  comm_of_isCurveDerivation Λ (isCurveDerivation_doubledFamily Λ u i) (isCurveDerivation_doubledFamily Λ u j) b

theorem δR_comm (i j : Fin (m + 2)) (b : Pol) : δR Λ u i (δR Λ u j b) = δR Λ u j (δR Λ u i b) :=
  directionalDerivation_comm Λ _ _ b

def OmH (P Q : Fin 8 → ℂ) : DoubledPolyRing →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  CommutingDerivationTaylor.expHom (δ2 Λ u) (evalAtPointPair P Q).toRingHom

def PhH (R : Fin 8 → ℂ) : Pol →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  CommutingDerivationTaylor.expHom (δR Λ u) (MvPolynomial.aeval R).toRingHom

theorem pderiv_pairTaylorHom (P Q : Fin 8 → ℂ) (j : Fin (m + 2)) (H : DoubledPolyRing) :
    MvPowerSeries.pderiv j (OmH Λ u P Q H) = OmH Λ u P Q (δ2 Λ u j H) :=
  pderiv_derivationTaylorSeries _ (δ2_comm Λ u) _ j H

theorem pderiv_pointTaylorHom (R : Fin 8 → ℂ) (j : Fin (m + 2)) (b : Pol) :
    MvPowerSeries.pderiv j (PhH Λ u R b) = PhH Λ u R (δR Λ u j b) :=
  pderiv_derivationTaylorSeries _ (δR_comm Λ u) _ j b

theorem constantCoeff_pairTaylorHom (P Q : Fin 8 → ℂ) (H : DoubledPolyRing) :
    MvPowerSeries.constantCoeff (OmH Λ u P Q H) = evalAtPointPair P Q H :=
  constantCoeff_derivationTaylorSeries _ _ H

theorem constantCoeff_pointTaylorHom (R : Fin 8 → ℂ) (b : Pol) :
    MvPowerSeries.constantCoeff (PhH Λ u R b) = MvPolynomial.aeval R b :=
  constantCoeff_derivationTaylorSeries _ _ b

theorem evalAtPointPair_gX (P Q : Fin 8 → ℂ) (i : Fin 4) : evalAtPointPair P Q (leftXVariable i) = P (Fin.castAdd 4 i) := by
  simp [evalAtPointPair, leftXVariable]
theorem evalAtPointPair_gY (P Q : Fin 8 → ℂ) (i : Fin 4) : evalAtPointPair P Q (leftYVariable i) = P (Fin.natAdd 4 i) := by
  simp [evalAtPointPair, leftYVariable]
theorem evalAtPointPair_aX (P Q : Fin 8 → ℂ) (i : Fin 4) : evalAtPointPair P Q (aX i) = Q (Fin.castAdd 4 i) := by
  simp [evalAtPointPair, aX]
theorem evalAtPointPair_aY (P Q : Fin 8 → ℂ) (i : Fin 4) : evalAtPointPair P Q (aY i) = Q (Fin.natAdd 4 i) := by
  simp [evalAtPointPair, aY]

theorem pairTaylorHom_eq_zero_of_mem_doubledCurveIdeal (J : Finset (Fin 4)) (P Q : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.fc i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.fc i)) :
    ∀ p ∈ DoubledCurveIdeal Λ J, OmH Λ u P Q p = 0 := by
  have hle : DoubledCurveIdeal Λ J ≤ RingHom.ker (OmH Λ u P Q) := by
    rw [DoubledCurveIdeal, Ideal.span_le]
    rintro p (⟨i, hi, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine derivationTaylorSeries_eq_zero _ _ _ (fun j => curve_g Λ (isCurveDerivation_doubledFamily Λ u j) i) ?_
      show evalAtPointPair P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, evalAtPointPair_gX, evalAtPointPair_gY,
        Polynomial.coe_aeval_eq_eval, hP i hi, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine derivationTaylorSeries_eq_zero _ _ _ (fun j => curve_a Λ (isCurveDerivation_doubledFamily Λ u j) i) ?_
      show evalAtPointPair P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, evalAtPointPair_aX, evalAtPointPair_aY,
        Polynomial.coe_aeval_eq_eval, hQ i, sub_self]
  exact fun p hp => hle hp

theorem evalAtPointPair_dd (P Q : Fin 8 → ℂ) (i : Fin 4) :
    evalAtPointPair P Q (dd i) = P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i) := by
  rw [dd, map_sub, evalAtPointPair_gX, evalAtPointPair_aX]

theorem psi_eq_phi (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ cS J) (P Q R : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.fc i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.fc i))
    (hne : ∀ i ∈ J, P (Fin.castAdd 4 i) ≠ Q (Fin.castAdd 4 i))
    (hRx : ∀ i ∈ J, R (Fin.castAdd 4 i) = evalAtPointPair P Q (chordNumeratorX l i) * (evalAtPointPair P Q (dd i))⁻¹ ^ 2)
    (hRy : ∀ i ∈ J, R (Fin.natAdd 4 i) = evalAtPointPair P Q (chordNumeratorY l i) * (evalAtPointPair P Q (dd i))⁻¹ ^ 3)
    (hoff : ∀ i ∉ J, R (Fin.castAdd 4 i) = Q (Fin.castAdd 4 i) ∧
      R (Fin.natAdd 4 i) = Q (Fin.natAdd 4 i)) (b : Pol) :
    AdditionSeriesHom l J (OmH Λ u P Q) b = PhH Λ u R b := by
  have hu0 : ∀ i ∈ J, MvPowerSeries.constantCoeff (OmH Λ u P Q (dd i)) ≠ 0 := by
    intro i hi
    rw [constantCoeff_pairTaylorHom, evalAtPointPair_dd]
    exact sub_ne_zero.mpr (hne i hi)
  have hgen : ∀ k, MvPowerSeries.constantCoeff (psiGen l J (OmH Λ u P Q) k) = R k := by
    intro k
    rcases fin8_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [psiGen, Fin.addCases_left]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, constantCoeff_pairTaylorHom, constantCoeff_pairTaylorHom, hRx i hi]
      · rw [constantCoeff_pairTaylorHom, evalAtPointPair_aX, (hoff i hi).1]
    · simp only [psiGen, Fin.addCases_right]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, constantCoeff_pairTaylorHom, constantCoeff_pairTaylorHom, hRy i hi]
      · rw [constantCoeff_pairTaylorHom, evalAtPointPair_aY, (hoff i hi).2]
  refine ps_unique (fun j => ⇑(Λ.dv (vecs Λ u j))) _ _ (fun j b => ?_)
    (fun j b => pderiv_pointTaylorHom Λ u R j b) (fun b => ?_) b
  · exact psi_inter Λ J (OmH Λ u P Q) (δ2 Λ u) (derivationCoefficients Λ u) (vecs Λ u) (isCurveDerivation_doubledFamily Λ u) (vecs_split Λ u)
      (curveDerivationCoeff_eq_zero_of_not_mem Λ u J hu) (pderiv_pairTaylorHom Λ u P Q) (expHom_C _ _) (pairTaylorHom_eq_zero_of_mem_doubledCurveIdeal Λ u J P Q hP hQ) hu0 j b
  · rw [psi_const J (OmH Λ u P Q) R hgen, constantCoeff_pointTaylorHom]

theorem restrictTwo_pairTaylorHom (P Q : Fin 8 → ℂ) (H : DoubledPolyRing) :
    res2 m (OmH Λ u P Q H) =
      derivationTaylorSeries₂ (fun j => Λ.dv (u j)) (MvPolynomial.aeval P).toRingHom (spec Q H) := by
  show res2 m (derivationTaylorSeries₂ (δ2 Λ u) (evalAtPointPair P Q).toRingHom H) = _
  rw [restrictTwo_derivationTaylorSeries]
  have hδ : (fun j : Fin m => δ2 Λ u j.succ.succ) = fun j => gDirectionalDerivation Λ (u j) := by
    funext j; simp [δ2, Fin.cons_succ]
  rw [hδ]
  ext μ
  show derivationTaylorSeries₂ _ _ H μ = derivationTaylorSeries₂ _ _ (spec Q H) μ
  unfold derivationTaylorSeries₂
  rw [derivationWord_map (fun j => Λ.dv (u j)) (fun j => gDirectionalDerivation Λ (u j)) (spec Q)
    (fun j b => spec_dGv Λ Q (u j) b)]
  congr 1
  exact (eval_spec P Q _).symm

theorem restrictTwo_pointTaylorHom (R : Fin 8 → ℂ) (b : Pol) :
    res2 m (PhH Λ u R b) = derivationTaylorSeries₂ (fun j => Λ.dv (u j)) (MvPolynomial.aeval R).toRingHom b := by
  show res2 m (derivationTaylorSeries₂ (δR Λ u) (MvPolynomial.aeval R).toRingHom b) = _
  rw [restrictTwo_derivationTaylorSeries]
  have hδ : (fun j : Fin m => δR Λ u j.succ.succ) = fun j => Λ.dv (u j) := by
    funext j; simp [δR, vecs, Fin.cons_succ]
  rw [hδ]

theorem omH_aIteratedDerivation (P Q : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (H : DoubledPolyRing) :
    OmH Λ u P Q (aIteratedDerivation Λ κ H) = IteratedPartialDerivative₂ (κ 0) (κ 1) (OmH Λ u P Q H) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (OmH Λ u P Q x) =
      OmH Λ u P Q (aDirectionalDerivation Λ Λ.w1 x) := fun x => by
    rw [pderiv_pairTaylorHom]; simp [δ2, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (OmH Λ u P Q x) =
      OmH Λ u P Q (aDirectionalDerivation Λ Λ.w2 x) := fun x => by
    rw [pderiv_pairTaylorHom]; simp [δ2, Fin.cons_zero, Fin.cons_succ]
  simp only [IteratedPartialDerivative₂]
  rw [iter_semiconj _ _ _ h1 (κ 1) H, iter_semiconj _ _ _ h0 (κ 0)]
  rfl

theorem phH_dK_eq_Dk (R : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (b : Pol) :
    PhH Λ u R (Λ.dK κ b) = IteratedPartialDerivative₂ (κ 0) (κ 1) (PhH Λ u R b) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (PhH Λ u R x) =
      PhH Λ u R (Λ.dv Λ.w1 x) := fun x => by
    rw [pderiv_pointTaylorHom]; simp [δR, vecs, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (PhH Λ u R x) =
      PhH Λ u R (Λ.dv Λ.w2 x) := fun x => by
    rw [pderiv_pointTaylorHom]; simp [δR, vecs, Fin.cons_zero, Fin.cons_succ]
  simp only [IteratedPartialDerivative₂]
  rw [iter_semiconj _ _ _ h1 (κ 1) b, iter_semiconj _ _ _ h0 (κ 0)]
  rfl

end Local

end

end IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

namespace IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

theorem not_mem_of_two {L : PeriodPair} {w : ℂ} (h : 2 * w ∉ L.lattice) : w ∉ L.lattice := by
  intro hw
  apply h
  rw [two_mul]
  exact L.lattice.add_mem hw hw

theorem evalAtPointPair_xnum {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    evalAtPointPair P Q (chordNumeratorX l i) = (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
      (a2 l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
        (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2 := by
  rw [chordNumeratorX]
  simp only [map_sub, map_mul, map_pow, map_add, evalAtPointPair_gX, evalAtPointPair_gY, evalAtPointPair_aX, evalAtPointPair_aY,
    MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem evalAtPointPair_ynum {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    evalAtPointPair P Q (chordNumeratorY l i) = -(P (Fin.natAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 3 +
      (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) *
        (((P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
          (a2 l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
            (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2) -
          P (Fin.castAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2)) := by
  rw [chordNumeratorY]
  simp only [map_neg, map_add, map_mul, map_pow, map_sub, evalAtPointPair_gX, evalAtPointPair_gY, evalAtPointPair_aY,
    evalAtPointPair_dd, evalAtPointPair_xnum]

theorem local_expansion_mem_ideal {l : ℂ} (Λ : Lat l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal Pol)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (hdeg : ∀ i, F.degreeOf i < D) (huJ : ∀ j, u j ∈ cS J)
    (hΓ : ∀ γ ∈ Γ, γ ∈ cS J) (hgen : Gen Λ p J Γ p1) (γ : Fin 4 → ℂ) (hγ : γ ∈ Γ)
    (z : Fin 4 → ℂ) (hz : Adm Λ p J Γ p1 z) :
    (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n →
      ExpAt Λ u (p1 + γ) (spec (Λ.psi (z - p1)) (aIteratedDerivation Λ κ (Num l J D F))) ∈
        translateExpIdeal Λ F n p J Γ p1 u γ) ∧
    (∀ b ∈ DerivativeIdeal₃ Λ F n, ExpAt Λ u (z + γ) b ∈
      Ideal.span (ExpAt Λ u (p1 + γ) '' TranslatedNumeratorDerivatives Λ F D n p J Γ p1)) := by
  have hfinR : IsOffLattices Λ (z + γ) := (hz.2.2 γ hγ).1
  have hP : ∀ i ∈ J, Λ.psi (p1 + γ) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.psi (p1 + γ) (Fin.castAdd 4 i)) (Λ.fc i) := by
    intro i hi
    rw [MinimalPrimeChain.psi_x, MinimalPrimeChain.psi_y]
    exact curve_pt Λ i _ (not_mem_of_two ((hgen.2 i hi).1 γ hγ))
  have hQ : ∀ i, Λ.psi (z - p1) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.psi (z - p1) (Fin.castAdd 4 i)) (Λ.fc i) := by
    intro i
    rw [MinimalPrimeChain.psi_x, MinimalPrimeChain.psi_y]
    exact curve_pt Λ i _ (hz.2.1 i)
  have hne : ∀ i ∈ J, Λ.psi (p1 + γ) (Fin.castAdd 4 i) ≠ Λ.psi (z - p1) (Fin.castAdd 4 i) := by
    intro i hi
    rw [MinimalPrimeChain.psi_x, MinimalPrimeChain.psi_x]
    exact (hz.2.2 γ hγ).2 i hi
  have hsum : ∀ i, (z + γ) i = (p1 + γ) i + (z - p1) i := fun i => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hRxy := fun i (hi : i ∈ J) => lat_add Λ i ((p1 + γ) i) ((z - p1) i)
    (not_mem_of_two ((hgen.2 i hi).1 γ hγ)) (hz.2.1 i) (by rw [← hsum]; exact hfinR i)
    ((hz.2.2 γ hγ).2 i hi)
  have hRx : ∀ i ∈ J, Λ.psi (z + γ) (Fin.castAdd 4 i) =
      evalAtPointPair (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (chordNumeratorX l i) *
        (evalAtPointPair (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (dd i))⁻¹ ^ 2 := by
    intro i hi
    rw [evalAtPointPair_xnum, evalAtPointPair_dd]
    simp only [MinimalPrimeChain.psi_x, MinimalPrimeChain.psi_y]
    rw [hsum, (hRxy i hi).1]
  have hRy : ∀ i ∈ J, Λ.psi (z + γ) (Fin.natAdd 4 i) =
      evalAtPointPair (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (chordNumeratorY l i) *
        (evalAtPointPair (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (dd i))⁻¹ ^ 3 := by
    intro i hi
    rw [evalAtPointPair_ynum, evalAtPointPair_dd]
    simp only [MinimalPrimeChain.psi_x, MinimalPrimeChain.psi_y]
    rw [hsum, (hRxy i hi).2]
  have hoff : ∀ i ∉ J, Λ.psi (z + γ) (Fin.castAdd 4 i) = Λ.psi (z - p1) (Fin.castAdd 4 i) ∧
      Λ.psi (z + γ) (Fin.natAdd 4 i) = Λ.psi (z - p1) (Fin.natAdd 4 i) := by
    intro i hi
    have hγi : γ i = 0 := hΓ γ hγ i hi
    have hpi : p1 i = 0 := hgen.1 i hi
    have e : (z + γ) i = (z - p1) i := by simp [hγi, hpi]
    refine ⟨?_, ?_⟩
    · rw [MinimalPrimeChain.psi_x, MinimalPrimeChain.psi_x, e]
    · rw [MinimalPrimeChain.psi_y, MinimalPrimeChain.psi_y, e]
  have hΨΦ := psi_eq_phi Λ u J huJ _ _ _ hP hQ hne hRx hRy hoff
  have hinvJ : ∀ i ∈ J, OmH Λ u (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (dd i) *
      (OmH Λ u (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (dd i))⁻¹ = 1 := fun i hi =>
    MvPowerSeries.mul_inv_cancel _ (by rw [constantCoeff_pairTaylorHom, evalAtPointPair_dd]; exact sub_ne_zero.mpr (hne i hi))
  have hnum := num_rel (l := l) (OmH Λ u (Λ.psi (p1 + γ)) (Λ.psi (z - p1))) (expHom_C _ _) J D F
    hdeg hinvJ
  rw [hΨΦ] at hnum
  have hden0 : MvPowerSeries.constantCoeff
      (OmH Λ u (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (abscissaDiffProdPow J D)) ≠ 0 := by
    rw [constantCoeff_pairTaylorHom, abscissaDiffProdPow, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [map_pow, evalAtPointPair_dd]; exact pow_ne_zero _ (sub_ne_zero.mpr (hne i hi))
  have hdinv := MvPowerSeries.mul_inv_cancel _ hden0
  have hPhiF : PhH Λ u (Λ.psi (z + γ)) (abscissaPolynomialInclusion F) =
      (OmH Λ u (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (abscissaDiffProdPow J D))⁻¹ *
        OmH Λ u (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (Num l J D F) := by
    rw [hnum]
    linear_combination (-(PhH Λ u (Λ.psi (z + γ)) (abscissaPolynomialInclusion F))) * hdinv
  have hEP : ∀ H, ExpAt Λ u (p1 + γ) (spec (Λ.psi (z - p1)) H) =
      res2 m (OmH Λ u (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) H) := fun H =>
    (restrictTwo_pairTaylorHom Λ u _ _ H).symm
  have hER : ∀ b, ExpAt Λ u (z + γ) b = res2 m (PhH Λ u (Λ.psi (z + γ)) b) := fun b =>
    (restrictTwo_pointTaylorHom Λ u _ b).symm
  have hdK : ∀ a' b', res2 m (IteratedPartialDerivative₂ a' b' (PhH Λ u (Λ.psi (z + γ)) (abscissaPolynomialInclusion F))) =
      ExpAt Λ u (z + γ) (Λ.dK ![a', b'] (abscissaPolynomialInclusion F)) := by
    intro a' b'
    have h2 := phH_dK_eq_Dk Λ u (Λ.psi (z + γ)) ![a', b'] (abscissaPolynomialInclusion F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [hER, h2]
  have hdA : ∀ a' b', res2 m (IteratedPartialDerivative₂ a' b' (OmH Λ u (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) (Num l J D F))) =
      ExpAt Λ u (p1 + γ) (spec (Λ.psi (z - p1)) (aIteratedDerivation Λ ![a', b'] (Num l J D F))) := by
    intro a' b'
    have h2 := omH_aIteratedDerivation Λ u (Λ.psi (p1 + γ)) (Λ.psi (z - p1)) ![a', b'] (Num l J D F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [hEP, h2]
  refine ⟨fun κ hκ => ?_, fun b hb => ?_⟩
  · rw [hEP, omH_aIteratedDerivation, hnum]
    refine Ideal.span_le.mpr ?_ (res2_mem _ _ _ _)
    rintro _ ⟨a', b', ha, hb, rfl⟩
    rw [hdK]
    refine Ideal.subset_span ⟨z, _, hz, ?_, rfl⟩
    unfold DerivativeIdeal₃
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨![a', b'], by simp; omega, rfl⟩)
  · unfold DerivativeIdeal₃ at hb
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hb
    have hE : ∀ c, ExpAt Λ u (z + γ) c =
        CommutingDerivationTaylor.expHom (fun j => Λ.dv (u j)) (MvPolynomial.aeval (Λ.psi (z + γ))).toRingHom c :=
      fun c => rfl
    rw [hE, map_add]
    have hy0 : CommutingDerivationTaylor.expHom (fun j => Λ.dv (u j))
        (MvPolynomial.aeval (Λ.psi (z + γ))).toRingHom y = 0 := by
      have hle : productCurveIdeal Λ ≤ RingHom.ker (CommutingDerivationTaylor.expHom (fun j => Λ.dv (u j))
          (MvPolynomial.aeval (Λ.psi (z + γ))).toRingHom) := by
        rw [productCurveIdeal, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        refine derivationTaylorSeries_eq_zero _ _ _ (fun j => directionalDerivation_curve_equation Λ (u j) i) ?_
        exact Z1b_holds l Λ (z + γ) hfinR _ (Ideal.subset_span ⟨i, rfl⟩)
      exact hle hy
    rw [hy0, zero_add]
    have hmap := Ideal.mem_map_of_mem (CommutingDerivationTaylor.expHom (fun j => Λ.dv (u j))
      (MvPolynomial.aeval (Λ.psi (z + γ))).toRingHom) hw
    rw [Ideal.map_span] at hmap
    refine Ideal.span_le.mpr ?_ hmap
    rintro _ ⟨s, ⟨κ, hκ, rfl⟩, rfl⟩
    rw [← hE, hER, phH_dK_eq_Dk, hPhiF]
    refine Ideal.span_le.mpr ?_ (res2_mem _ _ _ _)
    rintro _ ⟨a', b', ha, hb', rfl⟩
    rw [hdA]
    refine Ideal.subset_span ⟨_, ⟨![a', b'], z, by simp; omega, hz, rfl⟩, rfl⟩

end

end IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

namespace IsogenyEstimate.TranscendenceArgument

theorem Z3b_holds : IsogenyEstimate.TranscendenceArgument.Z.Z3b := by
  intro _ l Λ F D n p J Γ p1 m u hdeg huJ hΓ hgen γ hγ
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨κ, z, hκ, hz, rfl⟩, rfl⟩
    exact (DerivationWordRestriction.local_expansion_mem_ideal Λ F D n p J Γ p1 u hdeg huJ hΓ hgen γ hγ z hz).1 κ hκ
  · rw [IsogenyEstimate.TranscendenceArgument.Z.translateExpIdeal, Ideal.span_le]
    rintro _ ⟨z, b, hz, hb, rfl⟩
    exact (DerivationWordRestriction.local_expansion_mem_ideal Λ F D n p J Γ p1 u hdeg huJ hΓ hgen γ hγ z hz).2 b hb

end IsogenyEstimate.TranscendenceArgument
