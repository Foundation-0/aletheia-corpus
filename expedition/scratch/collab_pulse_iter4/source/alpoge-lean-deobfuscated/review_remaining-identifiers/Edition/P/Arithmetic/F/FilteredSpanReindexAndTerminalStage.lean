/- Reading edition
Bound the rescaling correction in the Witt filtration. Reindex the weighted spans, then
combine their monotonicity with stage factor estimates to bound the terminal coefficients.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittInverseWeightClearingCondition
import P.Vojta.P.ProductBoundForGrowthIterates
import P.Arithmetic.W.WittStageCoefficientBoundReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

section Truncated
variable {R : Type} [CommRing R]

private structure SubringClosed (P : R → Prop) : Prop where
  one : P 1
  add : ∀ a b, P a → P b → P (a + b)
  neg : ∀ a, P a → P (-a)
  mul : ∀ a b, P a → P b → P (a * b)

variable {P : R → Prop} {h : R}

private lemma SubringClosed.zero_mem3 (hP : SubringClosed P) : P 0 := by
  simpa using hP.add 1 (-1) hP.one (hP.neg 1 hP.one)

private lemma SubringClosed.sub2 (hP : SubringClosed P) {a b : R} (ha : P a) (hb : P b) : P (a - b) := by
  rw [sub_eq_add_neg]
  exact hP.add _ _ ha (hP.neg _ hb)

private lemma SubringClosed.intCast_mem2 (hP : SubringClosed P) (z : ℤ) : P (z : R) := by
  refine Int.induction_on z ?_ ?_ ?_
  · rw [Int.cast_zero]
    exact hP.zero_mem3
  · intro i hi
    rw [Int.cast_add, Int.cast_one]
    exact hP.add _ _ hi hP.one
  · intro i hi
    rw [Int.cast_sub, Int.cast_one]
    exact hP.sub2 hi hP.one

private lemma SubringClosed.pow (hP : SubringClosed P) {a : R} (ha : P a) : ∀ k : ℕ, P (a ^ k)
  | 0 => by
    rw [pow_zero]
    exact hP.one
  | k + 1 => by
    rw [pow_succ]
    exact hP.mul _ _ (hP.pow ha k) ha

private lemma SubringClosed.pow_linear_expansion (hP : SubringClosed P) (hh : P h) (a : ℤ) {q : R} (hq : P q) :
    ∀ k : ℕ, ∃ q', P q' ∧
      (1 + (a : R) * h + h ^ 2 * q) ^ k = 1 + (((k : ℤ) * a : ℤ) : R) * h + h ^ 2 * q'
  | 0 => ⟨0, hP.zero_mem3, by simp⟩
  | k + 1 => by
    obtain ⟨q', hq', e⟩ := hP.pow_linear_expansion hh a hq k
    have hx : P (1 + (a : R) * h + h ^ 2 * q) :=
      hP.add _ _ (hP.add _ _ hP.one (hP.mul _ _ (hP.intCast_mem2 a) hh)) (hP.mul _ _ (hP.pow hh 2) hq)
    refine ⟨q + (((k : ℤ) * a ^ 2 : ℤ) : R) + (((k : ℤ) * a : ℤ) : R) * h * q +
      q' * (1 + (a : R) * h + h ^ 2 * q), ?_, ?_⟩
    · exact hP.add _ _ (hP.add _ _ (hP.add _ _ hq (hP.intCast_mem2 _))
        (hP.mul _ _ (hP.mul _ _ (hP.intCast_mem2 _) hh) hq)) (hP.mul _ _ hq' hx)
    · rw [pow_succ, e]
      push_cast
      ring

private lemma SubringClosed.geometric_sum_linear_expansion (hP : SubringClosed P) (hh : P h) :
    ∀ k : ℕ, ∃ g, P g ∧ ∑ i ∈ Finset.range (k + 2), (-h) ^ i = 1 + ((-1 : ℤ) : R) * h + h ^ 2 * g
  | 0 => ⟨0, hP.zero_mem3, by simp [Finset.sum_range_succ]⟩
  | k + 1 => by
    obtain ⟨g, hg, e⟩ := hP.geometric_sum_linear_expansion hh k
    refine ⟨g + (-h) ^ k, hP.add _ _ hg (hP.pow (hP.neg _ hh) k), ?_⟩
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_range_succ, e]
    ring

private lemma SubringClosed.truncated_inverse_power_expansion (hP : SubringClosed P) (hh : P h) (e : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c, P c ∧ (1 + h) ^ (-e).toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ e.toNat =
      1 - (e : R) * h + h ^ 2 * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨g, hg, hgEq⟩ := hP.geometric_sum_linear_expansion hh k
  rw [hgEq]
  rcases le_or_gt 0 e with he | he
  · rw [Int.toNat_eq_zero.2 (by omega), pow_zero, one_mul]
    obtain ⟨q, hq, eq⟩ := hP.pow_linear_expansion hh (-1) hg e.toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show ((e.toNat : ℤ) * -1 : ℤ) = -e by rw [Int.toNat_of_nonneg he]; ring]
    push_cast
    ring
  · rw [Int.toNat_eq_zero.2 he.le, pow_zero, mul_one,
      show (1 + h) = 1 + ((1 : ℤ) : R) * h + h ^ 2 * 0 by push_cast; ring]
    obtain ⟨q, hq, eq⟩ := hP.pow_linear_expansion hh 1 hP.zero_mem3 (-e).toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show (((-e).toNat : ℤ) * 1 : ℤ) = -e by rw [Int.toNat_of_nonneg (by omega)]; ring]
    push_cast
    ring

end Truncated

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def weightedCoeffBound (Φ : ℤ → Submodule K S) (ω : (CoordIndex fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

variable {Φ : ℤ → Submodule K S} {ω : (CoordIndex fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)}

private lemma weighted_coeff_bound_zero (γ : ℤ) : weightedCoeffBound (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma weightedCoeffBound.mono (hΦ : Monotone Φ) (ha : weightedCoeffBound Φ ω γ a) (h : γ' ≤ γ) :
    weightedCoeffBound Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma witt_variable_coeff_of_lt {o : κ} {j : ℕ} (hj : j < m + 1) :
    (wittVariables p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : CoordIndex fun _ : κ => m + 1) := by
  simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma weighted_coeff_bound_variable (hBase4 : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : weightedCoeffBound Φ ω γ (wittVariables p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [witt_variable_coeff_of_lt hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : CoordIndex fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using hBase4
  · exact zero_mem _

private lemma weighted_coeff_bound_map_const {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    weightedCoeffBound Φ ω γ (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

private lemma weighted_coeff_bound_subring_closed (hΦ : Monotone Φ) (hBase4 : (1 : S) ∈ Φ 0)
    (hAddRelation : ∀ γ (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), weightedCoeffBound Φ ω γ a → weightedCoeffBound Φ ω γ b →
      weightedCoeffBound Φ ω γ (a + b) ∧ weightedCoeffBound Φ ω γ (-a))
    (hmul : ∀ γ γ' (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), weightedCoeffBound Φ ω γ a →
      weightedCoeffBound Φ ω γ' b → weightedCoeffBound Φ ω (γ + γ') (a * b)) :
    SubringClosed (weightedCoeffBound (p := p) Φ ω 0) where
  one := by
    have h := weighted_coeff_bound_map_const (p := p) (Φ := Φ) (ω := ω) (γ := 0) (s := 1) fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using hBase4
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    rwa [map_one] at h
  add := fun a b ha hb => (hAddRelation 0 a b ha hb).1
  neg := fun a ha => (hAddRelation 0 a a ha ha).2
  mul := fun a b ha hb => by
    have h := hmul 0 0 a b ha hb
    rwa [add_zero] at h

omit [Fact p.Prime] in
private lemma index_eq_weight {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : WittMultiIndex fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : CoordIndex (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hWitness : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

end Graded

section WittSetup2
variable (p : ℕ) [Fact p.Prime] (m δ : ℕ) (K S : Type) [Field K] [CommRing S] [Algebra K S]

private def scaledFiltration (u : WittVector p S) (a : ℤ) : Submodule K S :=
  if a < 0 then ⊥ else
    (evalSpace p K (m + 1) (fun _ : Unit => u) ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
      (LinearMap.mulLeft K (u.coeff 0 ^ (δ * a.toNat)))

end WittSetup2

theorem pole_filtered_coefficient_estimate : RescalingCorrectionBoundReduction := by
  intro hBase hSub hInv p _ m Γ δ n K S ι _ _ _ _ e u u₁ J I hΓ hδ hn hu
  classical
  intro M
  obtain ⟨hmono, hBase4, hFiltSpec, hgen, -⟩ := hBase p K (m + 1) Unit S (fun _ => u)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hPowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hCoeffMem : u.coeff 0 ∈ evalSpace p K (m + 1) (fun _ : Unit => u) (1 / (p : ℝ) ^ m) := by
    refine hmono (le_of_eq ?_) (hgen () 0 (Nat.succ_pos m))
    rw [div_eq_div_iff (ne_of_gt (pow_pos hp _)) (ne_of_gt hPowPos)]
    push_cast
    ring
  have hCoeffPowMem : ∀ k : ℕ, u.coeff 0 ^ (δ * k) ∈
      evalSpace p K (m + 1) (fun _ : Unit => u) ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [zero_mul, pow_zero]
      exact hmono (by positivity) hBase4
    · rw [one_mul]
      induction k with
      | zero => simpa using hBase4
      | succ k ih =>
        rw [pow_succ]
        refine hmono (le_of_eq ?_) (hFiltSpec _ _ _ _ ih hCoeffMem)
        push_cast
        ring
  let Φ := scaledFiltration p m δ K S u
  have hΦ : Monotone Φ := by
    intro a b hab
    simp only [Φ, scaledFiltration]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · intro s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hs ⊢
      have hle : a.toNat ≤ b.toNat := Int.toNat_le_toNat hab
      have he : δ * b.toNat = δ * (b.toNat - a.toNat) + δ * a.toNat := by
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [he, pow_add, mul_assoc]
      refine hmono (le_of_eq ?_) (hFiltSpec _ _ _ _ (hCoeffPowMem _) hs)
      rw [Nat.cast_sub hle]
      ring
  have hOneMem : (1 : S) ∈ Φ 0 := by
    simp only [Φ, scaledFiltration, lt_irrefl, ↓reduceIte, Submodule.mem_comap, LinearMap.mulLeft_apply]
    simpa using hBase4
  have hMulLe : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    simp only [Φ, scaledFiltration] at hy hz ⊢
    split_ifs at hy with ha
    · rw [(Submodule.mem_bot K).1 hy, zero_mul]
      exact zero_mem _
    split_ifs at hz with hb
    · rw [(Submodule.mem_bot K).1 hz, mul_zero]
      exact zero_mem _
    rw [if_neg (by omega)]
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hy hz ⊢
    have he : δ * (a + b).toNat = δ * a.toNat + δ * b.toNat := by
      rw [Int.toNat_add (by omega) (by omega), mul_add]
    rw [he, pow_add]
    have h := hFiltSpec _ _ _ _ hy hz
    rw [show u.coeff 0 ^ (δ * a.toNat) * u.coeff 0 ^ (δ * b.toNat) * (y * z) =
      u.coeff 0 ^ (δ * a.toNat) * y * (u.coeff 0 ^ (δ * b.toNat) * z) by ring]
    refine hmono (le_of_eq ?_) h
    rw [Int.toNat_add (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨hAddRelation, hFiltProp, hsub⟩ := hSub p m K S (Option ι) Φ
    (fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) hΦ hOneMem hMulLe
  have hP := weighted_coeff_bound_subring_closed (p := p) hΦ hOneMem hAddRelation hFiltProp
  have hY : ∀ o, weightedCoeffBound (p := p) Φ (fun v : CoordIndex (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (wittVariables p (fun _ : Option ι => m + 1) S o) :=
    fun o => weighted_coeff_bound_variable hOneMem (fun _ => rfl) o
  set h : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1) := (δ : WittVector p _) *
    WittVector.map (C : S →+* CoordPolynomial S fun _ : Option ι => m + 1) u₁ *
      wittVariables p (fun _ : Option ι => m + 1) S none with hHDef2
  have hh : weightedCoeffBound (p := p) Φ (fun v : CoordIndex (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) ((Γ : ℤ) - 1) h := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [hHDef2, Nat.cast_zero, zero_mul, zero_mul]
      exact weighted_coeff_bound_zero _
    · rw [hHDef2, Nat.cast_one, one_mul]
      have hu₁ : weightedCoeffBound (p := p) Φ (fun v : CoordIndex (fun _ : Option ι => m + 1) =>
          (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) (-1)
          (WittVector.map (C : S →+* CoordPolynomial S fun _ : Option ι => m + 1) u₁) :=
        weighted_coeff_bound_map_const fun j hj => by
          have hcast : (-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ)))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
            push_cast
            ring
          simp only [Φ]
          rw [hcast]
          unfold scaledFiltration
          rw [if_neg (Int.natCast_nonneg _).not_gt, Submodule.mem_comap, LinearMap.mulLeft_apply,
            Int.toNat_natCast, one_mul]
          exact hInv p m K S u u₁ hu j hj
      exact weightedCoeffBound.mono hΦ (hFiltProp _ _ _ _ hu₁ (hY none)) (by linarith)
  have hMono := hh.mono hΦ (by omega : (0 : ℤ) ≤ (Γ : ℤ) - 1)
  have hη : ∀ o, weightedCoeffBound (p := p) Φ (fun v : CoordIndex (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (rescalingCorrectionFamily p m u₁ e δ n o) := by
    intro o
    cases o with
    | none => exact hY none
    | some l =>
      obtain ⟨c, hc, hW⟩ := hP.truncated_inverse_power_expansion hMono (e l) hn
      have hFormula : rescalingCorrectionFamily p m u₁ e δ n (some l) =
          (1 + wittVariables p (fun _ : Option ι => m + 1) S (some l) +
            ((e l : ℤ) : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1)) * h) *
            truncatedOneAddZPow p h (-e l) n - 1 := rfl
      rw [hFormula, truncatedOneAddZPow, neg_neg, hW]
      set E : WittVector p (CoordPolynomial S fun _ : Option ι => m + 1) := Int.cast (e l) with hE
      have hPe := hP.intCast_mem2 (e l)
      rw [← hE] at hPe
      rw [show (1 + wittVariables p (fun _ : Option ι => m + 1) S (some l) + E * h) *
          (1 - E * h + h ^ 2 * c) - 1 =
        wittVariables p (fun _ : Option ι => m + 1) S (some l) * (1 - E * h + h ^ 2 * c) +
          h * h * (c - E * E + E * h * c) by ring]
      have hT := hP.add _ _ (hP.sub2 hP.one (hP.mul _ _ hPe hMono)) (hP.mul _ _ (hP.pow hMono 2) hc)
      have hc' := hP.add _ _ (hP.sub2 hc (hP.mul _ _ hPe hPe)) (hP.mul _ _ (hP.mul _ _ hPe hMono) hc)
      have h1 := hFiltProp _ _ _ _ (hY (some l)) hT
      have h2 := hFiltProp _ _ _ _ (hFiltProp _ _ _ _ hh hh) hc'
      exact (hAddRelation _ _ _ (weightedCoeffBound.mono hΦ h1 (by linarith)) (weightedCoeffBound.mono hΦ h2 (by linarith))).1
  have hWitness := hsub (Option ι) (fun _ => (Γ : ℤ)) (rescalingCorrectionFamily p m u₁ e δ n) hη J I
  have hv' : M ∈ Φ ((index p m Γ I : ℤ) - index p m Γ J) := by
    rw [index_eq_weight (by omega) I, index_eq_weight (by omega) J]
    exact hWitness
  have hnz : M ≠ 0 → 0 ≤ (index p m Γ I : ℤ) - index p m Γ J := by
    intro hM
    simp only [Φ, scaledFiltration] at hv'
    split_ifs at hv' with hneg
    · exact absurd ((Submodule.mem_bot K).1 hv') hM
    · omega
  refine ⟨fun hM => by have := hnz hM; omega, fun a ha => ?_⟩
  by_cases hM : M = 0
  · rw [hM, mul_zero]
    exact zero_mem _
  have h0 := hnz hM
  have hle := hΦ (show (index p m Γ I : ℤ) - index p m Γ J ≤ (a : ℤ) by omega) hv'
  simp only [Φ, scaledFiltration] at hle
  rw [if_neg (by omega), Submodule.mem_comap, LinearMap.mulLeft_apply, Int.toNat_natCast] at hle
  exact hle

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2.FilteredSpanReindexMono
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.FixedDegree2

variable {p : ℕ} [Fact p.Prime]

def reindexWittCoord3 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : CoordIndex fun _ : κ' => n) : CoordIndex fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem indexWeight_mapDomain_reindex {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : WittMultiIndex fun _ : κ' => n) :
    indexWeight p (1 : κ → ℝ) (Finsupp.mapDomain (reindexWittCoord3 n f) a) = indexWeight p 1 a := by
  unfold indexWeight
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h :=
      fun (i : CoordIndex fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * coordWeight p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem rename_mem_weight_at_most_of_le {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : CoordPolynomial R fun _ : κ' => n} (hP : P ∈ weightAtMost p (fun _ : κ' => n) R 1 γ) :
    rename (reindexWittCoord3 n f) P ∈ weightAtMost p (fun _ : κ => n) R 1 γ' := by
  rw [mem_weightAtMost_iff] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [indexWeight_mapDomain_reindex]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem rename_mem_weight_at_least4 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ}
    {P : CoordPolynomial R fun _ : κ' => n}
    (hP : P ∈ weightAtLeast p (fun _ : κ' => n) R 1 γ) :
        rename (reindexWittCoord3 n f) P ∈ weightAtLeast p (fun _ : κ => n) R 1 γ := by
  rw [mem_weightAtLeast_iff] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [indexWeight_mapDomain_reindex]
  exact hP u (mem_support_iff.2 hu)

end FilteredSpanReindexMono

open MvPolynomial

theorem filtered_span_reindex_mono : FilteredSpanReindexMono := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (FilteredSpanReindexMono.reindexWittCoord3 n e) P,
    ⟨FilteredSpanReindexMono.rename_mem_weight_at_least4 e hP.1, FilteredSpanReindexMono.rename_mem_weight_at_most_of_le e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace TerminalStageBoundReduction

theorem weighted_span_bound_mono7 (additionLawsExistIff : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c' a := fun j hj =>
  (additionLawsExistIff p K n η S w).1 (by gcongr) (ha j hj)

theorem stage_factor_weighted_span_bound (additionLawsExistIff : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type}
    (P : Wiring s r φ)
    (z : SystemData2 s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, WittWeightBound p K n w g (z.ν l a))
    (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : WittWeightBound p K n w g (P.eventual_base_mem z j l a) := by
  have hint := (additionLawsExistIff p K n η S w).2.2.2.2.1
  have h0 : WittWeightBound p K n w g (0 : WittVector p S) :=
    weighted_span_bound_mono7 additionLawsExistIff (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : WittWeightBound p K n w g (1 : WittVector p S) :=
    weighted_span_bound_mono7 additionLawsExistIff (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold Wiring.eventual_base_mem
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end TerminalStageBoundReduction

theorem terminal_stage_bound_reduction : TerminalStageBoundReduction := by
  intro additionLawsExistIff normal hNormalAux weight hWeightAux p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w
      𝔅 I hC hΓ hk
    hSetAux hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x
      (P.auxiliary z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ hSetAux hI ?_
  · have hrel : positiveFilteredSpan p K (m + 1) k (fun i : Fin r × Option A =>
        i.2.elim (evalWittPolynomial p K z.x (ρ i.1))
          fun a => ∑ l, evalWittPolynomial p K z.x (pderiv l (ρ i.1)) * P.auxiliary z s l a) ≤
              differenceEquationSpan p m k ρ z := by
      have h := hWeightAux p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (differenceChartEquations (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold differenceEquationSpan
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [differenceChartEquations, evalWittPolynomial, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, differenceChartEquations, Wiring.auxiliary, Wiring.eventual_base_mem,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, slotDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.modelData4.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact hNormalAux p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.thetaCompat
  · intro l
    have hx : WittWeightBound p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨TerminalStageBoundReduction.weighted_span_bound_mono7 additionLawsExistIff hle hx, fun a => ?_⟩
    have h := (additionLawsExistIff p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (TerminalStageBoundReduction.stage_factor_weighted_span_bound additionLawsExistIff P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show WittWeightBound p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.eventual_base_mem z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.terminalReduction
    exact ⟨TerminalStageBoundReduction.weighted_span_bound_mono7 additionLawsExistIff hle h1, a', ha', TerminalStageBoundReduction.weighted_span_bound_mono7 additionLawsExistIff hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.cut_parameter_bounds.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end ArithmeticCore.FixedDegree2

end
