module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements
public import AbcConjecture.Preliminaries.WittJets.MassCount

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux
open scoped ENNReal

theorem weight_jetWeight_equivFunOnFinite_symm (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (wW p) (Finsupp.equivFunOnFinite.symm a) = p * WittJetsTheory.Mon.wt (WittJetsTheory.jetSigmaWeight p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • wW p v) (fun _ => zero_smul ℕ _), WittJetsTheory.Mon.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, wW, WittJetsTheory.jetSigmaWeight, pow_succ]
  ring

theorem weight_coordWeight_equivFunOnFinite_symm (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (wD p i) (Finsupp.equivFunOnFinite.symm a) = p * WittJetsTheory.Mon.wt (WittJetsTheory.jetTowerWeight p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • wD p i v) (fun _ => zero_smul ℕ _), WittJetsTheory.Mon.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, wD, WittJetsTheory.jetTowerWeight]
  split_ifs <;> ring

theorem jetMass_eq_mass (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    jetMass p (m := m + 1) x A =
      WittJetsTheory.mass (n := s) (m := m) (x ^ p) (WittJetsTheory.jetSigmaWeight p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold jetMass WittJetsTheory.mass
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, weight_jetWeight_equivFunOnFinite_symm, pow_mul]
  · simp only [h, ↓reduceIte]

theorem two_pow_mul_jetMass_tail_le (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * jetMass p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (wD p i) b) ≤
      2 * 2 ^ h * jetMass p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [jetMass_eq_mass, jetMass_eq_mass, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WittJetsTheory.mass ((z ^ p) ^ 2) (WittJetsTheory.jetSigmaWeight p)
        (fun a => K < Finsupp.weight (wD p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WittJetsTheory.mass ((z ^ p) ^ 2) (WittJetsTheory.jetSigmaWeight p) (fun a => 2 * u * p ^ m < a.wt (WittJetsTheory.jetTowerWeight p i)) := by
        gcongr
        refine WittJetsTheory.Count.mass_mono _ _ fun a ha => ?_
        rw [weight_coordWeight_equivFunOnFinite_symm] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WittJetsTheory.mass_up hp hz' hh i

theorem two_pow_half_mul_jetMass_upper_le (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * jetMass p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (wD p i) b) ≤
      4 * jetMass p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with hzdef
  have hz2 : z ^ 2 = x := by
    rw [hzdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := two_pow_mul_jetMass_tail_le p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := jetMass p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (wD p i) b)
  set Z := jetMass p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hne : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right hne hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end AbcNumberFields.SharpDiscriminant.Aux

theorem AbcNumberFields.SharpDiscriminant.Aux.massTailUpper : ∀ (p : ℕ) [Fact p.Prime], AbcNumberFields.SharpDiscriminant.Aux.MassTailUpper p := by
  intro p _ s l x _ _ _ hx i y
  refine AbcNumberFields.SharpDiscriminant.Aux.two_pow_half_mul_jetMass_upper_le p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
