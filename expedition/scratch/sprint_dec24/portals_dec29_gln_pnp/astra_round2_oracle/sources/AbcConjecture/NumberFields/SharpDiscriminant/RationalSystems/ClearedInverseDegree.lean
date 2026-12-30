module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RetractionStatements
public import AbcConjecture.Preliminaries.WittJets.Carry

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Core

def degreeFil (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    WittJetsTheory.Fil (Jet K n ι) where
  F x := (weightedDegreeLE p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : Jet K n ι) ∈ weightedDegreeLE p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weightedDegreeLE p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact dLe_mul ha hb

theorem invClear_isobaric {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : WittJetsTheory.ComponentsInFiltration Φ 1 m D) : WittJetsTheory.ComponentsInFiltration Φ ((n : ℤ) - 1) m (invClear n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittJetsTheory.ComponentsInFiltration Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittJetsTheory.ComponentsInFiltration.teich h0
  have hs : WittJetsTheory.ComponentsInFiltration Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.neg
  have hneg : WittJetsTheory.ComponentsInFiltration Φ 0 m (-1 : WittVector p S) := (WittJetsTheory.ComponentsInFiltration.one (Φ := Φ) (m := m)).neg
  refine WittJetsTheory.ComponentsInFiltration.sum fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).of_eq (by omega)

theorem invClearDegree : InvClearDegree := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have hDI : WittJetsTheory.ComponentsInFiltration (degreeFil p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ weightedDegreeLE p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := invClear_isobaric n hDI
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (invClear n D).coeff j ∈
      weightedDegreeLE p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.neg j (by omega)
    change (-invClear n D).coeff j ∈
      weightedDegreeLE p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end AbcNumberFields.SharpDiscriminant.RationalSystems
