module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialClass
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.Expansion

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def emb : O K (constDepth 2 (m + 1)) →ₐ[K] O K (sevenTowerDepth (m + 1)) :=
  ev K _ ![uni p (sevenTowerDepth (m + 1)) K 0, uni p (sevenTowerDepth (m + 1)) K 1]

def onSig (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (O K (sevenTowerDepth (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, indGt _ K (auxiliaryPoint p K (sig v e z)) (towerIndicator one) θ

def onDiag (v : Fin 3) (θ : ℝ) : Submodule K (O K (sevenTowerDepth (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, indGt _ K (auxiliaryPoint p K (sigmaLocusPoint v z)) (towerIndicator Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem emb_eq : emb p K m = ev K _ fun k => uni p (sevenTowerDepth (m + 1)) K (PowerLocus.ab k) := by
  rw [emb]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem emb_dLe {ω : Fin 7 → ℝ} {γ : ℝ} {P : O K (constDepth 2 (m + 1))} (h : P ∈ weightedDegreeLE p _ K ![ω 0, ω 1] γ) :
    emb p K m P ∈ weightedDegreeLE p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (PowerLocus.ab k) := by funext k; fin_cases k <;> rfl
  rw [emb_eq, PowerLocus.ev_uni_comp (PowerLocus.dep_ab (m + 1))]
  exact PowerLocus.rename_dLe _ (hω ▸ h)

theorem mul_mem_onSig_sup [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : O K (constDepth 2 (m + 1))}
    {R : O K (sevenTowerDepth (m + 1))} (hP : P ∈ valGe p K m v e g₀) (hδ : P ∈ weightedDegreeLE p _ K 1 δ) (hR : R ∈ weightedDegreeLE p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    emb p K m P * R ∈ (onSig p K m v e θ ⊓ PolynomialsDegreeLT p _ K N) ⊔ (weightedDegreeGT p _ K (towerIndicator {6}) g ⊓ PolynomialsDegreeLT p _ K N) := by
  rw [emb_eq, PowerLocus.taylor_genericPoint v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have hdeg := PowerLocus.dLt_of_dLe (dLe_mul (PowerLocus.term_dLe v e hδ I) hR) hN
  by_cases hI : θ < deg p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hdeg⟩
    rw [mul_comm (PowerLocus.renameIntoSevenTower K m v _), mul_assoc]
    exact indGt_mul (PowerLocus.zero_le_towerIndicator _) (PowerLocus.eta_pow_indGt v e z hI) _
  ·
    obtain ⟨B, hB⟩ := PowerLocus.dvd_of_ordGe v (mem_valGe.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * deg p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * deg p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * deg p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at hdeg ⊢
    exact PowerLocus.split v e hk hdeg

end AbcFoundations.WittJets.WittPolynomials
