module
public import AbcConjecture.NumberFields.IntegralCoordinates.ChangeOfTowers

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
namespace NullZeroOfWittLinearAux

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_congr {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : Pt p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2

theorem comp_ev {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : Pt p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl

theorem changeTowers_mem (hDeg : ChangeTowersIsobaric) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : O K (fun _ : κ × Fin d => n)}
    (hP : P ∈ weightedDegreeGE p (fun _ : κ × Fin d => n) K 1 1 ⊓ weightedDegreeLE p (fun _ : κ × Fin d => n) K 1 k) :
    changeTowers p K κ d n e P ∈ weightedDegreeGE p (fun _ : κ × Fin d => n) K 1 1 ⊓ weightedDegreeLE p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [weightedDegreeGE, mem_restrictSupport_iff] at h1
  rw [weightedDegreeLE, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : changeTowers p K κ d n e (monomial a 1) ∈
      dEq p (fun _ : κ × Fin d => n) K 1 (deg p (1 : κ × Fin d → ℝ) a) :=
    hDeg p K κ d n e (fun _ => 1) a
  rw [dEq, mem_restrictSupport_iff] at hd
  have ha1 : 1 ≤ deg p (1 : κ × Fin d → ℝ) a := h1 ha
  have ha2 : deg p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, weightedDegreeGE, weightedDegreeLE, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : deg p (1 : κ × Fin d → ℝ) b = deg p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ deg p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact ha1
  · have hb' : deg p (1 : κ × Fin d → ℝ) b = deg p (1 : κ × Fin d → ℝ) a := hd hb
    show deg p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact ha2

end NullZeroOfWittLinearAux

open NullZeroOfWittLinearAux in
theorem null_zero_of_witt_linear (hDeg : ChangeTowersIsobaric) (hEv : ChangeTowersEval) : NullZeroOfWittLinear := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨changeTowers p K κ d n e P, NullZeroOfWittLinearAux.changeTowers_mem hDeg κ d n k e hP, ?_⟩
  have h1 := hEv p K κ d n e (O K (fun _ : ν => n)) r'
  have h2 := NullZeroOfWittLinearAux.comp_ev (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (changeTowers p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (changeTowers p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply NullZeroOfWittLinearAux.ev_congr
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl

end AbcNumberFields
