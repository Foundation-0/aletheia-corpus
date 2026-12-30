import AbcConjecture.NumberFields.AlgebraAtPrime.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality
open AbcFoundations.WittJets.WittPolynomials.PowerLocus (vmap ev_uni_comp map_rename_uni rename_dLe deg_mapDomain)

section general
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {dep' : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem ev_comp_rename (φ : κ → ι) (h : ∀ k, dep' k = dep (φ k)) (z : Pt p ι S) :
    ev K dep' (fun k => z (φ k)) = (ev K dep z).comp (rename (vmap φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_X, ev_X]
  rfl

theorem rename_dGe (φ : κ → ι) (h : ∀ k, dep' k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : O K dep'}
    (hQ : Q ∈ weightedDegreeGE p dep' K (fun k => ω (φ k)) γ) : rename (vmap φ h) Q ∈ weightedDegreeGE p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ deg p ω _
  rw [deg_mapDomain]
  exact hQ (mem_support_iff.2 hb)

end general

section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

theorem eq_rename :
    copyMap p K d r m i = rename (vmap (fun y : FieldLetter r => (y, i)) (dep' := depOne r m) (dep := depEmb d r m) fun _ => rfl) :=
  ev_uni_comp (p := p) _

theorem map_copyMap_uni (y : FieldLetter r) :
    WittVector.map (copyMap p K d r m i).toRingHom (uni p (depOne r m) K y) = uni p (depEmb d r m) K (y, i) := by
  rw [eq_rename]
  exact map_rename_uni _ y

theorem map_copyMap_relPointOne :
    Pt.map (copyMap p K d r m i : O K (depOne r m) →+* O K (depEmb d r m)) (relPointOne p K r m) = fun j => relPointConj p K d r m (j, i) := by
  funext j
  simp only [Pt.map, relPointOne, relPointConj]
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact map_copyMap_uni p K d r m i y

theorem map_copyMap_relIdealOne_le (k : ℕ) : (relIdealOne p K r m k).map (copyMap p K d r m i).toLinearMap ≤ relIdealConj p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (vmap (fun j : Fin 7 => (j, i))
    (dep' := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_dGe (ω := 1) _ _ hA'.1, rename_dLe (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [map_ev, map_copyMap_relPointOne, ev_comp_rename (dep' := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (relPointConj p K d r m),
    AlgHom.comp_apply]

theorem rename_bar (f : MvPolynomial (FieldLetter r) K) :
    copyMap p K d r m i (bar p (depOne r m) K f) = bar p (depEmb d r m) K (rename (fun y => (y, i)) f) := by
  have key : (copyMap p K d r m i).comp (bar p (depOne r m) K) = (bar p (depEmb d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, bar, bar, aeval_X, aeval_X, map_pow,
      ← map_copyMap_uni p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem copyMap_mem_weightedDegreeLE (τ : FieldLetter r → ℝ) (x : ℝ) (Q : O K (depOne r m)) (hQ : Q ∈ weightedDegreeLE p (depOne r m) K τ x) :
    copyMap p K d r m i Q ∈ weightedDegreeLE p (depEmb d r m) K (fun y => τ y.1) x := by
  rw [eq_rename]
  exact rename_dLe (ω := fun y : FieldLetter r × Fin d => τ y.1) _ hQ

end copy

theorem copyMapFacts : CopyMapFacts := fun p _ d r m k i =>
  ⟨map_copyMap_relIdealOne_le p _ d r m i k, rename_bar p _ d r m i, fun τ x Q hQ => copyMap_mem_weightedDegreeLE p _ d r m i τ x Q hQ⟩

end AbcNumberFields.A
