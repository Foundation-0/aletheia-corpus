module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.WittTaylor
open MvPolynomial WittJetsTheory

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def below (u : Var dep) : Set (Var dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def carry (u : Var dep) : O (O K dep) dep := cop p dep K (X u) - C (X u) - X u

theorem X_mem_supported' {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin ⟨t, ht, rfl⟩

theorem carry_mem_subring (u : Var dep) (A : Subring (O (O K dep) dep))
    (hw : ∀ t ∈ below u, C (X t) ∈ A) (he : ∀ t ∈ below u, X t ∈ A) : carry p K u ∈ A := by
  have h := carry_mem (a := WittVector.map (C : O K dep →+* O (O K dep) dep) (uni p dep K u.1.1))
    (b := uni p dep (O K dep) u.1.1) A u.1.2 (fun i hi => ?_) (fun i hi => ?_)
  · rwa [WittVector.map_coeff, uni_coeff, uni_coeff, ← cop_X] at h
  · rw [WittVector.map_coeff, uni_coeff_mkVar (hi.trans u.2)]
    exact hw _ ⟨rfl, hi⟩
  · rw [uni_coeff_mkVar (hi.trans u.2)]
    exact he _ ⟨rfl, hi⟩

theorem coeff_single_carry {u v : Var dep} (hv : v ∉ below u) :
    (carry p K u).coeff (Finsupp.single v 1) = 0 := by
  have h : carry p K u ∈ supported (O K dep) (below u) :=
    carry_mem_subring u (supported (O K dep) (below u)).toSubring
      (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => X_mem_supported' ht
  by_contra h0
  exact hv (mem_supported.1 h ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem coeff_carry_mem (u : Var dep) (I : Mon dep) : (carry p K u).coeff I ∈ supported K (below u) := by
  obtain ⟨G, hG⟩ := carry_mem_subring (p := p) u
    (MvPolynomial.map (σ := Var dep) (supported K (below u)).toSubring.subtype).range
    (fun t ht => ⟨C ⟨X t, X_mem_supported' ht⟩, map_C _ _⟩) fun t _ => ⟨X t, map_X _ _⟩
  rw [← hG, coeff_map]
  exact (G.coeff I).2

theorem coeff_single_cop_X [DecidableEq ι] (u v : Var dep) :
    (cop p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (carry p K u).coeff (Finsupp.single v 1) := by
  have h0 : (0 : Mon dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [carry, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C, ite_eq_right h0, coeff_X]
  simp only [Finsupp.single_left_inj one_ne_zero]
  ring

end AbcFoundations.WittJets.WittPolynomials.WittTaylor
