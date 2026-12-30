module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Defs

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.WittTaylor
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def mkVar (l : ι) (i : ℕ) (h : i < dep l) : Var dep := ⟨(l, i), h⟩

theorem var_ext {u v : Var dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem uni_coeff_mkVar {l : ι} {i : ℕ} (h : i < dep l) : (uni p dep K l).coeff i = X (mkVar l i h) := by
  simp only [uni, WittVector.coeff_mk, h, dite_true]
  rfl

theorem uni_coeff (v : Var dep) : (uni p dep K v.1.1).coeff v.1.2 = X v :=
  uni_coeff_mkVar v.2

variable [Fact p.Prime]

theorem cop_X (v : Var dep) :
    cop p dep K (X v) =
      (WittVector.map (C : O K dep →+* O (O K dep) dep) (uni p dep K v.1.1) +
        uni p dep (O K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_eq_iff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

end AbcFoundations.WittJets.WittPolynomials.WittTaylor
