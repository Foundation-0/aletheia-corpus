import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

abbrev depOne (r m : ℕ) : FieldLetter r → ℕ := fun _ => m + 1
abbrev depEmb (d r m : ℕ) : FieldLetter r × Fin d → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def relPointOne : Pt p (Fin 7) (O K (depOne r m)) := fun j => aeval (uni p (depOne r m) K) (rel r j)
def relPointConj : Pt p (Fin 7 × Fin d) (O K (depEmb d r m)) :=
  fun x => aeval (fun y => uni p (depEmb d r m) K (y, x.2)) (rel r x.1)
def relIdealOne (k : ℕ) : Submodule K (O K (depOne r m)) := null₀ p K (m + 1) k (relPointOne p K r m)
def relIdealConj (k : ℕ) : Submodule K (O K (depEmb d r m)) := null₀ p K (m + 1) k (relPointConj p K d r m)
def copyMap (i : Fin d) : O K (depOne r m) →ₐ[K] O K (depEmb d r m) :=
  ev (p := p) K (depOne r m) (fun y => uni p (depEmb d r m) K (y, i))
def powPoint : Pt p (Fin 2) (O K (depOne r m)) :=
  ![uni p (depOne r m) K FieldLetter.al ^ r * uni p (depOne r m) K FieldLetter.a0, uni p (depOne r m) K FieldLetter.be ^ r * uni p (depOne r m) K FieldLetter.b0]
def barVar (y : FieldLetter r) : O K (depOne r m) := bar p (depOne r m) K (X y)
end

section
variable (K : Type) [Field K] (d r : ℕ)
def binFormAt (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (FieldLetter r × Fin d) K :=
  aeval ![X (FieldLetter.a, i), X (FieldLetter.c, i) - X (FieldLetter.a, i)] h
def stepExp (κ : ℕ) (i : Fin d) : ℕ := GG d κ ((i : ℕ) + 1)
def stepFactor (κ δ : ℕ) (i : Fin d) : MvPolynomial (FieldLetter r × Fin d) K :=
  X (FieldLetter.c, i) ^ δ * X (FieldLetter.m, i) ^ stepExp d κ i * (∏ i' ∈ Finset.univ.erase i, X (FieldLetter.c, i')) ^ stepExp d κ i
def stageForm (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (FieldLetter r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), binFormAt K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), stepFactor K d r κ δ i
def relAt (j : Fin 7) (i : Fin d) : MvPolynomial (FieldLetter r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end

def flatExp (r s l m : ℕ) : ℕ := TT m * ((r - 1) * l - s * r)
def koszulDeg (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * TT m * (l + s))
def monoExpC (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, stepExp d κ i'
def monoExpM (d κ : ℕ) (i : Fin d) : ℕ := stepExp d κ i

end AbcNumberFields.A
