module
public import Mathlib
public import AbcConjecture.Preliminaries.WittJets.Evaluation

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

def Var {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (Var dep) := Subtype.instDecidableEq

theorem finite_var {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (Var dep) :=
  Finite.of_injective (fun v : Var dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, hv⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (Var dep) := @Fintype.ofFinite _ (finite_var dep)

abbrev O (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (Var dep) K

abbrev Mon {ι : Type} (dep : ι → ℕ) : Type := Var dep →₀ ℕ

abbrev Pt (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def dv (v : Var dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def deg (ω : ι → ℝ) (a : Mon dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * dv p v) a

def tw [DecidableEq ι] (a : Mon dep) (l : ι) : ℕ := Finsupp.weight (fun v : Var dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section spaces
variable (K : Type) [CommRing K] (dep)

def weightedDegreeLE (ω : ι → ℝ) (γ : ℝ) : Submodule K (O K dep) := restrictSupport K {a | deg p ω a ≤ γ}
def weightedDegreeLT (ω : ι → ℝ) (γ : ℝ) : Submodule K (O K dep) := restrictSupport K {a | deg p ω a < γ}
def weightedDegreeGE (ω : ι → ℝ) (γ : ℝ) : Submodule K (O K dep) := restrictSupport K {a | γ ≤ deg p ω a}
def weightedDegreeGT (ω : ι → ℝ) (γ : ℝ) : Submodule K (O K dep) := restrictSupport K {a | γ < deg p ω a}
def dEq (ω : ι → ℝ) (γ : ℝ) : Submodule K (O K dep) := restrictSupport K {a | deg p ω a = γ}

abbrev PolynomialsDegreeLT (T : ℝ) : Submodule K (O K dep) := weightedDegreeLT p dep K 1 T

abbrev TruncatedDistribution (T : ℝ) : Type := Module.Dual K (PolynomialsDegreeLT p dep K T)

def ann (T : ℝ) (N : Submodule K (O K dep)) : Submodule K (TruncatedDistribution p dep K T) :=
  (N.comap (PolynomialsDegreeLT p dep K T).subtype).dualAnnihilator
end spaces

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : Pt p ι S) : O K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def Pt.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : Pt p ι S) : Pt p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def uni : Pt p ι (O K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : Var dep) else 0

variable (p dep) in
def cop : O K dep →ₐ[K] O (O K dep) dep :=
  ev K dep (Pt.map (C : O K dep →+* O (O K dep) dep) (uni p dep K) + uni p dep (O K dep))

variable (p) in
def D (I : Mon dep) : Module.End K (O K dep) :=
  ((lcoeff (O K dep) I).restrictScalars K).comp (cop p dep K).toLinearMap

variable (dep) in
def tr (y : Pt p ι K) : O K dep →ₐ[K] O K dep :=
  ev K dep (Pt.map (C : K →+* O K dep) y + uni p dep K)

variable (dep) in
def indGt (y : Pt p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (O K dep) :=
  (weightedDegreeGT p dep K ω θ).comap (tr dep K y).toLinearMap

variable (p) in
def auxiliaryPoint (y : ι → ℤ) : Pt p ι K := fun l => (y l : WittVector p K)

def Pt.frob {S : Type} [CommRing S] (i : ι → ℕ) (z : Pt p ι S) : Pt p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def towerIndicator [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def sevenTowerDepth (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def towerCoordinate {n : ℕ} (v : Fin 6 × Fin n) : Var (sevenTowerDepth n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [sevenTowerDepth, this]⟩

def vO (n : ℕ) : Var (sevenTowerDepth n) := ⟨(6, 0), by simp [sevenTowerDepth]⟩

end AbcFoundations.WittJets.WittPolynomials
