import Erdos1183.AffineBox
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Local coordinates of a rounded progression with its anchor translated
to zero. A chart is shared by all rows with the same carry word. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}

variable {ι : Type*} {M : ℕ}


structure Chart (ι : Type*) (M : ℕ) where
  t : ι → ℤ
  c : ι → ℤ
  tb : ∀ i, |t i| ≤ M
  cb : ∀ i, |c i| ≤ M
  pos : 0 < M

def linCost (n M : ℕ) := binCost n M 2
def quadCost (n M : ℕ) := binCost n (2*M^2) 5

namespace Chart

variable {U V : α → ℤ} (r : Chart ι M) {P : ℕ} {W J : ℤ}

def atSite (U V : α → ℤ) (x : α) (i : ι) := U x + r.t i*V x + r.c i
def lin (P : ℕ) (W J : ℤ) (U V : α → ℤ) (x : α) (i : ι) :=
  modBin P W (J * r.atSite U V x i)
def quad (P : ℕ) (W J : ℤ) (U V : α → ℤ) (x : α) (i : ι) :=
  modBin P W (J * (r.atSite U V x i)^2)

def matrixLin (j : Fin 2) (i : ι) := ![(1:ℤ),r.t i] j
def matrixQuad (j : Fin 5) (i : ι) :=
  ![(1:ℤ),r.t i,r.t i^2,2*r.c i,2*r.t i*r.c i] j

theorem matrixLin_le (j : Fin 2) (i : ι) : |r.matrixLin j i| ≤ M := by
  fin_cases j
  · change |(1:ℤ)| ≤ M; have := r.pos; simp; omega
  · exact r.tb i

theorem matrixQuad_le (j : Fin 5) (i : ι) : |r.matrixQuad j i| ≤ (↑(2*M^2:ℕ):ℤ) := by
  have hh := r.pos
  have hm : (M:ℤ) ≤ (M:ℤ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) M
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (r.tb i) 2
  rw [sq_abs] at h2
  have h3 := mul_le_mul (r.tb i) (r.cb i) (abs_nonneg _) (by positivity)
  fin_cases j <;> simp [matrixQuad,abs_mul,abs_pow] <;>
    nlinarith only [hm,h2,h3,r.tb i,r.cb i,show (1:ℤ) ≤ M by omega]

variable [Fintype ι]

theorem linear (hw : 0 < W) (hl : W ≤ P)
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (hv : Fixed s (fun x => modBin P W (J*V x))) :
    Few s (r.lin P W J U V) (linCost (Fintype.card ι) M) := by
  let a := fun x => ![J*U x,J*V x]
  have ha : ∀ j, Fixed s (fun x => modBin P W (a x j)) := by
    intro j; fin_cases j
    · exact hu
    · exact hv
  have he : ∀ x ∈ s, ∀ i, ((J * r.atSite U V x i:ℤ) : ZMod P) =
      ((J*r.c i + ∑ j, r.matrixLin j i*a x j : ℤ) : ZMod P) := by
    intro x _ i
    congr 1
    simp [Fin.sum_univ_two,atSite,matrixLin,a]
    ring
  unfold lin
  simpa only [Fintype.card_fin,linCost] using
    affine_box (u := fun x i => J*r.atSite U V x i) hw hl r.matrixLin_le (fun i => J*r.c i) ha he


theorem quadratic (hw : 0 < W) (hl : W ≤ P)
    (hua : Fixed s (fun x => modBin P W (J*U x^2)))
    (huv : Fixed s (fun x => modBin P W (2*J*U x*V x)))
    (hva : Fixed s (fun x => modBin P W (J*V x^2)))
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (hv : Fixed s (fun x => modBin P W (J*V x))) :
    Few s (r.quad P W J U V) (quadCost (Fintype.card ι) M) := by
  let a := fun x => ![J*U x^2,2*J*U x*V x,J*V x^2,J*U x,J*V x]
  have ha : ∀ j, Fixed s (fun x => modBin P W (a x j)) := by
    intro j; fin_cases j
    · exact hua
    · exact huv
    · exact hva
    · exact hu
    · exact hv
  have he : ∀ x ∈ s, ∀ i, ((J * (r.atSite U V x i)^2:ℤ) : ZMod P) =
      ((J*(r.c i)^2 + ∑ j, r.matrixQuad j i*a x j : ℤ) : ZMod P) := by
    intro x _ i
    congr 1
    simp [Fin.sum_univ_five,atSite,matrixQuad,a]
    ring
  unfold quad
  simpa only [Fintype.card_fin,quadCost] using
    affine_box (u := fun x i => J*(r.atSite U V x i)^2) hw hl r.matrixQuad_le (fun i => J*r.c i^2) ha he

end Chart

end
end Erdos1183.Row
