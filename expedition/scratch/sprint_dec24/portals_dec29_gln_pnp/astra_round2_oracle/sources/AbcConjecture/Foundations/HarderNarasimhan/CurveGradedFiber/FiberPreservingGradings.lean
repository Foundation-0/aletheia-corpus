module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveGradedFiber.Laws
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberCurve

section Lattice
variable {L : Type*} [RkLat L]

theorem keeps_swap {n n' z z' : Fil L} (hn : Fil.Opp n n') (hz : Fil.Opp z z') (k : Fil.Keeps n n' z)
    (k' : Fil.Keeps n n' z') : Fil.Keeps z z' n ∧ Fil.Keeps z z' n' := by
  have h₁ := (hn.keeps_iff z).1 k
  have h₂ := (hn.keeps_iff z').1 k'
  have h₃ := hz.ip_add_ip_nonpos n
  have h₄ := hz.ip_add_ip_nonpos n'
  rw [hz.keeps_iff, hz.keeps_iff]
  rw [coneInner_comm z n, coneInner_comm z n'] at h₁
  rw [coneInner_comm z' n, coneInner_comm z' n'] at h₂
  constructor <;> linarith

theorem val_le_of_eq_sup {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  rw [h]
  linarith [ValLat.modular A B, RkLat.val_nonneg (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

variable [Infinite K]

theorem val_inf_cst_le (x : Cv Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ Cv.cst Λ S) ≤ val (x ⊓ Cv.cst Λ A) + val (x ⊓ Cv.cst Λ B) :=
  le_of_tendsto_of_tendsto' (Cv.tendsto_inf x (Cv.cst Λ S))
    ((Cv.tendsto_inf x (Cv.cst Λ A)).add (Cv.tendsto_inf x (Cv.cst Λ B))) h

namespace IsGradedEval
variable {j : ℕ} {s : OnePoint K} {c : Cells M} {F F' : Cv Λ M →o M.Sub Unit} (hF : IsGradedEval j s c F)
include hF

theorem inf_cst_eq_sup (x : Cv Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (kA : Fil.KeepsSub c.z c.z' A) (kB : Fil.KeepsSub c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ Cv.cst Λ S) = F (x ⊓ Cv.cst Λ A) ⊔ F (x ⊓ Cv.cst Λ B) :=
  RkLat.map_eq_sup F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (val_inf_cst_le x fun t => val_le_of_eq_sup (h t))
    (hAB.mono (hF.le_of_le_cst kA inf_le_right) (hF.le_of_le_cst kB inf_le_right))

theorem keeps_of_keeps {n n' : M.F} (hn : Fil.Opp n n') (hz : Fil.Keeps n n' c.z) (hz' : Fil.Keeps n n' c.z')
    {x : Cv Λ M} (hx : ∀ t, Fil.KeepsSub n n' (x.1 t)) : Fil.KeepsSub n n' (F x) := by
  obtain ⟨k, k'⟩ := keeps_swap hn c.opp hz hz'
  refine (hn.keepsSub_iff _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.inf_cst_eq_sup x le_top le_top (hn.isCompl ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.keepsSub_iff _).1 (hx t) a ha
  rw [Cv.cst_top, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.le_of_le_cst (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.le_of_le_cst (k' (-a)) inf_le_right)))

end IsGradedEval

end HarderNarasimhan.GradedFiberCurve
end AbcFoundations
