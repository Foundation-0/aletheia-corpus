module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneLowerBound.TernaryJets

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneLowerBound
open HCone Hadamard HarderNarasimhan PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

abbrev binCond (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (Jet q) :=
  graded q (FrobeniusContact.flag g fun j => z.step (R - j))

theorem colength_of_length {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : lg A = ∑ j ∈ Finset.range e, a j) :
    colength₂ A = ∑ j ∈ Finset.range e, (M.mass - a j) := by
  simp [colength₂, h, length_top_eq]

theorem colength_binCond {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerLabel z R) {q : ℕ}
    (hq : 2 * R ≤ q) : colength₂ (binCond g z R q) = q * firstBinomialMoment z R - secondBinomialMoment z R := by
  rw [colength_graded, ← moments hz hq]
  refine Finset.sum_congr rfl fun d _ => colength_of_length ?_
  rw [FrobeniusContact.flag, BundleJets.length_map_of_ker_eq_bot (BundleJets.ker_eq_bot_of_det (formMat_det hg _)), length_directSumSub,
    Finset.sum_range fun j => lg (z.step (R - j))]

variable [Infinite K]

theorem cokernel_eq_secondBinomialMoment_sub {k : ℕ} (D : Data M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.RR ≤ q) :
    ∑ v, colength₂ (binCond (D.g v) (D.z v) (D.R v) q) - colength₂ (⨅ v, binCond (D.g v) (D.z v) (D.R v) q) =
      secondBinomialMoment (D.hn.fib s) D.RR - ∑ v, secondBinomialMoment (D.z v) (D.R v) := by
  have hR : ∀ v, 2 * D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁ : colength₂ (⨅ v, binCond (D.g v) (D.z v) (D.R v) q) =
      q * firstBinomialMoment (D.hn.fib s) D.RR - secondBinomialMoment (D.hn.fib s) D.RR := by
    rw [iInf_graded, colength_graded, ← moments (D.intLab_fib hs) hq]
    exact Finset.sum_congr rfl fun d _ => colength_of_length (D.length_Gamma_eq_sum_hnCurve_steps hs (d + 1))
  have h₂ : firstBinomialMoment (D.hn.fib s) D.RR = ∑ v, firstBinomialMoment (D.z v) (D.R v) := by
    simp only [firstBinomialMoment, D.mean_fib hs, Data.RR, Nat.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => colength_binCond (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_onePoint : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_congr (Equiv.refl (Option (ZMod p)))).trans (by simp)

theorem cokernel_pencil_eq {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerLabel (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, colength₂ (binCond (nodeMat (rat p t)) (y t) R q) - colength₂ (⨅ t, binCond (nodeMat (rat p t)) (y t) R q) =
      secondBinomialMoment (hFin (allRationalNodes p K) (onRat p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, secondBinomialMoment (y t) R := by
  let e : OnePoint (ZMod p) ≃ Fin (allRationalNodes p K).card :=
    (Equiv.ofBijective (fun t => (⟨rat p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩ : allRationalNodes p K))
      ⟨fun _ _ h => (rat p).injective (congrArg Subtype.val h), fun v => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 v.2
        exact ⟨t, Subtype.ext ht⟩⟩).trans (allRationalNodes p K).equivFin
  let D := ofNodes (allRationalNodes p K) (onRat p y) R
  have he : ∀ t, ((allRationalNodes p K).equivFin.symm (e t)).1 = rat p t := fun t =>
    congrArg Subtype.val ((allRationalNodes p K).equivFin.symm_apply_apply _)
  have hg : ∀ t, D.g (e t) = nodeMat (rat p t) := fun t => congrArg nodeMat (he t)
  have hz : ∀ t, D.z (e t) = y t := fun t => by
    simp only [D, ofNodes, onRat, he, Function.leftInverse_invFun (rat p).injective t, (hy t).intPart]
  have hR : D.RR = (p + 1) * R := by
    rw [Data.RR, ← e.sum_comp, ← card_onePoint]
    simp [D, ofNodes]
  have h := cokernel_eq_secondBinomialMoment_sub D (pt_ne_zero OnePoint.infty) (hR ▸ hq)
  rw [← e.sum_comp, ← e.sum_comp, ← e.iInf_comp, hR] at h
  simp only [hg, hz, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

end PlaneLowerBound
end AbcFoundations.JetTheory
