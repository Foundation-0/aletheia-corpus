/- Reading edition
Combines common chart domains, section estimates and a limiting argument with continuity
of the weight and section norms to establish the canonical weight reduction.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open Set

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (normSq2)

private lemma is_affine_pair_cover_id_one6 {X : Type} [TopologicalSpace X] {n : ℕ} (U : BranchedDomain X n) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma continuous_on_alpha_of_continuous_on_proj {X : Type} [TopologicalSpace X] {n : ℕ} (U : BranchedDomain X n)
    (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => normSq2 (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma continuous_on_sum_norm_sq {X ι : Type} [TopologicalSpace X] [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (exists_lattice_matrix_factorization s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

theorem canonical_weight_reduction : CanonicalWeightReduction := by
  intro hAdmissible common comb finite hFinite estimate2 limit n d N c X _ U y κ T σ a hU hy hA
  refine ⟨⟨c, hA.free⟩, finite n d N c X U y κ T σ a hU hy hA, hFinite n d N c X U y κ T σ a hU hy hA,
    ⟨c * (n + 2), fun v k r s hk hs => ?_⟩⟩
  obtain ⟨C, hC⟩ := estimate2 n d N c X U y κ T σ a hU hy hA v k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have hAddition3 := hAdmissible.hAddition3 n X U hU.1
  have dense : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} :=
    (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X id 1 (is_affine_pair_cover_id_one6 U)
  have hWeight : U.IsAdmissibleFunction fun x => U.integerWeightCombination y κ v x + ((c * (n + 2) : ℕ) : ℝ) * U.α x := by
    have h₁ := (comb n d N c X U y κ T σ a hU hy hA v).1
    have h₂ := (comb n d N c X U y κ T σ a hU hy hA (1, 0, 0)).1
    have e : (fun x => U.integerWeightCombination y κ v x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) =
        U.integerWeightCombination y κ v + ((c * (n + 2) : ℕ) : ℝ) • U.integerWeightCombination y κ (1, 0, 0) := by
      funext x
      simp [BranchedDomain.integerWeightCombination]
    rw [e]
    exact Submodule.add_mem _ h₁ (Submodule.smul_mem _ _ h₂)
  have cont : ContinuousOn (fun x => exists_lattice_matrix_factorization s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    ((continuous_on_sum_norm_sq fun i => hAddition3.2.2.2.2.2.1 _ (hs i).1).rpow_const fun _ _ => Or.inr (by positivity)).mul
      ((continuousOn_const.mul (continuous_on_alpha_of_continuous_on_proj U hAddition3.1)).rexp)
  exact limit n X U _ _ _ C hU.1 hWeight cont (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀ ⟨hx₀, dense hx₀⟩

end ArithmeticCore.MilnorWood2.ArithmeticModel
