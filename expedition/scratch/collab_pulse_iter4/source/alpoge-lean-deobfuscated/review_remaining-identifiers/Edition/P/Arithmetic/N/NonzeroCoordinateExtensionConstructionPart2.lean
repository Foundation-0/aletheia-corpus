/- Reading edition
Constructs an extended tangent system using shifted complementary coordinates and
nonvanishing polynomial values, then verifies evaluation identities and nonvanishing of
the extended point.
-/

import P.Arithmetic.P.PolynomialDirectionalDerivativeRulesPart3

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm.PolynomialDirectionalCalculus
open ArithmeticCore.V.Main7.SubstMap (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : RationalPolynomialData (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev ComplementCoord : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev NonvanishingIndex : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (NonvanishingIndex a ξ) := Fintype.ofFinite _

abbrev ExtendedVars : Type := ComplementCoord 𝓛 ⊕ (Unit ⊕ NonvanishingIndex a ξ)

abbrev extendedVarsCard : ℕ := Fintype.card (ExtendedVars 𝓛 a ξ)

def finsetEnum : Fin (extendedVarsCard 𝓛 a ξ) ≃ ExtendedVars 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev ExtendedIndex : Type := Fin 𝓛.s ⊕ Fin (extendedVarsCard 𝓛 a ξ)

variable {𝓛} in
def selectedIndex {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

variable {𝓛} in
theorem embedding_selected_index {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (selectedIndex h) = l :=
  (Finset.mem_map.1 h).choose_spec.2

theorem e_mem_map_univ (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e := Finset.mem_map_of_mem _ (Finset.mem_univ j)

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

theorem add_shift_ne_zero (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]

theorem nat_abs_shift_le_one2 (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

def auxiliaryVar (δ : ExtendedVars 𝓛 a ξ) : MvPolynomial (ExtendedIndex 𝓛 a ξ) ℤ := X (.inr ((finsetEnum 𝓛 a ξ).symm δ))

def coord2 (l : Fin d) : MvPolynomial (ExtendedIndex 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (selectedIndex h)) else auxiliaryVar 𝓛 a ξ (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem selected_index_embedding (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : selectedIndex h = j :=
  𝓛.e.injective (embedding_selected_index h)

theorem coord_embedding (j : Fin 𝓛.s) : coord2 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [coord2, e_mem_map_univ, ↓reduceDIte, selected_index_embedding]

theorem coord_complement (u : ComplementCoord 𝓛) : coord2 𝓛 a ξ u.1 = auxiliaryVar 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [coord2, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ ExtendedIndex 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (coord2 𝓛 a ξ l)) P

def jacobianMatrix : ExtendedVars 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ ExtendedIndex 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (auxiliaryVar 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (auxiliaryVar 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ (rename .inr (ξ z.1))

def wittSubstFamily : RationalPolynomialData (Fin 𝓛.s) (extendedVarsCard 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => jacobianMatrix 𝓛 a ξ (finsetEnum 𝓛 a ξ j)

def auxiliaryValue : ExtendedVars 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)

def trivialAbelianVariety : ExtendedIndex 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => auxiliaryValue 𝓛 a ξ (finsetEnum 𝓛 a ξ j)

def auxiliaryTangent (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : ExtendedVars 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l

def tangent2 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (ExtendedIndex 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => auxiliaryTangent 𝓛 a ξ v i (finsetEnum 𝓛 a ξ j)

theorem aeval_auxiliary_var (δ : ExtendedVars 𝓛 a ξ) : aeval (trivialAbelianVariety 𝓛 a ξ) (auxiliaryVar 𝓛 a ξ δ) = auxiliaryValue 𝓛 a ξ δ := by
  simp [auxiliaryVar, trivialAbelianVariety]

theorem aeval_coord (l : Fin d) : aeval (trivialAbelianVariety 𝓛 a ξ) (coord2 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [coord2, h, ↓reduceDIte]
    simp [trivialAbelianVariety, embedding_selected_index h]
  · rw [coord_complement 𝓛 a ξ ⟨l, h⟩, map_sub, aeval_auxiliary_var]
    simp [auxiliaryValue]

theorem aeval_lift_substitution (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (trivialAbelianVariety 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coord2 𝓛 a ξ l)) m : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact aeval_coord 𝓛 a ξ l

theorem evalParamsVars_lift (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    evaluationHom2 c (trivialAbelianVariety 𝓛 a ξ) (lift 𝓛 a ξ P) = evaluationHom2 c a P := by
  rw [evalParamsVars_eq_aeval7, evalParamsVars_eq_aeval7, lift, aeval_aeval6, aeval_lift_substitution]

variable {𝓛 a}

theorem extended_equation_vanishes (c : 𝓛.γ → k) (hS : isRegularAtPoint 𝓛 c a) (δ : ExtendedVars 𝓛 a ξ) :
    evaluationHom2 c (trivialAbelianVariety 𝓛 a ξ) (jacobianMatrix 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [jacobianMatrix, evalParamsVars_lift, ← aeval_subst]
    exact hS.1 u.1 u.2
  · simp [jacobianMatrix, evalParamsVars_eq_aeval7, aeval_rename, aeval_auxiliary_var, auxiliaryValue]
  · rw [jacobianMatrix, map_sub, evalParamsVars_lift, evalParamsVars_eq_aeval7, evalParamsVars_eq_aeval7, aeval_rename, aeval_rename]
    simp [Function.comp_def, aeval_auxiliary_var, auxiliaryValue]

theorem extendedPoint_ne_zero (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : ExtendedIndex 𝓛 a ξ) : trivialAbelianVariety 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [trivialAbelianVariety, Sum.elim_inr]
    rcases finsetEnum 𝓛 a ξ j with u | _ | z
    · exact add_shift_ne_zero a u.1
    · exact one_ne_zero
    · exact z.2

end ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
