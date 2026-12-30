import AbcConjecture.NumberFields.RelativeDiscriminant.StateSystem.Calculus

noncomputable section
namespace AbcNumberFields.Relative.SystemOfState
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.Relative.StateSystemCalculus
open AbcNumberFields.V.EffSharp.Adjunction (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : Locus (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev NotFree : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev NonzeroIndex : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (NonzeroIndex a ξ) := Fintype.ofFinite _

abbrev Extra : Type := NotFree 𝓛 ⊕ (Unit ⊕ NonzeroIndex a ξ)

abbrev rank : ℕ := Fintype.card (Extra 𝓛 a ξ)

def enum : Fin (rank 𝓛 a ξ) ≃ Extra 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev Coords : Type := Fin 𝓛.s ⊕ Fin (rank 𝓛 a ξ)

variable {𝓛} in
def freeIndex {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

variable {𝓛} in
theorem e_freeIndex {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (freeIndex h) = l :=
  (Finset.mem_map.1 h).choose_spec.2

theorem e_mem (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e := Finset.mem_map_of_mem _ (Finset.mem_univ j)

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

theorem add_shift_ne_zero (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]

theorem shift_natAbs_le (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

def dependentVar (δ : Extra 𝓛 a ξ) : MvPolynomial (Coords 𝓛 a ξ) ℤ := X (.inr ((enum 𝓛 a ξ).symm δ))

def coord (l : Fin d) : MvPolynomial (Coords 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (freeIndex h)) else dependentVar 𝓛 a ξ (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem freeIndex_e (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : freeIndex h = j :=
  𝓛.e.injective (e_freeIndex h)

theorem coord_e (j : Fin 𝓛.s) : coord 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [coord, e_mem, ↓reduceDIte, freeIndex_e]

theorem coord_notFree (u : NotFree 𝓛) : coord 𝓛 a ξ u.1 = dependentVar 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [coord, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ Coords 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (coord 𝓛 a ξ l)) P

def system : Extra 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ Coords 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (dependentVar 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (dependentVar 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ (rename .inr (ξ z.1))

def locus : Locus (Fin 𝓛.s) (rank 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => system 𝓛 a ξ (enum 𝓛 a ξ j)

def extraValue : Extra 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)

def point : Coords 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => extraValue 𝓛 a ξ (enum 𝓛 a ξ j)

def extraTangent (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : Extra 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l

def tangent (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (Coords 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => extraTangent 𝓛 a ξ v i (enum 𝓛 a ξ j)

theorem aeval_dependentVar (δ : Extra 𝓛 a ξ) : aeval (point 𝓛 a ξ) (dependentVar 𝓛 a ξ δ) = extraValue 𝓛 a ξ δ := by
  simp [dependentVar, point]

theorem aeval_coord (l : Fin d) : aeval (point 𝓛 a ξ) (coord 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [coord, h, ↓reduceDIte]
    simp [point, e_freeIndex h]
  · rw [coord_notFree 𝓛 a ξ ⟨l, h⟩, map_sub, aeval_dependentVar]
    simp [extraValue]

theorem evalAt_lift_vars (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (point 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coord 𝓛 a ξ l)) m : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact aeval_coord 𝓛 a ξ l

theorem evalAt_lift (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    evalAt c (point 𝓛 a ξ) (lift 𝓛 a ξ P) = evalAt c a P := by
  rw [evalAt_eq_aeval, evalAt_eq_aeval, lift, aeval_aeval, evalAt_lift_vars]

variable {𝓛 a}

theorem evalAt_system (c : 𝓛.γ → k) (hS : IsState 𝓛 c a) (δ : Extra 𝓛 a ξ) :
    evalAt c (point 𝓛 a ξ) (system 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [system, evalAt_lift, ← aeval_subst]
    exact hS.1 u.1 u.2
  · simp [system, evalAt_eq_aeval, aeval_rename, aeval_dependentVar, extraValue]
  · rw [system, map_sub, evalAt_lift, evalAt_eq_aeval, evalAt_eq_aeval, aeval_rename, aeval_rename]
    simp [Function.comp_def, aeval_dependentVar, extraValue]

theorem point_ne_zero (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : Coords 𝓛 a ξ) : point 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [point, Sum.elim_inr]
    rcases enum 𝓛 a ξ j with u | _ | z
    · exact add_shift_ne_zero a u.1
    · exact one_ne_zero
    · exact z.2

end AbcNumberFields.Relative.SystemOfState
