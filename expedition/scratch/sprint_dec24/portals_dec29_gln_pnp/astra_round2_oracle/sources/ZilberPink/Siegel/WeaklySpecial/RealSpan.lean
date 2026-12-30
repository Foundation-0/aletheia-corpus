import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
set_option autoImplicit false

namespace SiegelZilberPink
open Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma toR_mul (A B : Mat g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul_ratCast A B

private lemma toR_sub (A B : Mat g ℚ) : toR (A - B) = toR A - toR B :=
  Matrix.map_sub _ (fun a b => Rat.cast_sub a b) A B

private lemma toR_add (A B : Mat g ℚ) : toR (A + B) = toR A + toR B :=
  Matrix.map_add _ (fun a b => Rat.cast_add a b) A B

private lemma toR_transpose (A : Mat g ℚ) : toR Aᵀ = (toR A)ᵀ :=
  Matrix.transpose_map

private lemma toR_J : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toR, Matrix.J, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma toR_single (i j : Fin g ⊕ Fin g) :
    toR (single i j (1 : ℚ)) = single i j (1 : ℝ) := by
  ext a b
  simp [toR, Matrix.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma eq_zero_of_trace_real (M : Mat g ℝ) (h : ∀ C : Mat g ℚ, (toR C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [toR_single, trace_single_mul, one_smul] at hij
  simpa using hij

private lemma eq_zero_of_trace_rat (M : Mat g ℚ) (h : ∀ C : Mat g ℚ, (C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [trace_single_mul, one_smul] at hij
  simpa using hij

private lemma trace_commutator {R : Type} [CommRing R] (A B X : Mat g R) :
    ((A * B - B * A) * X).trace = (B * (X * A - A * X)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc B A X]
  congr 1
  rw [← Matrix.mul_assoc, trace_mul_comm (B * X) A, Matrix.mul_assoc]

private lemma trace_symplectic {R : Type} [CommRing R] (A B : Mat g R) :
    ((Bᵀ * (J (Fin g) R)ᵀ + B * J (Fin g) R) * A).trace =
      (B * (Aᵀ * J (Fin g) R + J (Fin g) R * A)).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, Matrix.mul_assoc B (J (Fin g) R) A]
  congr 1
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

private lemma mem_realSpan_iff_trace_pairing_eq_zero (𝔩 : Lie g) (T : Set (Mat g ℚ))
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : Mat g ℝ) :
    Y ∈ rs 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have hset : (𝔩 : Set (Mat g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := Set.ext hT
  show Y ∈ realSpan (𝔩 : Set (Mat g ℚ)) ↔ _
  rw [hset]
  exact (L3_holds g).2.1 T Y

private lemma exists_trace_conditions (𝔩 : Lie g) :
    ∃ T : Set (Mat g ℚ), ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  obtain ⟨T, hT⟩ := ((L3_holds g).1 𝔩.toSubmodule).2
  exact ⟨T, fun A => by simpa using hT A⟩

private lemma realSpan_sInf₂ (𝒮 : Set (Lie g)) : rs (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, rs 𝔥 := by
  choose T hT using fun 𝔥 : Lie g => exists_trace_conditions 𝔥
  have h : ∀ A, A ∈ sInf 𝒮 ↔ ∀ B ∈ ⋃ 𝔥 ∈ 𝒮, T 𝔥, (B * A).trace = 0 := by
    intro A
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf]
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_iUnion, hT]
    exact ⟨fun h B ⟨𝔥, h𝔥, hB⟩ => h 𝔥 h𝔥 B hB, fun h 𝔥 h𝔥 B hB => h B ⟨𝔥, h𝔥, hB⟩⟩
  ext Y
  simp only [Submodule.mem_iInf, mem_realSpan_iff_trace_pairing_eq_zero _ _ h, mem_realSpan_iff_trace_pairing_eq_zero _ _ (hT _), Set.mem_iUnion]
  exact ⟨fun h 𝔥 h𝔥 B hB => h B ⟨𝔥, h𝔥, hB⟩, fun h B ⟨𝔥, h𝔥, hB⟩ => h 𝔥 h𝔥 B hB⟩

private def symplecticAlgebra (g : ℕ) : Lie g where
  carrier := {A | IsSymplecticLie A}
  zero_mem' := by simp [IsSymplecticLie]
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, IsSymplecticLie] at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hA, hB, add_zero]
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq, IsSymplecticLie] at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]
  lie_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, IsSymplecticLie, Ring.lie_def] at *
    have hA' : Aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * A) := eq_neg_of_add_eq_zero_left hA
    have hB' : Bᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * B) := eq_neg_of_add_eq_zero_left hB
    have h1 : Bᵀ * (Aᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * B * A := by
      rw [hA', Matrix.mul_neg, ← Matrix.mul_assoc, hB', Matrix.neg_mul, neg_neg]
    have h2 : Aᵀ * (Bᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * A * B := by
      rw [hB', Matrix.mul_neg, ← Matrix.mul_assoc, hA', Matrix.neg_mul, neg_neg]
    rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, h2, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    abel

private lemma mem_symplecticAlgebra (A : Mat g ℚ) : A ∈ symplecticAlgebra g ↔ IsSymplecticLie A := Iff.rfl

private lemma mem_symplecticAlgebra_iff_trace (A : Mat g ℚ) : A ∈ symplecticAlgebra g ↔
    ∀ C ∈ Set.range fun B : Mat g ℚ => Bᵀ * (J (Fin g) ℚ)ᵀ + B * J (Fin g) ℚ, (C * A).trace = 0 := by
  rw [mem_symplecticAlgebra, IsSymplecticLie, Set.forall_mem_range]
  simp only [trace_symplectic]
  exact ⟨fun h B => by rw [h, Matrix.mul_zero, trace_zero], eq_zero_of_trace_rat _⟩

private lemma mem_rs_symplecticAlgebra_iff (Y : Mat g ℝ) : Y ∈ rs (symplecticAlgebra g) ↔ IsSymplecticLie Y := by
  rw [mem_realSpan_iff_trace_pairing_eq_zero _ _ mem_symplecticAlgebra_iff_trace, Set.forall_mem_range, IsSymplecticLie]
  simp only [toR_add, toR_mul, toR_transpose, toR_J, trace_symplectic]
  exact ⟨eq_zero_of_trace_real _, fun h B => by rw [h, Matrix.mul_zero, trace_zero]⟩

private lemma mem_rs_normalizer_iff (𝔩 : Lie g) (Y : Mat g ℝ) :
    Y ∈ rs 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ rs 𝔩 := by
  obtain ⟨T, hT⟩ := exists_trace_conditions 𝔩
  have hN : ∀ X, X ∈ 𝔩.normalizer ↔
      ∀ C ∈ {C | ∃ A ∈ 𝔩, ∃ B ∈ T, C = A * B - B * A}, (C * X).trace = 0 := by
    intro X
    rw [LieSubalgebra.mem_normalizer_iff]
    simp only [Ring.lie_def, hT, Set.mem_ofPred_eq]
    constructor
    · rintro h C ⟨A, hA, B, hB, rfl⟩
      rw [trace_commutator]
      exact h A hA B hB
    · intro h A hA B hB
      rw [← trace_commutator]
      exact h _ ⟨A, hA, B, hB, rfl⟩
  rw [mem_realSpan_iff_trace_pairing_eq_zero _ _ hN]
  simp only [mem_realSpan_iff_trace_pairing_eq_zero _ _ hT, Set.mem_ofPred_eq]
  constructor
  · intro h A hA B hB
    rw [← trace_commutator, ← toR_mul, ← toR_mul, ← toR_sub]
    exact h _ ⟨A, hA, B, hB, rfl⟩
  · rintro h C ⟨A, hA, B, hB, rfl⟩
    rw [toR_sub, toR_mul, toR_mul, trace_commutator]
    exact h A hA B hB

private lemma exists_centralizer (T : Set (Mat g ℚ)) : ∃ 𝔷 : Lie g,
    (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
      ∀ Y, Y ∈ rs 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y := by
  let 𝔷 : Lie g :=
    { carrier := {A | ∀ B ∈ T, A * B = B * A}
      zero_mem' := by simp
      add_mem' := by
        intro A A' hA hA' B hB
        rw [Matrix.add_mul, Matrix.mul_add, hA B hB, hA' B hB]
      smul_mem' := by
        intro c A hA B hB
        rw [Matrix.smul_mul, Matrix.mul_smul, hA B hB]
      lie_mem' := by
        intro A A' hA hA' B hB
        simp only [Ring.lie_def]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hA' B hB, ← Matrix.mul_assoc, hA B hB,
          Matrix.mul_assoc A' A B, hA B hB, ← Matrix.mul_assoc, hA' B hB, Matrix.mul_assoc,
          Matrix.mul_assoc] }
  have hmem : ∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A := fun A => Iff.rfl
  have htr : ∀ A, A ∈ 𝔷 ↔
      ∀ D ∈ {D | ∃ B ∈ T, ∃ C : Mat g ℚ, D = B * C - C * B}, (D * A).trace = 0 := by
    intro A
    rw [hmem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro h D ⟨B, hB, C, rfl⟩
      rw [trace_commutator, h B hB, sub_self, Matrix.mul_zero, trace_zero]
    · intro h B hB
      rw [← sub_eq_zero]
      exact eq_zero_of_trace_rat _ fun C => by
        rw [← trace_commutator]
        exact h _ ⟨B, hB, C, rfl⟩
  refine ⟨𝔷, hmem, fun Y => ?_⟩
  rw [mem_realSpan_iff_trace_pairing_eq_zero _ _ htr]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h B hB
    rw [← sub_eq_zero]
    exact eq_zero_of_trace_real _ fun C => by
      rw [← trace_commutator, ← toR_mul, ← toR_mul, ← toR_sub]
      exact h _ ⟨B, hB, C, rfl⟩
  · rintro h D ⟨B, hB, C, rfl⟩
    rw [toR_sub, toR_mul, toR_mul, trace_commutator, h B hB, sub_self, Matrix.mul_zero, trace_zero]

theorem L4_holds : L4 := by
  intro g
  refine ⟨realSpan_sInf₂, ⟨symplecticAlgebra g, mem_symplecticAlgebra, mem_rs_symplecticAlgebra_iff⟩,
    mem_rs_normalizer_iff, exists_centralizer, fun τ hτ => ?_⟩
  have hcx : ∀ 𝔥 ∈ {𝔥 : Lie g | cx τ ∈ rs 𝔥}, cx τ ∈ rs 𝔥 := fun 𝔥 h => h
  have hmt : cx τ ∈ rs (mt τ) := by
    show cx τ ∈ rs (sInf {𝔥 : Lie g | cx τ ∈ rs 𝔥})
    rw [realSpan_sInf₂]
    simpa only [Submodule.mem_iInf] using hcx
  have hsp : cx τ ∈ rs (symplecticAlgebra g) :=
    (mem_rs_symplecticAlgebra_iff _).2 ((L1_holds g).1 τ hτ).2.1
  refine ⟨⟨hτ, fun A hA => (mem_symplecticAlgebra A).1
    ((sInf_le (show symplecticAlgebra g ∈ {𝔥 : Lie g | cx τ ∈ rs 𝔥} from hsp) : mt τ ≤ _) hA), hmt⟩, fun 𝔥 h => sInf_le h⟩

end SiegelZilberPink
