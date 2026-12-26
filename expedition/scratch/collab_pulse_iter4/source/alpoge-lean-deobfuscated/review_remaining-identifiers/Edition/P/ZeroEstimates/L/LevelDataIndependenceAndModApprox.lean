/- Reading edition
Extracts component nondegeneracy and suffix independence for lifted level-data coordinates
via surjective coordinate projections, then builds nondegenerate mod-m approximations
agreeing with lifted sequences off one coordinate.
-/

module
public import P.ZeroEstimates.L.LevelRecursionAndModularLifts
public import P.ZeroEstimates.N.NondegenerateModularChainApproximation

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace LevelData
variable (L : LevelData)

def extendedLift {modulus6 : ℕ} (T : SampleDomain → ZMod modulus6) (j : ℕ) : SampleDomain → ℤ := if j < L.n then lift2 (L.X j) else lift2 T

def xTuple : SampleDomain → ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) :=
  fun ω k => L.X k ω

def auxTuple : SampleDomain → ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
    (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) :=
  fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.modulus5 j ω, L.baseCondition3 j ω))

theorem nondegenerate_and_indep_tuples : Uniform2 L.xTuple ∧ Uniform2 L.auxTuple ∧ Indep L.xTuple L.auxTuple :=
  nondegenerate_pair_iff.mp L.exists_uniform_multiplier_of_lifts

theorem nondegenerate_X {j : ℕ} (hj : j < L.n) : Uniform2 (L.X j) :=
  ((nondegenerate_family_iff (E := fun k : Fin L.n => L.X k)).mp L.nondegenerate_and_indep_tuples.1).1 ⟨j, hj⟩

theorem nondegenerate_Z : Uniform2 L.Z :=
  Locality.nondegenerate_fst_of_pair (E' := fun ω => (L.R ω, fun j : Fin L.N => (L.modulus5 j ω, L.baseCondition3 j ω))) L.nondegenerate_and_indep_tuples.2.1

theorem nondegenerate_R : Uniform2 L.R :=
  Locality.nondegenerate_fst_of_pair (E' := fun ω => fun j : Fin L.N => (L.modulus5 j ω, L.baseCondition3 j ω))
    (Locality.nondegenerate_snd_of_pair (E := L.Z) L.nondegenerate_and_indep_tuples.2.1)

theorem nondegenerate_xTuple_Z : Uniform2 (pair2 L.xTuple L.Z) :=
  nondegenerate_pair_iff.mpr ⟨L.nondegenerate_and_indep_tuples.1, L.nondegenerate_Z,
    L.nondegenerate_and_indep_tuples.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩

theorem nondegenerate_xTuple_R : Uniform2 (pair2 L.xTuple L.R) :=
  nondegenerate_pair_iff.mpr ⟨L.nondegenerate_and_indep_tuples.1, L.nondegenerate_R,
    L.nondegenerate_and_indep_tuples.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg (fun p => p.2.1) h)⟩

def coordSuffixHom {modulus6 : ℕ} (j : ℕ) (hj : j < L.n) :
    ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod modulus6 →+
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - j - 1) + L.b₀)) ×
        (((k : {k : Fin L.n // j < (k : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k.1 - 1) + L.b₀))) ×
          ZMod modulus6) where
  toFun p := (p.1 ⟨j, hj⟩, (fun k => p.1 k.1, p.2))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coordSuffixHom_surjective {modulus6 : ℕ} (j : ℕ) (hj : j < L.n) :
    Function.Surjective (L.coordSuffixHom (modulus6 := modulus6) j hj) := by
  rintro ⟨a, f, t⟩
  refine ⟨(Function.update (fun k : Fin L.n => if h : j < (k : ℕ) then f ⟨k, h⟩ else 0) ⟨j, hj⟩ a, t), ?_⟩
  simp only [coordSuffixHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self, Prod.mk.injEq, true_and,
    and_true]
  funext k
  have hk : k.1 ≠ ⟨j, hj⟩ := fun h => by have := k.2; rw [h] at this; simp at this
  rw [Function.update_of_ne hk, dif_pos k.2]

theorem indep_extendedLift_suffix {modulus6 : ℕ} [NeZero modulus6] (T : SampleDomain → ZMod modulus6) (hT : Uniform2 (pair2 L.xTuple T)) {j : ℕ}
    (hj : j < L.n + 1) : Indep (L.extendedLift T j) (integerLiftTail (L.n + 1) (L.extendedLift T) (j + 1)) := by
  by_cases hjn : j < L.n
  · have hU := Uniform2.comp hT (uniform_fibers_surjective_add_hom (L.coordSuffixHom j hjn) (L.coordSuffixHom_surjective j hjn))
    have hI := (nondegenerate_pair_iff.mp hU).2.2
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [extendedLift, if_pos hjn, lift2]
      simp only [Function.comp, coordSuffixHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pair2, xTuple] at h
      rw [h]
    · simp only [Function.comp, coordSuffixHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pair2, xTuple,
        Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      funext i
      simp only [integerLiftTail, extendedLift]
      by_cases hlt : j + 1 + (i : ℕ) < L.n
      · rw [if_pos hlt]
        have := congrFun h1 ⟨⟨j + 1 + i, hlt⟩, by simp only; omega⟩
        simp only at this
        simp only [lift2]
        rw [this]
      · rw [if_neg hlt]
        simp only [lift2, h2]
  · have hloc : Loc (L.extendedLift T j) := by
      simp only [extendedLift, if_neg hjn]
      exact Loc.comp (Locality.nondegenerate_snd_of_pair hT).1 (fun x : ZMod modulus6 => ((x.val : ℕ) : ℤ))
    exact (FiniteProbability.indep_const_unit hloc).mono (fun _ _ h => h)
      (fun ω ω' _ => funext fun i => absurd i.isLt (by omega))

theorem top_level_eq_integerLift_Z : L.largeRecursionAtLevel L.n = lift2 L.Z := by
  simp [largeRecursionAtLevel, largeRec]

theorem small_at_n (top : SampleDomain → ℤ) : L.small top L.n = top := by
  simp [small, smallRec]

theorem B0_le_iteratedBound (k : ℕ) : (L.B₀ : ℝ) ≤ L.stepModulus k := by
  have h1 : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  exact_mod_cast Nat.pow_le_pow_right h1 (by omega)

theorem B0_pos : (0 : ℝ) < L.B₀ := by
  exact_mod_cast pow_pos L.q₀.2.pos _

theorem topModulus2 {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : SampleDomain → (Fin (L.n + 1) → ZMod m), Uniform2 E ∧
      prob (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ project2 m (L.largeCoordinates k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, hNondegE5, hESpec11⟩ := exists_nondegenerate_chain_approx L.n k m hk (L.s : ℤ) 1 (L.extendedLift L.Z) (L.largeCoordinates k)
    (fun j => if j < L.n then (m : ℝ) / L.stepModulus j else (m : ℝ) / L.B₀) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.stepModulus j, inferInstance, L.X j, L.nondegenerate_X hjn, by simp [extendedLift, hjn], by simp [hjn]⟩
      · exact ⟨L.B₀, inferInstance, L.Z, L.nondegenerate_Z, by simp [extendedLift, hjn], by simp [hjn]⟩)
    (fun j hj => L.indep_extendedLift_suffix L.Z L.nondegenerate_xTuple_Z hj)
    (fun j hj => by simp [largeCoordinates, extendedLift, hj, show j < L.n by omega])
    (fun hUpper13 => by simp [largeCoordinates, extendedLift, show ¬ L.n < k by omega, top_level_eq_integerLift_Z])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (FiniteProbability.prob_congr fun ω => ?_)) (L.level_recursion_failure_le hjn)
      have e1 : L.largeCoordinates k j = L.largeRecursionAtLevel j := by simp [largeCoordinates, show ¬ j < k by omega]
      have e2 : L.extendedLift L.Z j = lift2 (L.X j) := by simp [extendedLift, hjn]
      have hExpEqPow2 : (if j + 1 = L.n then (1 : ℤ) * L.largeCoordinates k L.n ω else L.largeCoordinates k (j + 1) ω) =
          L.largeRecursionAtLevel (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, one_mul, h1]
          simp [largeCoordinates, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [largeCoordinates, show ¬ j + 1 < k by omega]
      rw [e1, e2, hExpEqPow2])
  refine ⟨E, hNondegE5, le_trans hESpec11 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hε : ∀ j ∈ (Finset.univ : Finset (Fin (L.n + 1))),
      (if (j : ℕ) < L.n then (m : ℝ) / L.stepModulus j else (m : ℝ) / L.B₀) ≤ m / L.B₀ := by
    intro j _
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) L.B0_pos (L.B0_le_iteratedBound j)
    · exact le_rfl
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  rw [h1, h2]
  have hX : (0 : ℝ) ≤ ((L.n : ℝ) + 1) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hu]

theorem exists_nondegenerate_digit_reduction {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : SampleDomain → (Fin (L.n + 1) → ZMod m), Uniform2 E ∧
      prob (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ project2 m (L.smallCoordinates c k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + 2 * m / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, hNondegE5, hESpec11⟩ := exists_nondegenerate_chain_approx L.n k m hk (L.q₀ : ℤ) c (L.extendedLift L.R) (L.smallCoordinates c k)
    (fun j => if j < L.n then (m : ℝ) / L.stepModulus j else (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.stepModulus j, inferInstance, L.X j, L.nondegenerate_X hjn, by simp [extendedLift, hjn], by simp [hjn]⟩
      · exact ⟨(L.q₀ : ℕ) ^ L.b₁, inferInstance, L.R, L.nondegenerate_R, by simp [extendedLift, hjn],
          by simp [hjn]⟩)
    (fun j hj => L.indep_extendedLift_suffix L.R L.nondegenerate_xTuple_R hj)
    (fun j hj => by simp [smallCoordinates, extendedLift, hj, show j < L.n by omega])
    (fun hUpper13 => by simp [smallCoordinates, extendedLift, show ¬ L.n < k by omega])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (FiniteProbability.prob_congr fun ω => ?_)) (L.small_recursion_failure_le hc hjn)
      have e1 : L.smallCoordinates c k j = L.small (L.scaledTop c) j := by
        simp [smallCoordinates, show ¬ j < k by omega, show j ≠ L.n by omega]
      have e2 : L.extendedLift L.R j = lift2 (L.X j) := by simp [extendedLift, hjn]
      have hExpEqPow2 : (if j + 1 = L.n then c * L.smallCoordinates c k L.n ω else L.smallCoordinates c k (j + 1) ω) =
          L.small (L.scaledTop c) (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, h1, small_at_n]
          simp [smallCoordinates, scaledTop, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [smallCoordinates, show ¬ j + 1 < k by omega, h1]
      rw [e1, e2, hExpEqPow2])
  refine ⟨E, hNondegE5, le_trans hESpec11 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hR : (0 : ℝ) ≤ (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
  have hε : ∀ i ∈ (Finset.univ : Finset (Fin L.n)), (m : ℝ) / L.stepModulus i ≤ m / L.B₀ := fun i _ =>
    div_le_div_of_nonneg_left (by positivity) L.B0_pos (L.B0_le_iteratedBound i)
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  have h3 : 2 * (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ = 2 * ((m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by ring
  rw [h1, h2, h3]
  have hX : (0 : ℝ) ≤ (L.n : ℝ) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hB, hR, hu]
end LevelData
end ZeroEstimates
