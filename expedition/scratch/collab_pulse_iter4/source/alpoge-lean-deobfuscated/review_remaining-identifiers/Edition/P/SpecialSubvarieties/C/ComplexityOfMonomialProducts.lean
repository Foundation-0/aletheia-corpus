/- Reading edition
Proves complexity bounds are monotone and congruent, and that product sets built from
monomials and shared parameters stay within one further iterate of the bound.
-/

import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.MixedShimura.W.WeightedMonomialsAndQuadraticGradings

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
namespace ShimuraComponentBounds.Morphism3
open PureShimuraBounds2 PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight
open Siegel2 (NonzeroScalarProportional)
open MixedShimura2.C (projectively_equivalent_symm)
variable {κ κ₂ ι : Type} {n n' m m' m₂ Z : ℕ}

theorem A_A_eq_add (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem bracket2 {π₁ : κ₂ → κ} {π₂ : κ₂ → ι} {a a' : κ → ℂ} {b b' : ι → ℂ} {u : ι} (unitaryLieAlgebra : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
    (h : NonzeroScalarProportional (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : NonzeroScalarProportional a a' := by
  obtain ⟨s, -, e⟩ := projectively_equivalent_symm h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := unitaryLieAlgebra k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact projectively_equivalent_symm ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem complexInvariant_congr_mono {α : Type} [FiniteCoords ℂ α] {S S' : α → Prop} (h : coeffBound2 Z S) (l : Z ≤ n) (e : ∀ w, S' w ↔ S w) : coeffBound2 n S' :=
  P.predicate_bound_mono (fun _ _ _ _ q k => (e _).2 (h _ _ _ _ q ((e _).1 k))) l
variable (z : ScaleAtLeast65536 Z)
include z
theorem ofReal_dotProduct (l : n ≤ Z) {a b : Fin n → ℂ} (u : ∀ i, flagWeightsSatisfy Z (a i)) (v : ∀ i, flagWeightsSatisfy Z (b i)) : flagWeightsSatisfy (A 1 Z) (∑ i, a i * b i) :=
  have : levelPowerOperator (hFrame7 z) n 0 := ⟨l⟩
  have : smallCols ℂ (hFrame7 z) a 0 := ⟨fun i => u i.1⟩
  have : smallCols ℂ (hFrame7 z) b 0 := ⟨fun i => v i.1⟩
  have := K.degreeBlock (K := ℂ) (hFrame7 z) 99 (b := ∑ i, a i * b i)
  alg_bound_mono (this ()) (double_ack_level_le_ack_six z 99)
theorem presentedSubmodule (l : n ≤ Z) {b : ι → Fin n → ℂ} {t : ι → ℂ} {s : Fin n → ℂ} (u : ∀ p i, flagWeightsSatisfy Z (b p i)) (v : ∀ p, flagWeightsSatisfy Z (t p))
    (h : ∀ x, (∀ p, ∑ i, x i * b p i = t p) ↔ x = s) (i) : flagWeightsSatisfy (A 4 Z) (s i) := by
  have : levelPowerOperator (hFrame7 z) n 0 := ⟨l⟩
  have : ∀ p, smallCols ℂ (hFrame7 z) (b p) 0 := fun p => ⟨fun i => u p i.1⟩
  have : ∀ p, smallCols ℂ (hFrame7 z) (t p) 0 := fun p => ⟨fun _ => v p⟩
  have d : coeffBound2 (A 1 Z) fun x : Unit × (Fin n → ℂ) => ∀ p, ∑ i, x.2 i * b p i = t p := predicate_bound_ack_six z
  have c : lexKey ℂ (Fin n → ℂ) ≤ A 1 Z := le_ack_six_of_scale_bound z _
  have r : firstRadius ℂ (A 2 (A 1 Z)) () s := ((everyAtom.complex_fiber_witnesses Unit _ _ ((hcLe3 z).exists_model_with_given_periods 1) (Nat.zero_le _) c _ d () () s ((h s).2 rfl)).2
    ((Set.countable_singleton s).mono fun x e => (h x).1 e)).1
  rw [A_A_eq_add] at r
  have q : hasBoundedCoords ℂ (A 1 (A 3 Z)) s := everyAtom.coordinate_height_transfer.1 Unit _ _ ((hcLe3 z).exists_model_with_given_periods 3) (Nat.zero_le _) (c.trans (ShimuraComponentBounds.ackIterate_mono (by omega) Z)) _ _ (·.elim) r
  rw [A_A_eq_add] at q
  exact q (i, ())
theorem complexInvariant_monomial_product [Fintype κ] [Fintype κ₂] (π₁ π₂ : κ₂ → κ) (α : Fin n → κ → ℕ) (α' : Fin n' → κ → ℕ) {S : (κ₂ × Fin m₂ → ℂ) → Prop}
    {G : (Fin m₂ → ℂ) × (Fin m → ℂ) → Prop} {G' : (Fin m₂ → ℂ) × (Fin m' → ℂ) → Prop}
    (l : Fintype.card κ ≤ Z ∧ Fintype.card κ₂ ≤ Z ∧ n ≤ Z ∧ n' ≤ Z ∧ m ≤ Z ∧ m' ≤ Z ∧ m₂ ≤ Z) (a : ∀ i k, α i k ≤ Z) (a' : ∀ i k, α' i k ≤ Z)
    (s : coeffBound2 Z S) (g : coeffBound2 Z G) (g' : coeffBound2 Z G') : coeffBound2 (A 1 Z) fun w : (Fin n × Fin m → ℂ) × (Fin n' × Fin m' → ℂ) =>
      ∃ (c c' : κ → ℂ) (η : Fin m₂ → ℂ) (t : Fin m → ℂ) (t' : Fin m' → ℂ), S (fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧ G (η, t) ∧ G' (η, t') ∧
        (∀ i, w.1 i = (∏ k, c k ^ α i.1 k) * t i.2) ∧ ∀ i, w.2 i = (∏ k, c' k ^ α' i.1 k) * t' i.2 := by
  obtain ⟨l1, hRoutingLower, hIndexCount, hCostLe, hOverflowLe, hHSucc, hBLeT⟩ := l
  have : levelPowerOperator (hFrame7 z) (Fintype.card κ) 0 := ⟨l1⟩
  have : levelPowerOperator (hFrame7 z) (Fintype.card κ₂) 0 := ⟨hRoutingLower⟩
  have : levelPowerOperator (hFrame7 z) n 0 := ⟨hIndexCount⟩
  have : levelPowerOperator (hFrame7 z) n' 0 := ⟨hCostLe⟩
  have : levelPowerOperator (hFrame7 z) m 0 := ⟨hOverflowLe⟩
  have : levelPowerOperator (hFrame7 z) m' 0 := ⟨hHSucc⟩
  have : levelPowerOperator (hFrame7 z) m₂ 0 := ⟨hBLeT⟩
  have : ∀ i k, levelPowerOperator (hFrame7 z) (α i k) 0 := fun i k => ⟨a i k⟩
  have : ∀ i k, levelPowerOperator (hFrame7 z) (α' i k) 0 := fun i k => ⟨a' i k⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 z) s).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 z) g).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 z) g').comp
  exact predicate_bound_ack_six z
theorem card_le_A_one {g r M : ℕ} (a : g ≤ Z) (b : r ≤ Z) (c : M ≤ Z) : Fintype.card (MixedShimura2.PreservesUpper g r M) ≤ A 1 Z :=
  have : levelPowerOperator (hFrame7 z) g 0 := ⟨a⟩
  have : levelPowerOperator (hFrame7 z) r 0 := ⟨b⟩
  have : levelPowerOperator (hFrame7 z) M 0 := ⟨c⟩
  (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul (Fintype.card_option.trans_le (Nat.succ_le_succ
    ((Fintype.card_subtype_le _).trans_eq (by simp)))) (by simp)).trans (le_ack_six_of_scale_bound z ((r * r + 1) * M ^ (g + g))))

end ShimuraComponentBounds.Morphism3
