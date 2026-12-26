/- Reading edition
Counts coordinate fibers to compute uniform probabilities, finds a unit basis image, and
proves near-residue predicates are monotone, nondegenerate, nearly unique and exist via
reduction.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality ZeroEstimates.Field

namespace Pigeonhole3

private theorem card_filter_of_constant_fibre_card {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) [∀ t y, Decidable (F t y)] (K : ℕ)
    (hK : ∀ y, (Finset.univ.filter fun t => F t y).card = K) :
    (Finset.univ.filter fun x : D → ZMod q => F (x j) (fun i => x i)).card =
      K * Fintype.card ({i // i ≠ j} → ZMod q) := by
  have he : (∑ x : D → ZMod q, if F (x j) (fun i => x i) then 1 else 0) =
      ∑ p : ZMod q × ({i // i ≠ j} → ZMod q), if F p.1 p.2 then 1 else 0 :=
    Fintype.sum_equiv (Equiv.piSplitAt j fun _ => ZMod q) _ _ (fun x => rfl)
  rw [Finset.card_filter, he, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.card_filter, hK, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private theorem card_zmod_functions_split_coord {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D) :
    Fintype.card (D → ZMod q) = q * Fintype.card ({i // i ≠ j} → ZMod q) := by
  rw [Fintype.card_congr (Equiv.piSplitAt j fun _ => ZMod q), Fintype.card_prod, ZMod.card]

private theorem prob_of_constant_coord_prob {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) (K : ℕ)
    (hK : ∀ y, FiniteEntropy.prob (fun t => F t y) = (K : ℝ) / q) :
    FiniteEntropy.prob (fun x : D → ZMod q => F (x j) (fun i => x i)) = (K : ℝ) / q := by
  classical
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hK' : ∀ y, (Finset.univ.filter fun t => F t y).card = K := by
    intro y
    have h := hK y
    simp only [FiniteEntropy.prob, ZMod.card] at h
    rw [div_left_inj' hq] at h
    exact_mod_cast h
  have h1 := card_filter_of_constant_fibre_card j F K hK'
  have hC : (0 : ℝ) < Fintype.card ({i // i ≠ j} → ZMod q) := by exact_mod_cast Fintype.card_pos
  simp only [FiniteEntropy.prob]
  rw [card_zmod_functions_split_coord j]
  rw [h1]
  push_cast
  field_simp

private theorem exists_basis_unit_image {O : Type} [CommRing O] [Nontrivial O] {D : Type} [Fintype D]
    (b : Module.Basis D ℤ O) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (ρ : O →+* ZMod (p ^ n)) :
    ∃ j, IsUnit (ρ (b j)) := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ := b.index_nonempty
    haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact ⟨j, isUnit_of_subsingleton _⟩
  · let π : ZMod (p ^ n) →+* ZMod p := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
    have hex : ∃ j, π (ρ (b j)) ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : π (ρ 1) = 0 := by
        rw [← b.sum_repr 1, map_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_zsmul, map_zsmul, h j, smul_zero]
      rw [map_one, map_one] at h1
      exact one_ne_zero h1
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    have hx : (((ρ (b j)).val : ℕ) : ZMod (p ^ n)) = ρ (b j) := ZMod.natCast_zmod_val _
    have hnd : ¬ p ∣ (ρ (b j)).val := by
      intro hd
      apply hj
      rw [← hx, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [← hx, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd).symm

end Pigeonhole3

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nearResidues.mono {w : Setup2 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} {V : SampleDomain → 𝓞 L} (h : w.nearResidues P n τ E V) (hτ : τ ≤ τ') :
    w.nearResidues P n τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem nearResidues.exists_uniform_multiplier_of_lifts {w : Setup2 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} {V : SampleDomain → 𝓞 L} (h : w.nearResidues P n τ E V) : Uniform2 E :=
  h.1

theorem nearResidues.disagreement_le_add2 {w : Setup2 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E E' : SampleDomain → ZMod ((P : ℕ) ^ n)} {V : SampleDomain → 𝓞 L} (h : w.nearResidues P n τ E V) (h' : w.nearResidues P n τ' E' V) :
    prob (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.primePowerReduction P n (V o)} ∪ {o | E' o ≠ w.primePowerReduction P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc prob (fun o => E o ≠ E' o) = pairConsistencyIndicator.real {o | E o ≠ E' o} := rfl
    _ ≤ pairConsistencyIndicator.real ({o | E o ≠ w.primePowerReduction P n (V o)} ∪ {o | E' o ≠ w.primePowerReduction P n (V o)}) := measureReal_mono hsub
    _ ≤ pairConsistencyIndicator.real {o | E o ≠ w.primePowerReduction P n (V o)} + pairConsistencyIndicator.real {o | E' o ≠ w.primePowerReduction P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem exists_nondegenerate_mod_approx2 (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n),
      w.nearResidues P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun o => lift2 (w.galoisConjugateBasis β) (X o)) := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  set m := (P : ℕ) ^ n with hmEq2
  set b := w.galoisConjugateBasis β
  set ρ := w.reduction_exists P hP n
  have hrd : ∀ a, w.primePowerReduction P n a = ρ a := fun a => by rw [Setup2.primePowerReduction, dif_pos hP]; rfl
  obtain ⟨j, hu⟩ := Pigeonhole3.exists_basis_unit_image b (P : ℕ) n ρ
  set u := ρ (b j)
  let g : ({i // i ≠ j} → ZMod q) → ZMod m := fun y => ∑ i, ((y i).val : ZMod m) * ρ (b i)
  have hRhoLiftEq : ∀ x : ResidueVector w.D q, ρ (ZeroEstimates.Field.lift2 b x) = ((x j).val : ZMod m) * u + g (fun i => x i) := by
    intro x
    simp only [ZeroEstimates.Field.lift2, map_sum, g]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun c => ρ (((x c).val : ℤ) • b c)) j]
    simp only [map_zsmul, zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast, u]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, hZNondeg, hIndepZX⟩ := exists_nondegenerate_indep (ZMod m) hX.1
  have hXZ : Indep X Z := hIndepZX.symm
  set k := q / m with hk
  have hKMLeQ : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : SampleDomain → ZMod m := fun o => if B (X o j) then Z o else ρ (ZeroEstimates.Field.lift2 b (X o))
  have hCardB : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have hCardResidueOffB : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 hKMLeQ
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have hBProb : prob (fun o => B (X o j)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [prob_uniform_pred hX (fun x => B (x j))]
    refine Pigeonhole3.prob_of_constant_coord_prob j (fun t _ => B t) (q - k * m) (fun _ => ?_)
    rw [FiniteEntropy.prob, ZMod.card]
    congr 2
    convert hCardB
  have hGoodFiberProb : ∀ c : ZMod m, prob (fun o => ¬ B (X o j) ∧ ρ (ZeroEstimates.Field.lift2 b (X o)) = c) = (k : ℝ) / q := by
    intro c
    have hFiberEventEq : (fun o => ¬ B (X o j) ∧ ρ (ZeroEstimates.Field.lift2 b (X o)) = c) =
        fun o => (fun x : ResidueVector w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c) (X o) := by
      funext o
      simp only [hRhoLiftEq]
    rw [hFiberEventEq]
    refine (prob_uniform_pred hX
      (fun x : ResidueVector w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c)).trans ?_
    refine Pigeonhole3.prob_of_constant_coord_prob j (fun t y => ¬ B t ∧ (t.val : ZMod m) * u + g y = c) k (fun y => ?_)
    have hiff : ∀ t : ZMod q, (¬ B t ∧ (t.val : ZMod m) * u + g y = c) ↔
        (¬ B t ∧ (t.val : ZMod m) = (c - g y) * ↑hu.unit⁻¹) := by
      intro t
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        rw [← h, add_sub_cancel_right, mul_assoc, IsUnit.mul_val_inv, mul_one]
      · intro h
        rw [h, mul_assoc, IsUnit.val_inv_mul, mul_one, sub_add_cancel]
    have hc := hCardResidueOffB ((c - g y) * ↑hu.unit⁻¹)
    rw [FiniteEntropy.prob, ZMod.card]
    congr 2
    rw [← hc]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff t
  have hloc : Loc E := (hX.1.pair2 hZNondeg.1).of_determined fun o o' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {o | E o = c} =
        {o | B (X o j) ∧ Z o = c} ∪ {o | ¬ B (X o j) ∧ ρ (ZeroEstimates.Field.lift2 b (X o)) = c} := by
      ext o
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X o j) <;> simp [hb]
    have hdisj : Disjoint {o | B (X o j) ∧ Z o = c} {o | ¬ B (X o j) ∧ ρ (ZeroEstimates.Field.lift2 b (X o)) = c} := by
      rw [Set.disjoint_left]
      intro o h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {o | ¬ B (X o j) ∧ ρ (ZeroEstimates.Field.lift2 b (X o)) = c} :=
      measurableSet_of_loc (hX.1.of_determined (determined_comp X fun x => ¬ B (x j) ∧ ρ (ZeroEstimates.Field.lift2 b x) = c))
    have hind := prob_and_eq_mul_of_indep hXZ (fun x => B (x j)) (fun z => z = c)
    have hZc := hZNondeg.2 c
    calc prob (fun o => E o = c) = pairConsistencyIndicator.real {o | E o = c} := rfl
      _ = pairConsistencyIndicator.real {o | B (X o j) ∧ Z o = c} + pairConsistencyIndicator.real {o | ¬ B (X o j) ∧ ρ (ZeroEstimates.Field.lift2 b (X o)) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = prob (fun o => B (X o j)) * prob (fun o => Z o = c) +
          prob (fun o => ¬ B (X o j) ∧ ρ (ZeroEstimates.Field.lift2 b (X o)) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [hBProb, hZc, hGoodFiberProb c, ZMod.card, Nat.cast_sub hKMLeQ, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {o | E o ≠ w.primePowerReduction P n (ZeroEstimates.Field.lift2 b (X o))} ⊆ {o | B (X o j)} := by
      intro o ho
      by_contra hb
      apply ho
      have hb' : ¬ B (X o j) := hb
      simp only [E, if_neg hb', hrd]
    calc prob (fun o => E o ≠ w.primePowerReduction P n (ZeroEstimates.Field.lift2 b (X o))) = pairConsistencyIndicator.real {o | E o ≠ w.primePowerReduction P n (ZeroEstimates.Field.lift2 b (X o))} := rfl
      _ ≤ pairConsistencyIndicator.real {o | B (X o j)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := hBProb
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end Setup2

end ZeroEstimates.Field.Quantitative2
