/- Reading edition
Decomposes jointly nondegenerate residue vectors into independent lower and upper digit
parts with rare decoding failures, and identifies gathered reductions of Galois-shifted
lifts with a real frame map.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.R.ResidueSplitApproximation
public import P.ZeroEstimates.M.ModularBasisEvaluationMap

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_joint_residue_decomposition {σ : Type} [Fintype σ] [DecidableEq σ] {D : Type} [Fintype D] [DecidableEq D]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {m : ℕ} [NeZero m]
    {Z : SampleDomain → (α : σ) → ResidueVector D (q α)} {X' : SampleDomain → (α : σ) → ResidueVector D (q' α)} (hU : Uniform2 (pair2 Z X'))
    (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ targetType : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (targetType α)) (_ : ∀ α, DecidableEq (targetType α)) (_ : ∀ α, Nonempty (targetType α))
      (dec : (α : σ) → ResidueVector D m × Θ α → ResidueVector D (q α)) (decodeAux : (α : σ) → ResidueVector D m × targetType α → ResidueVector D (q' α))
      (F F' : SampleDomain → σ → ResidueVector D m) (Q : SampleDomain → (α : σ) → Θ α) (Q' : SampleDomain → (α : σ) → targetType α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (decodeAux α)) ∧
        (∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        (∀ α e θ j, (((decodeAux α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        Uniform2 (pair2 (pair2 F Q) (pair2 F' Q')) ∧
        (∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ Fintype.card D * (m : ℝ) / q α) ∧
        (∀ α, prob (fun o => X' o α ≠ decodeAux α (F' o α, Q' o α)) ≤ Fintype.card D * (m : ℝ) / q' α) := by
  classical
  let qProd : σ × D → ℕ := fun k => q k.1
  let qPrimeProd : σ × D → ℕ := fun k => q' k.1
  have : ∀ k, NeZero (qProd k) := fun k => inferInstanceAs (NeZero (q k.1))
  have : ∀ k, NeZero (qPrimeProd k) := fun k => inferInstanceAs (NeZero (q' k.1))
  let zProd : SampleDomain → (k : σ × D) → ZMod (qProd k) := fun o k => Z o k.1 k.2
  let xPrimeProd : SampleDomain → (k : σ × D) → ZMod (qPrimeProd k) := fun o k => X' o k.1 k.2
  let e : (((α : σ) → ResidueVector D (q α)) × ((α : σ) → ResidueVector D (q' α))) ≃
      (((k : σ × D) → ZMod (qProd k)) × ((k : σ × D) → ZMod (qPrimeProd k))) :=
    { toFun := fun x => (fun k => x.1 k.1 k.2, fun k => x.2 k.1 k.2)
      invFun := fun y => (fun α j => y.1 (α, j), fun α j => y.2 (α, j))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUf : Uniform2 (pair2 zProd xPrimeProd) := by
    convert Locality.nondegenerate_comp_equiv hU e using 1
  obtain ⟨CompatibleTransport, hFSpec5, qMap, hQSpec6, hNondegFQ, hPower, hDep⟩ :=
    Split2.exists_digit_split (σ := σ × D) (q := qProd) (q' := qPrimeProd) hUf (m := m) (fun k => hm k.1) (fun k => hm' k.1)
  have hlt : ∀ {N : ℕ} (a : ZMod m) (t : Fin (N / m)), a.val + m * (t : ℕ) < N := by
    intro N a t
    have ha : a.val < m := ZMod.val_lt a
    have ht : (t : ℕ) + 1 ≤ N / m := t.isLt
    have h1 : m * ((t : ℕ) + 1) ≤ m * (N / m) := Nat.mul_le_mul_left m ht
    have h2 : m * (N / m) ≤ N := Nat.mul_div_le N m
    nlinarith
  let combineCopies : ∀ {N : ℕ}, ResidueVector D m × (D → Fin (N / m)) → ResidueVector D N :=
    fun p j => (((p.1 j).val + m * (p.2 j : ℕ) : ℕ) : ZMod _)
  have hCombineCopiesVal : ∀ {N : ℕ} (p : ResidueVector D m × (D → Fin (N / m))) (j : D),
      (combineCopies p j).val = (p.1 j).val + m * (p.2 j : ℕ) := by
    intro N p j
    exact ZMod.val_cast_of_lt (hlt (p.1 j) (p.2 j))
  have hCombineCopiesVal2 : ∀ {N : ℕ} (p : ResidueVector D m × (D → Fin (N / m))) (j : D),
      (((combineCopies p j).val : ℕ) : ZMod m) = p.1 j := by
    intro N p j
    rw [hCombineCopiesVal]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hinj : ∀ {N : ℕ}, Function.Injective (combineCopies (N := N)) := by
    intro N p p' h
    have hj : ∀ j, (p.1 j).val + m * (p.2 j : ℕ) = (p'.1 j).val + m * (p'.2 j : ℕ) := by
      intro j
      rw [← hCombineCopiesVal p j, ← hCombineCopiesVal p' j, h]
    have hm0 : 0 < m := NeZero.pos m
    have hFirstValsEq : ∀ j, (p.1 j).val = (p'.1 j).val := by
      intro j
      have h1 := congrArg (· % m) (hj j)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
      exact h1
    have hSecondValsEq : ∀ j, (p.2 j : ℕ) = (p'.2 j : ℕ) := by
      intro j
      have h1 := hj j
      rw [hFirstValsEq j] at h1
      exact Nat.eq_of_mul_eq_mul_left hm0 (by omega)
    exact Prod.ext (funext fun j => ZMod.val_injective _ (hFirstValsEq j)) (funext fun j => Fin.ext (hSecondValsEq j))
  have hpos : ∀ {N : ℕ}, m ≤ N → Nonempty (Fin (N / m)) := fun {N} h =>
    ⟨⟨0, Nat.div_pos h (NeZero.pos m)⟩⟩
  have hex : ∀ (A : D → SampleDomain → Prop), prob (fun o => ∃ j, A j o) ≤ ∑ j, prob (A j) := by
    intro A
    have hs : {o | ∃ j, A j o} = ⋃ j ∈ (Finset.univ : Finset D), {o | A j o} := by ext; simp
    show pairConsistencyIndicator.real {o | ∃ j, A j o} ≤ ∑ j, pairConsistencyIndicator.real {o | A j o}
    rw [hs]
    exact measureReal_biUnion_finset_le _ _
  have hCombineCopiesSpec : ∀ {N : ℕ} [NeZero N] (z : ResidueVector D N) (p : ResidueVector D m × (D → Fin (N / m))),
      z ≠ combineCopies p → ∃ j, ((z j).val : ℤ) ≠ ((p.1 j).val : ℤ) + (m : ℤ) * ((p.2 j : ℕ) : ℤ) := by
    intro N _ z p hCombined
    by_contra hc
    push Not at hc
    apply hCombined
    funext j
    have h1 : (z j).val = (combineCopies p j).val := by
      rw [hCombineCopiesVal]
      exact_mod_cast hc j
    exact ZMod.val_injective _ h1
  have hsum : ∀ (N : ℕ) (r : D → ℝ), (∀ j, r j ≤ (m : ℝ) / N) →
      ∑ j, r j ≤ Fintype.card D * (m : ℝ) / N := by
    intro N r hr
    calc ∑ j, r j ≤ ∑ _j : D, (m : ℝ) / N := Finset.sum_le_sum fun j _ => hr j
      _ = Fintype.card D * (m : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  let e2 : (((σ × D → ZMod m) × ((k : σ × D) → Fin (qProd k / m))) ×
        ((σ × D → ZMod m) × ((k : σ × D) → Fin (qPrimeProd k / m)))) ≃
      (((σ → ResidueVector D m) × ((α : σ) → D → Fin (q α / m))) ×
        ((σ → ResidueVector D m) × ((α : σ) → D → Fin (q' α / m)))) :=
    { toFun := fun x => ((fun α j => x.1.1 (α, j), fun α j => x.1.2 (α, j)),
        (fun α j => x.2.1 (α, j), fun α j => x.2.2 (α, j)))
      invFun := fun y => ((fun k => y.1.1 k.1 k.2, fun k => y.1.2 k.1 k.2),
        (fun k => y.2.1 k.1 k.2, fun k => y.2.2 k.1 k.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α => D → Fin (q α / m), fun α => D → Fin (q' α / m), fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm α)).some⟩, fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm' α)).some⟩, fun α => combineCopies, fun α => combineCopies,
    fun o α j => CompatibleTransport o (α, j), fun o α j => hFSpec5 o (α, j), fun o α j => qMap o (α, j),
    fun o α j => hQSpec6 o (α, j), fun α => hinj, fun α => hinj, fun α e θ j => hCombineCopiesVal2 (e, θ) j,
    fun α e θ j => hCombineCopiesVal2 (e, θ) j, ?_, fun α => ?_, fun α => ?_⟩
  · convert Locality.nondegenerate_comp_equiv hNondegFQ e2 using 1
  · refine (measureReal_mono fun o ho => hCombineCopiesSpec _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact hPower (α, j)
  · refine (measureReal_mono fun o ho => hCombineCopiesSpec _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact hDep (α, j)

theorem gather_lift_eq_realFrame (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) {q : ℕ} (x : ResidueVector w.D q)
    (e : ResidueVector w.D ((P : ℕ) ^ n)) (hx : ∀ j, (((x j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (τ' : L ≃ₐ[ℚ] L) :
    w.evalOrZero P n (τ' • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) x) =
      evalBasisCoords (w.galoisConjugateBasis 1) (fun τ'' => (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ''))
        e τ' := by
  have hrd : ∀ a, w.evalOrZero P n a = w.reduction_exists P hP n a := fun a => by rw [Setup2.evalOrZero, dite_cond_eq_true (eq_true hP)]; rfl
  rw [hrd]
  simp only [evalBasisCoords, ZeroEstimates.Field.lift2, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
    Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm τ' (((x j).val : ℤ)), map_zsmul, zsmul_eq_mul, Int.cast_natCast, hx j]

end ZetaTheory.GridApproximation
