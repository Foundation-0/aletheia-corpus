module

public import AbcConjecture.Foundations.Tiling.Pencil
public import AbcConjecture.Foundations.Tiling.PencilLaws.LimitRankFunction
public import AbcConjecture.Foundations.Tiling.WeightedTensors.AttachedFactor

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PencilProducts
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem link_mul_T (t : End B) (u : End A) (t' : End B') (u' : End A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (link s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem tot_link_mul (t : End B) (u : End A) (t' : End B') (u' : End A') (K) (z) :
    (link s (t.mul t') (u.mul u') K).tot z =
      (t.tot (fun l => z (.inl (.inl l))) + u.tot fun l => z (.inr (.inl l))) +
        (t'.tot (fun l => z (.inl (.inr l))) + u'.tot fun l => z (.inr (.inr l))) :=
  (tot_link ..).trans ((congrArg₂ (· + ·) (End.tot_mul ..) (End.tot_mul ..)).trans (add_add_add_comm ..))

private theorem tot_mul_link (t : End B) (u : End A) (t' : End B') (u' : End A') (k k') (z) :
    ((link s t u k).mul (link s t' u' k')).tot z =
      (t.tot (fun l => z (.inl (.inl l))) + u.tot fun l => z (.inl (.inr l))) +
        (t'.tot (fun l => z (.inr (.inl l))) + u'.tot fun l => z (.inr (.inr l))) :=
  (WeightedValue.tot_mul ..).trans (congrArg₂ (· + ·) (tot_link ..) (tot_link ..))

theorem ex_link_mul (t : End B) (u : End A) (t' : End B') (u' : End A') (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (link s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (link s t u k).ex F G * (link s t' u' k').ex F G := by
  rw [← WeightedPlacedTensor.ex_mul]
  refine WeightedPlacedTensor.ex_eq_of_img F G ?_ ?_
  · refine WeightedPlacedTensor.Img.of_reads (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact link_mul_T s t u t' u' k k' z
    · rw [tot_link_mul, tot_mul_link]
      rfl
  · refine WeightedPlacedTensor.Img.of_reads (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((link_mul_T ..).trans rfl)
    · rw [tot_link_mul, tot_mul_link]
      rfl

theorem exp_log_card_prod [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem ex_pair_of_isEmpty [IsEmpty A] (t u : End A) : (pair s t u).ex F G = 0 :=
  WeightedPlacedTensor.ex_of_zero F G (funext fun _ => Fintype.sum_empty _)

theorem pair_eq (t u : End A) :
    pair s t u = (link s t u fun β α => chi (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem pencil_eq {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → End A) (a : ι → End A) (m : Matrix κ ι ℚ) :
    pencil s b a m = (link s (End.blk b) (End.blk a) fun β α => chi (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (link s (End.blk b) (End.blk a) k).up _) (funext₂ fun _ _ => ite_eq_chi_mul _)

theorem ex_pair_mul (t u : End A) (t' u' : End B) :
    (pair s (t.mul t') (u.mul u')).ex F G = (pair s t u).ex F G * (pair s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [ex_pair_of_isEmpty, ex_pair_of_isEmpty, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [ex_pair_of_isEmpty, ex_pair_of_isEmpty F s G t', mul_zero]
  simp only [pair_eq, WeightedPlacedTensor.ex_up, exp_log_card_prod, Prod.ext_iff, chi_and]
  rw [ex_link_mul F s G t u t' u' (fun β α => chi (β = α)) fun β α => chi (β = α), mul_mul_mul_comm]

theorem ex_pi (Y : P → WeightedPlacedTensor) : (WeightedValue.pi Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [WeightedPlacedTensor.ex_of_ne_zero F G (WeightedValue.pi_ne_zero h), WeightedPlacedTensor.ex_of_ne_zero F G (h _), WeightedValue.value_pi_eq_sum F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (WeightedPlacedTensor.ex_of_zero F G (not_not.1 hp))]
    exact WeightedPlacedTensor.ex_of_zero F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, End (ℬ p)) (u : ∀ p, End (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem link_pi_T (z) : (link s (End.pi t) (End.pi u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem tot_link_pi (K) (z) : (link s (End.pi t) (End.pi u) K).tot z =
    ∑ p, ((t p).tot (fun l => z (.inl ⟨p, l⟩)) + (u p).tot fun l => z (.inr ⟨p, l⟩)) :=
  (tot_link ..).trans ((congrArg₂ (· + ·) (End.tot_pi ..) (End.tot_pi ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem tot_pi_link (z) : (WeightedValue.pi fun p => link s (t p) (u p) (k p)).tot z =
    ∑ p, ((t p).tot (fun l => z ⟨p, .inl l⟩) + (u p).tot fun l => z ⟨p, .inr l⟩) :=
  (WeightedValue.tot_pi ..).trans (sum_congr rfl fun _ _ => tot_link ..)

theorem ex_link_pi : (link s (End.pi t) (End.pi u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (link s (t p) (u p) (k p)).ex F G := by
  rw [← ex_pi]
  refine WeightedPlacedTensor.ex_eq_of_img F G ?_ ?_
  · refine WeightedPlacedTensor.Img.of_reads (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact link_pi_T s t u k z
    · rw [tot_link_pi, tot_pi_link]
      rfl
  · refine WeightedPlacedTensor.Img.of_reads (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((link_pi_T ..).trans rfl)
    · rw [tot_link_pi, tot_pi_link]
      rfl

theorem exp_log_card_pi (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem ex_pair_pi (t u : ∀ p, End (𝒜 p)) :
    (pair s (End.pi t) (End.pi u)).ex F G = ∏ p, (pair s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [pair_eq, WeightedPlacedTensor.ex_up, exp_log_card_pi s G h, funext_iff, chi_forall, prod_mul_distrib]
    rw [ex_link_pi F s G t u fun _ β α => chi (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [ex_pair_of_isEmpty, prod_eq_zero (mem_univ p) (ex_pair_of_isEmpty ..)]

end AbcFoundations.Tiling.PencilProducts
