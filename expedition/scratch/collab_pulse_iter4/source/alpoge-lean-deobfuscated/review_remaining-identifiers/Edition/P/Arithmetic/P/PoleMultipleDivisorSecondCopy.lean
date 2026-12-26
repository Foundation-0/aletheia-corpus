/- Reading edition
Repeats the construction of the divisor n times the pole part of y with its degree and
approximation lemmas, then uses them to prove a further pole space statement.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial
open scoped NNReal Classical

section TranscendenceBounds

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

def poleMultipleDivisor2 (n : ℕ) (y : K) : Divisor2 L K :=
  Divisor2.ofFunctionOrZero fun P : Place5 L K => -((n : ℤ) * min 0 (P.order3 y))

theorem poleMultipleDivisor_apply2 (hC : FunctionFieldInputs) {y : K} (hy : y ≠ 0) (n : ℕ) (P : Place5 L K) :
    poleMultipleDivisor2 n y P = -((n : ℤ) * min 0 (P.order3 y)) := by
  unfold poleMultipleDivisor2
  refine Divisor2.assemble_apply _ ((hC.finiteSupport2 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem mem_poleMultipleSpace_iff (hC : FunctionFieldInputs) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ riemannRochSpace2 L (poleMultipleDivisor2 n y) ↔ ∀ P : Place5 L K, P.OrderAtLeast3 ((n : ℤ) * min 0 (P.order3 y)) q := by
  rw [hC.spaceMono L K]
  simp only [poleMultipleDivisor_apply2 hC hy, neg_neg]

theorem divisor_support_subset2 (hC : FunctionFieldInputs) {y : K} (hy : y ≠ 0) :
    (principalDivisor L y).support ⊆ (hC.finiteSupport2 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, principal_divisor_apply2 hC.finiteSupport2 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem degree_poleMultipleDivisor2 (hC : FunctionFieldInputs) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (poleMultipleDivisor2 n y : Divisor2 L K).indexWeight = n * (principalDivisor L y).poleDegree := by
  have hE : (poleMultipleDivisor2 n y : Divisor2 L K).support ⊆ (hC.finiteSupport2 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, poleMultipleDivisor_apply2 hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold Divisor2.indexWeight Divisor2.poleDegree
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (divisor_support_subset2 hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [poleMultipleDivisor_apply2 hC hy, principal_divisor_apply2 hC.finiteSupport2 hy]
  rcases le_total (P.order3 y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem exists_pole_of_nonconstant3 (hC : FunctionFieldInputs) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : Place5 L K, Q.order3 y < 0 ∧ 1 ≤ (principalDivisor L y).poleDegree := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := exists_pole_of_nonconstant hC hy
  have hQ' : Q.order3 y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold Divisor2.poleDegree
  rw [Finsupp.sum_of_support_subset _ (divisor_support_subset2 hC hy0) _ (fun _ _ => by simp)]
  have hQMem : Q ∈ (hC.finiteSupport2 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(principalDivisor L y Q)) := by
        rw [principal_divisor_apply2 hC.finiteSupport2 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(principalDivisor L y P))) (fun P _ => le_max_left _ _) hQMem

theorem exists_approx_in_pole_space (hC : FunctionFieldInputs) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (Place5 L K)) (hT : ∀ P ∈ T, P.OrderAtLeast3 0 y) (h : Place5 L K → K) (hh : ∀ P : Place5 L K, P.OrderAtLeast3 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.OrderAtLeast3 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : Place5 L K, P.OrderAtLeast3 ((n : ℤ) * min 0 (P.order3 y)) f := by
  obtain ⟨Q, hQ, -⟩ := exists_pole_of_nonconstant3 hC hy
  have hQNotMem : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.weightEnergy L K T Q h (fun _ => 1) hQNotMem
  refine ⟨f, (-(Q.order3 f)).toNat, hf1, fun n hn P => ?_⟩
  have hMinNonpos : (n : ℤ) * min 0 (P.order3 y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.order3 y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.order3 y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.order3 f)).toNat ≤ n := hn
      omega
  · by_cases hPMem16 : P ∈ T
    · have h1 : P.OrderAtLeast3 1 (f - h P) := hf1 P hPMem16
      have h2 : P.OrderAtLeast3 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.dualSpan L K P 0 _ _ (P.bounded_mono232 (by norm_num) h1) (hh P)
      exact P.bounded_mono232 hMinNonpos h2
    · exact P.bounded_mono232 hMinNonpos (hf2 P hPMem16 hPQ)

theorem val_add18 (hC : FunctionFieldInputs) (P : Place5 L K) {a a' : K} (ha : P.OrderAtLeast3 0 a) (ha' : P.OrderAtLeast3 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul ha ha'

theorem val_smul4 (hC : FunctionFieldInputs) (P : Place5 L K) {a : K} (ha : P.OrderAtLeast3 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (P.ordGe_zero_algebraMap hC.valZero c) ha,
    P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]

end TranscendenceBounds

theorem pole_space_statement_holds : GluedRiemannRochStep := by
  intro hC L _ S y B π hy hB
  have hy0 : ∀ i, y i ≠ 0 := fun i => by simpa using hy i 0
  have hreg : ∀ γ ∈ B ∪ B.image π, γ.2.OrderAtLeast3 0 (y γ.1) := by
    intro γ hγ
    rcases Finset.mem_union.1 hγ with h | h
    · exact (hB γ h).1
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
      exact (hB β hβ).2.1
  have hExistsF : ∀ (β : S.ComponentPlace) (i : S.ι), ∃ f : S.K i, ∃ m : ℕ,
      (∀ P ∈ (B ∪ B.image π).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.OrderAtLeast3 1 (f - algebraMap L (S.K i) (if (⟨i, P⟩ : S.ComponentPlace) = β then 1 else 0))) ∧
      ∀ n ≥ m, ∀ P : Place5 L (S.K i), P.OrderAtLeast3 ((n : ℤ) * min 0 (P.order3 (y i))) f := by
    intro β i
    exact exists_approx_in_pole_space hC (hy i) _ (fun P hP => hreg ⟨i, P⟩ (Finset.mem_preimage.1 hP)) _
      (fun P => P.ordGe_zero_algebraMap hC.valZero _)
  choose f m hf1 hf2 using hExistsF
  refine ⟨∑ β ∈ B, ∑ i, m β i + ∑ i, 2 * genus2 L (S.K i), fun n hn => ?_⟩
  have hmn : ∀ β ∈ B, ∀ i, m β i ≤ n := fun β hβ i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun j => m β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun β => ∑ j, m β j) (fun _ _ => Nat.zero_le _) hβ))
      (le_trans (Nat.le_add_right _ _) hn)
  haveI hfin : ∀ i, FiniteDimensional L (riemannRochSpace2 L (poleMultipleDivisor2 n (y i))) := fun i => hC.finiteDim L (S.K i) _
  set W : Submodule L (∀ i, S.K i) := Submodule.pi Set.univ fun i => riemannRochSpace2 L (poleMultipleDivisor2 n (y i)) with hW
  have hMemIff : ∀ q, q ∈ W ↔ ∀ β : S.ComponentPlace, β.2.OrderAtLeast3 ((n : ℤ) * min 0 (β.2.order3 (y β.1))) (q β.1) := by
    intro q
    rw [hW, Submodule.mem_pi]
    constructor
    · intro h β
      exact (mem_poleMultipleSpace_iff hC (hy0 β.1) n (q β.1)).1 (h β.1 (Set.mem_univ _)) β.2
    · intro h i _
      exact (mem_poleMultipleSpace_iff hC (hy0 i) n (q i)).2 fun P => h ⟨i, P⟩
  have hUnionTail : ∀ q ∈ W, ∀ γ ∈ B ∪ B.image π, γ.2.OrderAtLeast3 0 (q γ.1) := by
    intro q hq γ hγ
    have h1 := (hMemIff q).1 hq γ
    rcases hreg γ hγ with h0 | h0
    · exact absurd h0 (hy0 _)
    · rwa [min_eq_left h0, mul_zero] at h1
  have hB1 : ∀ β ∈ B, β ∈ B ∪ B.image π := fun β h => Finset.mem_union_left _ h
  have hImageMem : ∀ β ∈ B, π β ∈ B ∪ B.image π := fun β h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem π h)
  let e : W ≃ₗ[L] (∀ i, riemannRochSpace2 L (poleMultipleDivisor2 n (y i))) :=
    { toFun := fun w i => ⟨w.1 i, (Submodule.mem_pi.1 w.2) i (Set.mem_univ _)⟩
      invFun := fun u => ⟨fun i => (u i).1, Submodule.mem_pi.2 fun i _ => (u i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : FiniteDimensional L W := LinearEquiv.finiteDimensional e.symm
  let φ : W →ₗ[L] (B → L) :=
    { toFun := fun w β => β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1)
      map_add' := by
        intro w w'
        funext β
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [val_add18 hC _ (hUnionTail _ w.2 _ (hB1 _ β.2)) (hUnionTail _ w'.2 _ (hB1 _ β.2)),
          val_add18 hC _ (hUnionTail _ w.2 _ (hImageMem _ β.2)) (hUnionTail _ w'.2 _ (hImageMem _ β.2))]
        ring
      map_smul' := by
        intro c w
        funext β
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [val_smul4 hC _ (hUnionTail _ w.2 _ (hB1 _ β.2)),
          val_smul4 hC _ (hUnionTail _ w.2 _ (hImageMem _ β.2))]
        ring }
  have hφ : ∀ w β, φ w β = β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1) := fun _ _ => rfl
  have hwB : ∀ β : B, (fun i => f β.1 i) ∈ W := fun β =>
    (hMemIff _).2 fun γ => hf2 β.1 γ.1 n (hmn β.1 β.2 γ.1) γ.2
  have hClosure : ∀ (β : S.ComponentPlace) (γ : S.ComponentPlace), γ ∈ B ∪ B.image π →
      γ.2.val (f β γ.1) = if γ = β then 1 else 0 := by
    intro β γ hγ
    refine γ.2.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul ?_
    exact hf1 β γ.1 γ.2 (Finset.mem_preimage.2 hγ)
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨∑ β : B, t β • ⟨fun i => f β.1 i, hwB β⟩, ?_⟩
    rw [map_sum]
    funext β'
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφ]
    rw [Finset.sum_eq_single β']
    · rw [hClosure β'.1 β'.1 (hB1 _ β'.2), hClosure β'.1 (π β'.1) (hImageMem _ β'.2), if_pos rfl,
        if_neg (fun (h : π β'.1 = β'.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β'.2))]
      ring
    · intro β _ hMem
      rw [hClosure β.1 β'.1 (hB1 _ β'.2), hClosure β.1 (π β'.1) (hImageMem _ β'.2),
        if_neg (fun h => hMem (Subtype.ext h).symm),
        if_neg (fun (h : π β'.1 = β.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β.2))]
      ring
    · intro h
      exact absurd (Finset.mem_univ β') h
  have hFinrankEq : ∀ i, (finrank L (riemannRochSpace2 L (poleMultipleDivisor2 n (y i))) : ℤ) =
      n * (principalDivisor L (y i)).poleDegree + 1 - genus2 L (S.K i) := by
    intro i
    obtain ⟨_, _, hd⟩ := exists_pole_of_nonconstant3 hC (hy i)
    have hg : 2 * genus2 L (S.K i) ≤ n :=
      le_trans (Finset.single_le_sum (f := fun j => 2 * genus2 L (S.K j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (le_trans (Nat.le_add_left _ _) hn)
    have hg' : (2 * genus2 L (S.K i) : ℤ) ≤ n := by exact_mod_cast hg
    have hnNonneg : (0 : ℤ) ≤ n := by positivity
    rw [hC.weightData L (S.K i) _ (by rw [degree_poleMultipleDivisor2 hC (hy0 i)]; nlinarith), degree_poleMultipleDivisor2 hC (hy0 i)]
  have hsum : (finrank L W : ℤ) =
      n * ∑ i, (principalDivisor L (y i)).poleDegree + S.n - ∑ i, (genus2 L (S.K i) : ℤ) := by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    simp only [hFinrankEq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp [NodalConfiguration.n]
  refine ⟨(LinearMap.ker φ).map W.subtype, ?_, ?_, ?_⟩
  · exact Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
  · intro q
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(hMemIff _).1 w.2, fun β hβ => ?_⟩
      have h := congrFun (LinearMap.mem_ker.1 hw) ⟨β, hβ⟩
      rw [hφ] at h
      exact sub_eq_zero.1 h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨q, (hMemIff q).2 h1⟩, LinearMap.mem_ker.2 (funext fun β => ?_), rfl⟩
      rw [hφ]
      exact sub_eq_zero.2 (h2 β.1 β.2)
  · have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrn
    rw [Submodule.finrank_map_subtype_eq]
    have h := congrArg (Nat.cast : ℕ → ℤ) hrn
    push_cast at h ⊢
    linarith

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
