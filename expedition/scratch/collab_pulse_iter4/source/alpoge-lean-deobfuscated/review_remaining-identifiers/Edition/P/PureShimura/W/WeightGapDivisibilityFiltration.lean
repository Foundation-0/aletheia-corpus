/- Reading edition
Develops divisibility of matrix entries by powers of p across weight gaps, deduces
weight-triangularity from p-adic divisibility, and factors a gauge matrix as a diagonal
times an exponential times a congruent remainder.
-/

import P.PureShimura.G.GoodPrimeAdicLiftTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
open Matrix LatticeModel LatticeModel.TriBits
open PureShimura2.IsPrimrecBoundedIndex (FlatConnectionData withinBounds_zero transport_map connection_trans frobenius_congr_mod_p span_le_comap isChartPlace_span_p flat_connection_self EtaleIdentityChart eq_zero_of_mem_all_pow)
open Transfer4 (WeightedLieData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : SquareMatrix n A}
  {Z Z' : Vec2 n A}

variable (H μ) in
def EntriesDivisibleAbove (s : ℤ) (c : A) (g : SquareMatrix n A) : Prop := ∀ i j, s ≤ H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ → c ∣ g i j
variable {s : ℤ} {c : A} {u : SquareMatrix n A} {ν : Fin l → ℤ}
theorem EntriesDivisibleAbove.zero_add_shift_eq_mixed_add_zero (f : isWeightTriangular H (-μ) g) (h : EntriesDivisibleAbove H μ s c g') : EntriesDivisibleAbove H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g i r = 0
  · rw [e, zero_mul]; exact dvd_zero _
  · have := mt (f i r) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h r j (by omega)).mul_left _
theorem EntriesDivisibleAbove.mul_triangular (h : EntriesDivisibleAbove H μ s c g) (f : isWeightTriangular H (-μ) g') : EntriesDivisibleAbove H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g' r j = 0
  · rw [e, mul_zero]; exact dvd_zero _
  · have := mt (f r j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h i r (by omega)).mul_right _
theorem EntriesDivisibleAbove.add (h : EntriesDivisibleAbove H μ s c g) (h' : EntriesDivisibleAbove H μ s c g') : EntriesDivisibleAbove H μ s c (g + g') := fun i j q => (h i j q).add (h' i j q)
theorem entriesDivisible_of_triangular (f : isWeightTriangular H (-μ) g) : EntriesDivisibleAbove H μ 1 c g := fun i j q => by
  rw [f i j (by simp only [dotProduct_neg]; omega)]; exact dvd_zero c
theorem EntriesDivisibleAbove.lower_of_forall_pow_dvd (P : TorsionApproximation p A) (h : ∀ k, EntriesDivisibleAbove H μ 1 ((p : A) ^ k) g) : isWeightTriangular H (-μ) g := fun i j q => by
  have := P.2
  refine eq_zero_of_mem_all_pow (I := pIdeal p A) fun k => ?_
  rw [dotProduct_neg, dotProduct_neg] at q
  rw [Ideal.span_singleton_pow, mem_span_singleton]; exact h k i j (by omega)
theorem EntriesDivisibleAbove.lower_of_forall_pow_dvd_sub_one (P : TorsionApproximation p A) (h : ∀ k, EntriesDivisibleAbove H μ 1 ((p : A) ^ k) (g - 1)) : isWeightTriangular H (-μ) g :=
  sub_add_cancel g 1 ▸ EntriesDivisibleAbove.lower_of_forall_pow_dvd P fun k => (h k).add (entriesDivisible_of_triangular (diagonal_isTriangular _))
theorem derivation_pow_dvd (d : right2 A) (h : (p : A) ^ k ∣ c) : (p : A) ^ k ∣ d c := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem map_pow_dvd (f : A →+* B) (h : (p : A) ^ k ∣ c) : (p : B) ^ k ∣ f c := by simpa using map_dvd f h
theorem exp_lower_and_dvd_sub_one (P : TorsionApproximation p A) (z : ActiveKeysBounded H μ Λ Z) : isWeightTriangular H (-μ) (ex H Z) ∧ EntriesDivisibleAbove H μ 0 c (ex H Z - 1) := by
  have h : ∀ c, EntriesDivisibleAbove H μ 0 c (ad H.L A Z) := fun c i j q => by
    rw [show ad H.L A Z i j = 0 from by_contra fun e => by
      have : _ ⬝ᵥ μ = -1 := TaggedIndex.lo z i j e
      rw [sub_dotProduct] at this; omega]
    exact dvd_zero c
  have h' : ∀ c, EntriesDivisibleAbove H μ 0 c (ex H Z - 1) := fun c => by
    rw [ex, add_assoc, add_sub_cancel_left, sq]
    exact (h c).add fun i j q => ((h c).mul_triangular (EntriesDivisibleAbove.lower_of_forall_pow_dvd P fun _ i j q => h _ i j (by omega)) i j q).mul_left _
  exact ⟨EntriesDivisibleAbove.lower_of_forall_pow_dvd_sub_one P fun _ i j q => h' _ i j (by omega), h' c⟩
theorem localPairing (ok : a.withinBounds p H μ Λ) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {u : SquareMatrix n R} (hu : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u) (e : a.G = hCofWeight p H μ R * u)
    (s0 : 0 ≤ s) (k : ℕ) (h : ∀ i, EntriesDivisibleAbove H μ s ((p : R) ^ k) (u.map (a.d i))) (i) : EntriesDivisibleAbove H μ s ((p : R) ^ k) (ad H.L R (a.A i)) := by
  induction k generalizing i with
  | zero => exact fun _ _ _ => (pow_zero (p : R)).symm ▸ one_dvd _
  | succ k ih =>
    have ih := ih fun i a b q => (pow_dvd_pow _ k.le_succ).trans (h i a b q)
    choose r hr using fun j => show (p : R) ∣ a.d i (a.φ (a.t j)) by
      obtain ⟨v, hPadEq⟩ := mem_span_singleton.1 (ok.pad.2 (a.t j))
      rw [sub_eq_iff_eq_add.1 hPadEq, map_add, Derivation.leibniz_pow, ← nsmul_eq_mul, map_nsmul, ← smul_add, nsmul_eq_mul]
      exact dvd_mul_right _ _
    have f := ok.flat i
    rw [e, PureShimura2.IsPrimrecBoundedIndex.natSmulCancels.map_mul_leibniz, show (hCofWeight p H μ R).map (a.d i) = 0 by ext; simp [hCofWeight, diagonal_apply, apply_ite (a.d i)], zero_mul, zero_add,
      mul_assoc, ← mul_add, PureShimura2.IsPrimrecBoundedIndex.ad_sum_smul_map (x := a.φ), ← commutes_index_pair_of_weight hu, ← mul_assoc] at f
    simp only [hr, mul_smul, ← Finset.smul_sum, smul_mul_assoc (p : R) _ u] at f
    have hM := EntriesDivisibleAbove.mul_triangular (s := s) (g := ∑ j, r j • (ad H.L R (a.A j)).map a.φ) (fun b c q => by
      rw [Matrix.sum_apply]; exact Finset.dvd_sum fun j _ => (map_pow_dvd a.φ (ih j b c q)).mul_left _) (level2.1 hu).2.2
    rw [← nonsing_inv_mul_cancel_left u (ad H.L R (a.A i)) (bounded_det2 hu)]
    refine .zero_add_shift_eq_mixed_add_zero (inv10 (level2.1 hu).2.2 (bounded_det2 hu)) fun b c q => (dvd_add_right (h i b c q)).1 ?_
    have f := congrFun (congrFun f b) c
    have := abs_le.1 (w b)
    rw [hCofWeight, diagonal_mul, mul_diagonal, show (1 - H.wt c ⬝ᵥ μ).toNat = (H.wt b ⬝ᵥ μ - H.wt c ⬝ᵥ μ).toNat + (1 - H.wt b ⬝ᵥ μ).toNat by
      omega, pow_add, ← mul_assoc, mul_comm] at f
    rw [← Matrix.add_apply, (ok.pad.1.1.pow _).2 f, pow_succ']
    exact (mul_dvd_mul_left _ (hM b c q)).mul_right _
theorem towerCombinationSystem (f : ∀ i, isWeightTriangular H (-μ) (ad H.L R (a.A i))) (h : ∀ i, EntriesDivisibleAbove H μ s ((p : R) ^ k) (ad H.L R (a.A i))) (w) :
    (isWeightTriangular H (-μ) (jets H a w) ∧ ∀ d : right2 R, EntriesDivisibleAbove H μ s ((p : R) ^ k) ((jets H a w).map d)) ∧
      (w ≠ [] → EntriesDivisibleAbove H μ s ((p : R) ^ k) (jets H a w)) := by
  induction w with
  | nil => exact ⟨⟨diagonal_isTriangular _, fun d => by rw [jets, derivation_map_one]; exact fun _ _ _ => dvd_zero _⟩, fun c => (c rfl).elim⟩
  | cons i w ih =>
    have z := (ih.1.2 (a.d i)).add (.zero_add_shift_eq_mixed_add_zero ih.1.1 (h i))
    exact ⟨⟨fun b c q => by rw [jets, Matrix.add_apply, Matrix.map_apply, ih.1.1 b c q, map_zero, isWeightTriangular_mul ih.1.1 (f i) b c q, add_zero],
      fun d b c q => derivation_pow_dvd d (z b c q)⟩, fun _ => z⟩
theorem sub_one_dvd_of_jets (t : IsPrimrecBoundedIndex H a (pIdeal p A) x x' Y) (h : ∀ w ≠ [], EntriesDivisibleAbove H μ s ((p : R) ^ k) (jets H a w)) : EntriesDivisibleAbove H μ s ((p : A) ^ k) (Y - 1) := by
  intro i j e
  obtain ⟨q, hDefinable, hEventually⟩ := t.2
  obtain ⟨M, u, v⟩ := ((hEventually k).and (Filter.eventually_gt_atTop 0)).exists
  have u := u i j
  rw [Ideal.span_singleton_pow, mem_span_singleton, ← Finset.add_sum_erase _ _ (a := 0) (by simp [v]), show q 0 = 1 by simpa using hDefinable 0,
    show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] by simp, jets,
    Matrix.map_one _ (map_zero x) (map_one x), one_smul, ← sub_sub, Matrix.sub_apply, Matrix.sum_apply] at u
  exact (dvd_sub_left (Finset.dvd_sum fun J hJMem => (map_pow_dvd x (h _ (fun c => Finset.ne_of_mem_erase hJMem (funext fun r =>
    List.replicate_eq_nil_iff r |>.1 (List.flatMap_eq_nil_iff.1 c r (List.mem_finRange r)))) i j e)).mul_left _)).1 u
theorem tail_congr_mul (h : tailComplementSum p k g 1) (h' : tailComplementSum p k g' 1) : tailComplementSum p k (g * g') 1 := fun i j => by
  rw [← sub_add_sub_cancel _ (1 * g'), ← sub_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  exact add_mem (sum_mem fun r _ => Ideal.mul_mem_right _ _ (h i r)) (h' i j)
theorem tail_congr_map (h : tailComplementSum p k g 1) (f : A →+* B) : tailComplementSum p k (g.map f) 1 := fun i j => by
  rw [← Matrix.map_one f (map_zero f) (map_one f), ← Matrix.map_sub _ (map_sub f)]
  exact mem_span_singleton.2 (map_pow_dvd f (mem_span_singleton.1 (h i j)))
theorem activeKeysBounded_neg (z : ActiveKeysBounded H μ Λ Z) : ActiveKeysBounded H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
theorem activeKeysBounded_smul2 (z : ActiveKeysBounded H μ Λ Z) (c : A) : ActiveKeysBounded H μ Λ (c • Z) := fun i e => z i (right_ne_zero_of_mul e)
theorem LiftingHypotheses.exists_exp_factorization (K : LiftingHypotheses p H μ) (ok : a.withinBounds p H μ ⊤) (P : TorsionApproximation p A) (s : IteratedContraction p H μ k a.G) (f : IsLiftCompatible p H a φ x G) :
    ∃ Z u, ActiveKeysBounded H μ ⊤ Z ∧ isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u ∧ tailComplementSum p k u 1 ∧ G = hCofWeight p H μ A * ex H Z * u := by
  obtain ⟨u, u1, hLeMul3, hUnitEq⟩ := s
  obtain ⟨Y, t, rfl⟩ := f
  have E := K.hRelation3 P
  have c1 := fun k => localPairing ok E.w u1 hUnitEq zero_le_one k fun i => entriesDivisible_of_triangular fun b c q =>
    (congrArg (a.d i) ((level2.1 u1).2.2 b c q)).trans (map_zero _)
  have f := fun i => EntriesDivisibleAbove.lower_of_forall_pow_dvd ok.pad.1 (c1 · i)
  have hDivides := sub_one_dvd_of_jets t fun w => (towerCombinationSystem f (localPairing ok E.w u1 hUnitEq le_rfl k fun i b c _ => by
    rw [← sub_zero (u.map _), ← derivation_map_one (a.d i), ← Matrix.map_sub _ (map_sub _)]
    exact derivation_pow_dvd (a.d i) (mem_span_singleton.1 (hLeMul3 b c))) w).2
  obtain ⟨y2, hCubeAux⟩ := K.transport_weight_and_congr ok P t
  obtain ⟨Z, ⟨z, hzSpec⟩, -⟩ := E.exists_unique_exp_normal_form P.1 (base_scale_input P) y2 (PureShimura2.IsPrimrecBoundedIndex.low hCubeAux)
  obtain ⟨e1, e0⟩ := exp_lower_and_dvd_sub_one P (activeKeysBounded_smul2 z p)
  have hm := level2.2 ⟨bounded_mul4 y2 (E.exp_isLatticeAutomorphism (activeKeysBounded_smul2 z p)), hzSpec, isWeightTriangular_mul (EntriesDivisibleAbove.lower_of_forall_pow_dvd_sub_one P fun k => sub_one_dvd_of_jets t fun w => (towerCombinationSystem f (c1 k) w).2) e1⟩
  have m1 := (hDivides.mul_triangular e1).add e0
  have hExpCancel : Y * ex H ((p : A) • Z) * ex H ((p : A) • -Z) = Y := by
    rw [mul_assoc, ← E.ex_add (activeKeysBounded_smul2 z p) (activeKeysBounded_smul2 (activeKeysBounded_neg z) p), smul_neg, add_neg_cancel, TaggedIndex.ex_zero, mul_one]
  rw [sub_mul, one_mul, sub_add_sub_cancel] at m1
  generalize Y * ex H ((p : A) • Z) = v at hzSpec hm m1 hExpCancel
  refine ⟨_, _, E.mulVec_preserves_supported (level2.1 hm).1 (level2.1 hm).2.2 (activeKeysBounded_neg z), bounded_mul4 hm (map_ringHom2 u1 x), tail_congr_mul (fun i j => ?_) (tail_congr_map hLeMul3 x), ?_⟩
  · obtain q | q := lt_or_ge (H.wt i ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)
    · rw [Matrix.sub_apply, hzSpec i j q, show (1 : SquareMatrix n A) i j = 0 from diagonal_isTriangular _ i j q, sub_zero]; exact zero_mem _
    · exact mem_span_singleton.2 (m1 i j (by omega))
  · rw [hUnitEq, Matrix.map_mul, pScaling_map, ← mul_assoc, ← mul_assoc, mul_assoc _ _ v, ← mul_exp_eq_exp_mul_of_intertwine (hm.1.2 _), ← mul_assoc, ← commutes_index_pair_of_weight hm,
      mul_assoc v, E.shift_mul_exp (activeKeysBounded_neg z), ← mul_assoc, hExpCancel]
theorem upper_of_weight_bounds (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : Upper p H ⊤ (2 * N) (diagScale p H μ N ν A) := by
  have b : ∀ i, -(2 * N) ≤ H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ _ := fun i => abs_le.1 (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, two_mul]
    refine (abs_add_le _ _).trans (add_le_add (h i) ?_)
    rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Int.natCast_nonneg N) (w i))
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (2 * N + H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [diagScale, ← smul_mul_assoc, ← diagonal_smul]
    refine intervalGrading (μ := ν + (N : ℤ) • μ) _ _ _ (fun q i j e => ?_) x
    have := b q; have := b i; have := b j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [diagScale, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have := b i
    rw [← pow_add]; congr 1; omega
theorem conj_preserves_weight_support (r : IsRegular (p : A)) (U : Upper p H Λ N Γ) (h : isLatticeAutomorphism H Λ' g) (e : g' * Γ = Γ * g) : isLatticeAutomorphism H ⊤ g' := by
  obtain ⟨Γ', q⟩ := U.2.1
  refine mem_group_of_lieGroup ⟨(isUnit_iff_isUnit_det _).2 (((isRegular_det_of_upper r U).2 (show g'.det * _ = g.det * _ by
    rw [← det_mul, e, det_mul, mul_comm])).symm ▸ bounded_det2 h), fun y => smul_left_cancel_of_isRegular (r.pow (2 * N)) (eq_of_mul_eq_of_regular (r.pow _) q ?_)⟩
  rw [← mul_smul_comm, ← smul_mul_assoc, ← L.ad_smul, ← L.ad_smul, ← mulVec_smul, ← one_mulVec y, ← smul_mulVec, ← q,
    ← mulVec_mulVec, mul_assoc, ← U.1, mul_assoc, e, mulVec_mulVec _ g', e, ← mulVec_mulVec, ← mul_assoc, ← U.1, mul_smul_comm,
    ← mul_assoc, e, mul_assoc, h.1.2, smul_mul_assoc, mul_assoc]
theorem LiftingHypotheses.upper_and_transfer_of_level (K : LiftingHypotheses p H μ) (ok : a.withinBounds p H μ ⊤) (P : TorsionApproximation p A) (s : IteratedContraction p H μ k a.G) (f : IsLiftCompatible p H a φ x G) (q : 4 * N < k)
    (P' : TorsionApproximation p W) {σ : W →+* W} {j : W →+* A} (e : φ.comp j = j.comp σ) {Γ} (h : Γ ∈ PeriodData p H μ σ N) :
    Upper p H ⊤ (2 * N) (Γ.map j) ∧ ∃ G', HasIndexFactorization p H μ ⊤ G' ∧ Intertwining2 φ G G' (Γ.map j) := by
  obtain ⟨Z, u, z, u1, hLeMul3, rfl⟩ := K.exists_exp_factorization ok P s f
  obtain ⟨ν, g, ⟨v, v'⟩, h, rfl⟩ := h
  have E := K.hRelation3 P
  have hMapComm : ∀ {B : Type} [CommRing B] (j : W →+* B), (diagScale p H μ N ν W * g).map j = diagScale p H μ N ν B * g.map j := fun j => by
    rw [Matrix.map_mul, diagScale, diagonal_map (map_zero j)]; simp only [map_pow, map_natCast, diagScale]
  have v := map_ringHom2 (K.inducedMap P' v) j
  simp only [Intertwining2]
  rw [show (Matrix.map _ j).map φ = (Matrix.map _ σ).map j from congrArg (fun f : W →+* A => Matrix.map _ f) e, hMapComm σ, v', hMapComm j]
  have U : Upper p H ⊤ (2 * N) _ := upper_mul (upper_of_weight_bounds E.w h) (upper_zero_of_automorphism (level2.1 v).1)
  have c : hCofWeight p H μ A * (diagScale p H μ N ν A * g.map j) = diagScale p H μ N ν A * g.map j * hCofWeight p H μ A := by
    rw [mul_assoc, commutes_index_pair_of_weight v, ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) (commute_diagonal _ _)
  choose Z' hDataZ using fun i => show (p : A) ^ (2 * N) ∣ ((diagScale p H μ N ν A * g.map j) *ᵥ Z) i by
    rw [← mulVec_mulVec, diagScale, mulVec_diagonal]
    by_cases o : (g.map j *ᵥ Z) i = 0
    · rw [o, mul_zero]; exact dvd_zero _
    have := abs_le.1 (h i)
    rw [dotProduct_add, dotProduct_smul, (E.mulVec_preserves_supported (level2.1 v).1 (level2.1 v).2.2 z i o).1, smul_eq_mul]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  generalize diagScale p H μ N ν A * g.map j = Γ at U c hDataZ
  obtain ⟨Γ', e⟩ := U.2.1
  choose M hM using fun i j => mem_span_singleton.1 (hLeMul3 i j)
  have e' : Γ' * Γ = _ := (isRegular_of_isLeftRegular_det (isRegular_det_of_upper P.1 U).1).1 (show Γ * _ = Γ * (p : A) ^ (2 * (2 * N)) • 1 by
    rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have e1 : ex H Z' * (1 + (p : A) ^ (k - 2 * (2 * N)) • (Γ * of M * Γ')) * Γ = Γ * (ex H Z * u) := by
    rw [← mul_assoc Γ (ex H Z), mul_exp_eq_exp_mul_of_intertwine (Z' := Z') (smul_left_cancel_of_isRegular (P.1.pow (2 * N)) (by
      rw [U.1, show Γ *ᵥ Z = (p : A) ^ (2 * N) • Z' from funext hDataZ, L.ad_smul, smul_mul_assoc])), mul_assoc, mul_assoc (ex H Z'),
      sub_eq_iff_eq_add'.1 (show u - 1 = (p : A) ^ k • of M from Matrix.ext hM), add_mul, mul_add Γ, smul_mul_assoc, mul_assoc _ Γ', e',
      mul_smul_comm, smul_smul, ← pow_add, Nat.sub_add_cancel (by omega), mul_smul_comm, one_mul, mul_one, mul_one]
  exact ⟨U, _, ⟨_, conj_preserves_weight_support P.1 U (bounded_mul4 (E.exp_isLatticeAutomorphism z) (level2.1 u1).1) e1, rfl⟩, by
    rw [mul_assoc, e1, ← mul_assoc, c, mul_assoc, mul_assoc]⟩

theorem exp_factorization_assembly : FrobeniusNormalFormBounds := transfer_of_forall fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w hWeight _ I _ _ _ _ _ P hProj f =>
  ⟨K.exists_exp_factorization I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.upper_and_transfer_of_level I.ok.1 P I.ok.2.2 f q w.2.1 (uniqueLift (mem_span_singleton_self _) (exists_pth_power_mod_p w) (frobenius_congr_mod_p hProj hWeight)) h).2⟩

end PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
