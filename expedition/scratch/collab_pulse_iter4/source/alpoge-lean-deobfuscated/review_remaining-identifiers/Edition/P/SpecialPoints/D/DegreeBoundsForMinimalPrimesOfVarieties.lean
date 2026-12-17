/- Reading edition
Encodes bounded-degree polynomials by exponent boxes, bounds generator degrees of ideals
and their minimal primes for constructible sets, and develops an iterated tower function
compared against the Ackermann function.
-/

import P.SpecialPoints.D.DegreeTruncatedIdealsAndNormalPositions

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds2.K.SupportingConsequences
open MvPolynomial Matrix Set Function
open scoped Classical
variable {k σ κ : Type} [Field k] [Fintype σ] [Fintype κ] {d e h R a b j x : ℕ} {f : MvPolynomial σ k}

def ex (μ : σ → Fin (d + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
theorem exponentMap_injective : Injective (ex (σ := σ) (d := d)) := fun _ _ e => funext fun i => Fin.ext (DFunLike.congr_fun e i)
variable (d) in
def polyOfCoeffs : ((σ → Fin (d + 1)) → k) →ₗ[k] MvPolynomial σ k := Fintype.linearCombination k fun μ => monomial (ex μ) 1
theorem coeff_boxPoly (c : (σ → Fin (d + 1)) → k) (m : σ →₀ ℕ) : (polyOfCoeffs d c).coeff m = ∑ μ, if ex μ = m then c μ else 0 := by
  simp [polyOfCoeffs, Fintype.linearCombination_apply, coeff_sum, coeff_monomial]
theorem coeff_boxPoly_exponent (c : (σ → Fin (d + 1)) → k) (μ) : (polyOfCoeffs d c).coeff (ex μ) = c μ := by simp [coeff_boxPoly, exponentMap_injective.eq_iff]
theorem exponent_or_coeff_boxPoly_zero (c : (σ → Fin (d + 1)) → k) (m) : (∃ μ, ex (d := d) μ = m) ∨ ((¬ ∃ μ, ex (d := d) μ = m) ∧ (polyOfCoeffs d c).coeff m = 0) :=
  (em _).imp_right fun n => ⟨n, (coeff_boxPoly c m).trans (Finset.sum_eq_zero fun μ _ => if_neg fun e => n ⟨μ, e⟩)⟩
theorem boxPoly_coeffs_eq_self (t : f.totalDegree ≤ d) : polyOfCoeffs d (fun μ => f.coeff (ex μ)) = f := MvPolynomial.ext _ _ fun m =>
  (exponent_or_coeff_boxPoly_zero _ m).elim (fun ⟨μ, e⟩ => e ▸ coeff_boxPoly_exponent _ μ) fun ⟨n, z⟩ => z.trans (by_contra fun u => n ⟨fun i => ⟨m i, Nat.lt_succ_of_le
    ((monomial_le_degreeOf i (mem_support_iff.2 (Ne.symm u))).trans ((degreeOf_le_totalDegree f i).trans t))⟩, Finsupp.ext fun _ => rfl⟩)
theorem sum_exponents_le_card_mul2 (μ : σ → Fin (d + 1)) : (ex μ).sum (fun _ e => e) ≤ Fintype.card σ * d :=
  (Finsupp.sum_fintype _ _ fun _ => rfl).trans_le (Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.le_of_lt_succ (μ i).2)
theorem totalDegree_boxPoly_le (c : (σ → Fin (d + 1)) → k) : (polyOfCoeffs d c).totalDegree ≤ Fintype.card σ * d := totalDegree_finsetSum_le fun μ _ =>
  (totalDegree_smul_le _ _).trans ((totalDegree_monomial_le _ _).trans (sum_exponents_le_card_mul2 μ))
theorem ideal_le_span_of_comap_le {q : Ideal (MvPolynomial σ k)} (l : q = Lower q d) {S : Set _} (s : (q.restrictScalars k).comap (polyOfCoeffs d) ≤ .span k S) :
    q ≤ .span (polyOfCoeffs d '' S) := l.trans_le (Ideal.span_le.2 fun f u => Submodule.span_le_restrictScalars k _ _ (by
  rw [← Submodule.map_span]; exact ⟨_, s (show polyOfCoeffs d _ ∈ q from (boxPoly_coeffs_eq_self u.2).symm ▸ u.1), boxPoly_coeffs_eq_self u.2⟩))
theorem weightedColumnBlocks (U : Submodule k (κ → k)) : ∃ g : κ → κ → k, (∀ j, g j ∈ U) ∧ U ≤ .span k (range g) := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun j => p (Pi.single j 1), fun j => (p _).2, fun v m => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨v, .trans ?_
    (congrArg Subtype.val (LinearMap.congr_fun hp ⟨v, m⟩))⟩⟩
  simp only [← Submodule.coe_smul, ← Submodule.coe_sum, ← map_smul, ← map_sum, ← pi_eq_sum_univ' v]
  rfl
theorem ideal_eq_truncation_of_syzygy_bound (K : SyzygyDegreeBound k R h) {ι : Type} [Fintype ι] (g : ι → κ → MvPolynomial σ k) (r1 : Fintype.card σ ≤ R)
    (r2 : ∀ i j, (g i j).totalDegree ≤ R) (hRBound21 : Fintype.card ι * Fintype.card κ + 1 ≤ R) {I : Ideal (MvPolynomial σ k)}
    (e : ∀ f, f ∈ I ↔ ∀ i, ∃ c : κ → MvPolynomial σ k, ∑ j, c j * g i j = f) : I = Lower I h := le_antisymm (fun f u => by
  choose c hc using (e f).1 u
  obtain ⟨M, m1, hMSpec⟩ : ∃ M : Matrix ι (Option (ι × κ)) (MvPolynomial σ k), (∀ i j, (M i j).totalDegree ≤ R) ∧
      ∀ y q, (M *ᵥ y) q = ∑ j, y (some (q, j)) * g q j - y none := ⟨of fun q o => o.elim (-1) fun t => if t.1 = q then g q t.2 else 0,
    fun q o => by
      obtain _ | t := o
      · simp
      · simp only [of_apply, Option.elim]
        split_ifs
        exacts [r2 _ _, by simp], fun y q => by
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_ite_irrel, mul_comm, neg_add_eq_sub]⟩
  have v := K _ _ _ M r1 (by rwa [Fintype.card_option, Fintype.card_prod]) m1 (fun o => o.elim f fun t => c t.1 t.2) (funext fun q => by
    rw [hMSpec]; exact sub_eq_zero.2 (hc q))
  refine Submodule.span_induction (p := fun y _ => y none ∈ Lower I h) (fun y v => Ideal.subset_span ⟨(e _).2 fun q =>
    ⟨fun j => y (some (q, j)), ?_⟩, v.2 none⟩) (zero_mem _) (fun _ _ _ _ => add_mem) (fun a _ _ => Ideal.mul_mem_left _ a) v
  rw [← sub_eq_zero, ← hMSpec, v.1, Pi.zero_apply]) lower_le
theorem int (K : SyzygyDegreeBound k R h) {𝒬 : Set (Ideal (MvPolynomial σ k))} (bounds_pull : 𝒬.Finite) (l : ∀ q ∈ 𝒬, q = Lower q d) (r1 : Fintype.card σ ≤ R)
    (r2 : Fintype.card σ * d ≤ R) (hRBound21 : 𝒬.ncard * (d + 1) ^ Fintype.card σ + 1 ≤ R) : sInf 𝒬 = Lower (sInf 𝒬) h := by
  have := bounds_pull.fintype
  choose g g1 g2 using fun q : 𝒬 => weightedColumnBlocks ((q.1.restrictScalars k).comap (polyOfCoeffs d))
  refine ideal_eq_truncation_of_syzygy_bound K (fun q j => polyOfCoeffs d (g q j)) r1 (fun _ _ => (totalDegree_boxPoly_le _).trans r2) (by
    rwa [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]) fun f =>
    Submodule.mem_sInf.trans (Subtype.forall'.trans (forall_congr' fun q => ⟨fun u => Ideal.mem_span_range_iff_exists_fun.1 ?_,
      fun ⟨c, e⟩ => e ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (g1 q j)⟩))
  rw [range_comp' (polyOfCoeffs d)]
  exact ideal_le_span_of_comap_le (l q q.2) (g2 q) u
def IsNormalizedAt (U : Set (κ → k)) (i : κ) (Z : Set κ) (c : κ → k) : Prop := c ∈ U ∧ c i = 1 ∧ ∀ j ∈ Z, c j = 0
theorem le_span_unique_normalized (U : Submodule k (κ → k)) : U ≤ .span k {c | ∃ i Z, IsNormalizedAt U i Z c ∧ ∀ c', IsNormalizedAt U i Z c' → c' = c} := fun x m => by
  induction e : (support x).ncard using Nat.strong_induction_on generalizing x with | _ n ih
  by_cases z : x = 0
  · exact z ▸ zero_mem _
  obtain ⟨y, ⟨hyMem, y2, hySupport⟩, u⟩ := (measure fun y : κ → k => (support y).ncard).wf.has_min {y | y ∈ U ∧ y ≠ 0 ∧ support y ⊆ support x} ⟨x, m, z, le_rfl⟩
  obtain ⟨i, n⟩ := ne_iff.1 y2
  replace n : y i ≠ 0 := n
  have w : ∀ v s : κ → k, support v ⊆ support s → support y ⊆ support s → support (v - v i • (y i)⁻¹ • y) ⊂ support s := fun v s p q =>
    ⟨fun j => mt fun r => by simp [notMem_support.1 (mt (@p j) (not_not.2 r)), notMem_support.1 (mt (@q j) (not_not.2 r))],
      fun r => r (q n) (by simp [n])⟩
  rw [← sub_add_cancel x (x i • (y i)⁻¹ • y)]
  refine add_mem (ih _ (e ▸ ncard_lt_ncard (w x x le_rfl hySupport)) _ (sub_mem m (U.smul_mem _ (U.smul_mem _ hyMem))) rfl) (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, (support y)ᶜ, ⟨U.smul_mem _ hyMem, inv_mul_cancel₀ n, fun j r => mul_eq_zero_of_right _ (notMem_support.1 r)⟩,
      fun c ⟨c1, c2, hcSupport⟩ => by_contra fun r => ?_⟩))
  have := w c y (fun j s => by_contra fun t => s (hcSupport j t)) le_rfl
  rw [c2, one_smul] at this
  exact u _ ⟨sub_mem c1 (U.smul_mem _ hyMem), sub_ne_zero.2 r, this.1.trans hySupport⟩ (ncard_lt_ncard this)
section
variable [IsAlgClosed k] {S : Set (σ → k)}
theorem weightLevelSet {𝓕 : Finset (MvPolynomial σ k)} (h : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S) :
    ∀ p ∈ (vanishingIdeal k S).minimalPrimes, ∃ T ⊆ 𝓕, p ∈ (Ideal.span (T : Set (MvPolynomial σ k)) ⊔ ⊥).minimalPrimes := fun p u => by
  have bounds_pull := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k)
  obtain ⟨q, a, l⟩ := u.1.1.inf_le' (f := id) (s := {q ∈ 𝓕.powerset.biUnion fun T => (bounds_pull (.span T ⊔ ⊥)).toFinset | vanishingIdeal k S ≤ q}) |>.1
    (le_trans (b := vanishingIdeal k S) (fun g v x m => by
      have := RingHom.ker_isPrime (aeval (R := k) x)
      obtain ⟨q, a, l⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker (aeval (R := k) x)) (sup_le (Ideal.span_le.2
        fun f (w : f ∈ {f ∈ 𝓕 | aeval x f = 0}) => (Finset.mem_filter.1 w).2) bot_le)
      refine l (Submodule.mem_finsetInf.1 v q (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _),
        (bounds_pull _).mem_toFinset.2 a⟩, fun g' v' => (a.1.1.mem_or_mem (y := ∏ f ∈ 𝓕 with aeval x f ≠ 0, f) (a.1.1.radical_le_iff.2 a.1.2
          ((vanishingIdeal_zeroLocus_eq_radical (K := k) _).le fun x' z => by_contra fun n => ?_))).resolve_right fun z => ?_⟩))
      · rw [map_mul, map_prod, ← Ne, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at n
        exact n.1 (v' _ (h x m x' fun f w => ⟨fun e => z f (Ideal.mem_sup_left (Ideal.subset_span (Finset.mem_filter.2 ⟨w, e⟩))),
          fun e => by_contra fun r => n.2 f (Finset.mem_filter.2 ⟨w, r⟩) e⟩))
      exact Finset.prod_ne_zero_iff.2 (fun f w => (Finset.mem_filter.1 w).2) ((map_prod _ _ _).symm.trans (l z))) u.1.2)
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset, Finite.mem_toFinset] at a
  obtain ⟨⟨T, w, w'⟩, a⟩ := a
  exact ⟨T, w, (le_antisymm l (u.2 ⟨w'.1.1, a⟩ l) : q = p) ▸ w'⟩
omit [IsAlgClosed k] [Fintype σ] in
theorem sInf_minimalPrimes_vanishingIdeal : sInf (vanishingIdeal k S).minimalPrimes = vanishingIdeal k S := Ideal.sInf_minimalPrimes.trans
  (Ideal.IsRadical.radical fun _ ⟨n, u⟩ x m => pow_eq_zero_iff'.1 ((map_pow _ _ n).symm.trans (u x m)) |>.1)
omit [IsAlgClosed k] [Fintype σ] in
theorem mul_mem_vanishingIdeal_iff (g f : MvPolynomial σ k) : g * f ∈ vanishingIdeal k S ↔ f ∈ sInf {p ∈ (vanishingIdeal k S).minimalPrimes | g ∉ p} := by
  rw [← SetLike.ext_iff.1 sInf_minimalPrimes_vanishingIdeal, Submodule.mem_sInf, Submodule.mem_sInf]
  exact forall_congr' fun p => ⟨fun u v => (v.1.1.1.mem_or_mem (u v.1)).resolve_left v.2, fun u v => (em (g ∈ p)).elim
    (Ideal.mul_mem_right _ _) fun n => Ideal.mul_mem_left _ _ (u ⟨v, n⟩)⟩
omit [IsAlgClosed k] in
theorem sector_and_auxiliary_inputs {I : Ideal (MvPolynomial σ k)} (l : ∀ q ∈ I.minimalPrimes, q = Lower q d) {p} (u : p ∈ I.minimalPrimes) :
    ∃ g : MvPolynomial σ k, g.totalDegree ≤ I.minimalPrimes.ncard * d ∧ {q ∈ I.minimalPrimes | g ∉ q} = {p} := by
  have bounds_pull := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have := u.1.1
  have : ∀ q ∈ I.minimalPrimes, ∃ g : MvPolynomial σ k, g.totalDegree ≤ d ∧ g ∉ p ∧ (q ≠ p → g ∈ q) := fun q v => by
    by_cases e : q = p
    · exact ⟨1, by simp, (Ideal.ne_top_iff_one p).1 this.ne_top, fun n => (n e).elim⟩
    exact (not_subset.1 (Ideal.span_le.not.1 fun z => e (le_antisymm ((l q v).trans_le z) (u.2 v.1 ((l q v).trans_le z))))).imp
      fun g w => ⟨w.1.2, w.2, fun _ => w.1.1⟩
  choose! g g1 g2 hGNotMem using this
  refine ⟨∏ q ∈ bounds_pull.toFinset, g q, (totalDegree_prod_le fun q v => g1 q (bounds_pull.mem_toFinset.1 v)).trans_eq (by rw [ncard_eq_toFinset_card _ bounds_pull]),
    eq_singleton_iff_unique_mem.2 ⟨⟨u, fun z => (Ideal.IsPrime.prod_mem_iff.1 z).elim fun q v => g2 q (bounds_pull.mem_toFinset.1 v.1) v.2⟩,
      fun q v => by_contra fun n => v.2 (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem g (bounds_pull.mem_toFinset.2 v.1)) (hGNotMem q v.1 n))⟩⟩
theorem curve_valuation_ratio_cases [CharZero k] {𝓕 : Finset (MvPolynomial σ k)} (i : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S)
    (t : ∀ f ∈ 𝓕, f.totalDegree ≤ d) (d3 : 3 ≤ d) {R' h' N : ℕ} (K : SyzygyDegreeBound k R h) (K' : SyzygyDegreeBound k R' h') (he : d ^ 8 ^ Fintype.card σ ≤ e)
    (hN : 2 ^ 𝓕.card * e ≤ N) (r1 : Fintype.card σ ≤ R) (r2 : e * (e + e + e) ≤ R) (hRBound21 : Fintype.card σ ≤ R') (hCardMulLe9 : Fintype.card σ * (h + e) ≤ R')
    (hRPrimeBound4 : N * (h + e + 1) ^ Fintype.card σ + 1 ≤ R') (hSumLe46 : h + e ≤ h') (hNMulLe2 : N * (h + e) ≤ h') :
    (vanishingIdeal k S).minimalPrimes.ncard ≤ N ∧ ∀ q ∈ insert (vanishingIdeal k S) (vanishingIdeal k S).minimalPrimes,
      q = Lower q h' ∧ ∃ g : MvPolynomial σ k, g.totalDegree ≤ h' ∧ ∀ f, g * f ∈ vanishingIdeal k S ↔ f ∈ q := by
  have bounds_pull := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k)
  have c := fun T (l : T ⊆ 𝓕) => chain_of_normal (T := T) (normalPosition_bot.mono (by omega)) (fun f m => t f (l m)) d3
  have n : (vanishingIdeal k S).minimalPrimes.ncard ≤ N := (ncard_eq_toFinset_card _ (bounds_pull _)).trans_le ((Finset.card_le_card fun q u =>
    Finset.mem_biUnion.2 ((weightLevelSet i q ((bounds_pull _).mem_toFinset.1 u)).imp fun T v => ⟨Finset.mem_powerset.2 v.1, (bounds_pull _).mem_toFinset.2 v.2⟩)).trans
      ((Finset.card_biUnion_le_card_mul _ _ e fun T u => (ncard_eq_toFinset_card _ (bounds_pull _)).symm.trans_le ((c T (Finset.mem_powerset.1 u)).1.trans
        he)).trans (Finset.card_powerset 𝓕 ▸ hN)))
  have l : ∀ q ∈ (vanishingIdeal k S).minimalPrimes, q = Lower q (h + e) := fun q u => let ⟨T, a, b⟩ := weightLevelSet i q u
    let ⟨_, v, w⟩ := (c T a).2 q b; exists_injective_to_complex K (w.mono he) (v.trans r1) r2
  refine ⟨n, forall_mem_insert.2 ⟨⟨sInf_minimalPrimes_vanishingIdeal (S := S) ▸ int K' (bounds_pull _) l hRBound21 hCardMulLe9 ((add_le_add (Nat.mul_le_mul_right _ n) le_rfl).trans hRPrimeBound4), 1,
    by simp, by simp⟩, fun q u => ⟨((l q u).trans_le (truncation_mono le_rfl hSumLe46)).antisymm lower_le, (sector_and_auxiliary_inputs l u).imp fun g w =>
      ⟨w.1.trans ((Nat.mul_le_mul_right _ n).trans hNMulLe2), fun f => by rw [mul_mem_vanishingIdeal_iff, w.2, sInf_singleton]⟩⟩⟩⟩
end

def E (j x : ℕ) : ℕ := (fun y => (y + 2) ^ (y + 2))^[j] x
theorem towerE_succ (j x : ℕ) : E (j + 1) x = (E j x + 2) ^ (E j x + 2) := iterate_succ_apply' _ _ _
theorem pow_le_tower_succ (p : a ≤ E j x) (q : b ≤ E j x) : a ^ b ≤ E (j + 1) x := towerE_succ j x ▸
  (Nat.pow_le_pow_left (le_add_right p) b).trans (Nat.pow_le_pow_right (by omega) (le_add_right q))
theorem add_two_mul_le_tower_succ (p : a ≤ E j x) (q : b ≤ E j x) : (a + 2) * (b + 2) ≤ E (j + 1) x := towerE_succ j x ▸
  (Nat.mul_le_mul (add_le_add p le_rfl) (add_le_add q le_rfl)).trans ((sq _).ge.trans (Nat.pow_le_pow_right (by omega) le_add_self))
theorem mul_le_towerE_succ (p : a ≤ E j x) (q : b ≤ E j x) : a * b ≤ E (j + 1) x := le_trans (by nlinarith) (add_two_mul_le_tower_succ p q)
theorem add_le_tower_succ2 (p : a ≤ E j x) (q : b ≤ E j x) : a + b ≤ E (j + 1) x := le_trans (by nlinarith) (add_two_mul_le_tower_succ p q)
theorem le_tower_add (p : a ≤ E j x) (i : ℕ) : a ≤ E (j + i) x := i.rec p fun _ u => add_le_tower_succ2 u (Nat.zero_le _)
theorem relativeMass (p : a ≤ x) : a ≤ E j x := zero_add j ▸ le_tower_add (j := 0) p j
theorem towerE_mono (p : a ≤ x) : E j a ≤ E j x := Monotone.iterate (fun a b (l : a ≤ b) =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))) j p
theorem two_pow_add_two_le_ack_three (y : ℕ) : 2 ^ (y + 2) ≤ ack 3 y := by
  have := Nat.one_le_two_pow (n := y)
  rw [ack_three, pow_add, pow_add]
  omega
theorem add_two_mul_self_le_two_pow (y : ℕ) : (y + 2) * (y + 2) ≤ 2 ^ (y + 3) := by
  induction y with
  | zero => decide
  | succ y ih => have := (y + 2).lt_two_pow_self; rw [Nat.add_right_comm y 1 3, pow_succ]; rw [pow_succ] at ih ⊢; nlinarith
theorem towerE_ack_six_le (j x : ℕ) : E j (ack 6 x) ≤ ack 6 (x + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [towerE_succ, ← add_assoc, ack_succ_succ]
    refine le_trans ?_ (ack_mono_right 5 ih)
    generalize E j (ack 6 x) = y
    refine le_trans ?_ (((ack_succ_succ 3 y).ge.trans (ack_succ_right_le_ack_succ_left 4 y)))
    refine le_trans ?_ ((two_pow_add_two_le_ack_three _).trans (ack_mono_right 3 ((two_pow_add_two_le_ack_three (y + 1)).trans (ack_succ_right_le_ack_succ_left 3 y))))
    exact (Nat.pow_le_pow_left (y + 2).lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos
      (le_add_right (add_two_mul_self_le_two_pow y))))
theorem towerE_le_ack_six (p : 2 * j ≤ x) : E j x ≤ ack 6 x := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ x by omega)
  have := y.lt_two_pow_self
  exact (towerE_mono (le_trans (by rw [pow_add]; omega) ((two_pow_add_two_le_ack_three y).trans (ack_mono_left y (by omega))))).trans (towerE_ack_six_le j y)

end PureShimuraBounds2.K.SupportingConsequences
