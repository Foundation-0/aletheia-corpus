/- Reading edition
Provides reduction formulas modulo powers of P, depth and cardinality bounds, truncation
maps that are balanced, and existence of independent digit arrays agreeing with given ones
outside a small exceptional set.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.M.ModularVectorCouplingsAndTranslations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli

theorem reduction_apply (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  unfold ZeroDensityData2.upper_companion coordReduce
  change ((((E.w.galoisConjugateBasis 1).repr (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  unfold ZeroEstimates.Field.lift2
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem depth_le_exponent_sub (E : ZeroDensityData2 L) (r : ℕ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    r ≤ ⌈E.Z ^ 5⌉₊ - 2 * E.υ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
  have hBetaTPowLeLo : (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo := E.width_params_exist.1.2.2.2.2.1
  have hOneLeBeta3 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hTPowLeBeta
  have hOneLeLo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (by nlinarith)) hBetaTPowLeLo
  have hFiveLeP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.primeBound
  have hPPos : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeLogP : (1 : ℝ) ≤ Real.log (E.P : ℝ) := by
    have h5 : (1 : ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (by norm_num) hFiveLeP
    linarith
  have hPPowLe : ((E.P : ℝ)) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.hLoUpper
  have hLogPowLe : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.log E.sc.lo := by
    have := Real.log_le_log (pow_pos hPPos _) hPPowLe
    rw [Real.log_pow, Real.log_mul hPPos.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at this
    push_cast at this
    linarith
  have hsq : Real.sqrt E.Z ≤ E.Z := by
    have s0 := Real.sqrt_nonneg E.Z
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ E.Z by linarith)
    nlinarith
  have hlo : Real.log E.sc.lo ≤ E.Z := le_trans E.hLoPrimeBound hsq
  have hUpsilonLe : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
    by_contra hc
    push Not at hc
    have hOneLeUpsilon : (1 : ℝ) ≤ E.υ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hOneLeUpsilon) (sub_nonneg.2 hOneLeLogP)]
  have hZLeCube : E.Z ≤ E.Z ^ 3 := by nlinarith [pow_pos (show (0 : ℝ) < E.Z by linarith) 2]
  have hTripleCubeLeFifth : 3 * E.Z ^ 3 ≤ E.Z ^ 5 := by
    have h2 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    calc 3 * E.Z ^ 3 = E.Z ^ 3 * 3 := by ring
      _ ≤ E.Z ^ 3 * E.Z ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E.Z ^ 5 := by ring
  have hsum : (r : ℝ) + 2 * E.υ ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := by
    have := Nat.le_ceil (E.Z ^ 5)
    nlinarith
  have hSumLeCeilZPow : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast hsum
  omega

theorem card_div_upsilon_sq_le (κ : ℕ) (E : ZeroDensityData2 L) (h : E.withinBounds (κ + 2)) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  obtain ⟨hc, hZT, -⟩ := h
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hInvBetaLeTau : E.g.β⁻¹ ≤ E.sc.τ := E.width_params_exist.1.1.2
  have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
  have hBetaTPowLeLo : (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo := E.width_params_exist.1.2.2.2.2.1
  have hOneLeBeta3 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hTPowLeBeta
  have hBetaTLeLo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hBetaTPowLeLo
  have hOneLeLo : 1 ≤ E.sc.lo := by nlinarith
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    unfold ZeroDensityData2.Υ
    push_cast
    exact this
  have hLoLeUpsilonSq : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have hLoLeSq : E.sc.lo ≤ E.sc.lo ^ 2 := by nlinarith
    have hOneLeUpsilon2 : 1 ≤ (E.Υ : ℝ) := by linarith
    have : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    linarith
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.primeBound) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have hZPowPos : 0 < E.Z ^ κ := pow_pos (by linarith) _
  have hTLeTauMulUpsilonSq : E.sc.T ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have hBetaPos : 0 < E.g.β := by linarith
    have : E.g.β⁻¹ * (E.g.β * E.sc.T) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul hInvBetaLeTau (le_trans hBetaTLeLo hLoLeUpsilonSq) (by nlinarith) (by linarith [inv_pos.2 hBetaPos])
    rwa [← mul_assoc, inv_mul_cancel₀ hBetaPos.ne', one_mul] at this
  have hUpsilonPos : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hUpsilonPos (by positivity)]
  have hZPowAddTwo : E.Z ^ (κ + 2) = E.Z ^ κ * E.Z * E.Z := by ring
  have : (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z ^ (κ + 2) := by
    rw [hZPowAddTwo]
    have h32 : (32 : ℝ) * E.Z ^ κ ≤ E.Z * E.Z ^ κ := mul_le_mul_of_nonneg_right (by linarith) hZPowPos.le
    calc (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z * (32 * E.Z ^ κ) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ E.Z * (E.Z * E.Z ^ κ) := mul_le_mul_of_nonneg_left h32 (by linarith)
      _ = E.Z ^ κ * E.Z * E.Z := by ring
  linarith

theorem isBalanced_pi_map2 {ι D Δ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype Δ] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, Γ i → Δ) (hf : ∀ i, isBalancedMap (f i)) :
    isBalancedMap (fun (a : ∀ i, D → Γ i) (i : ι) (j : D) => f i (a i j)) := by
  classical
  intro c
  let e : {a : ∀ i, D → Γ i // (fun i j => f i (a i j)) = c} ≃ ∀ i (j : D), {g : Γ i // f i g = c i j} :=
    { toFun := fun a i j => ⟨a.1 i j, congrFun (congrFun a.2 i) j⟩
      invFun := fun b => ⟨fun i j => (b i j).1, funext fun i => funext fun j => (b i j).2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun b => funext fun i => funext fun j => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_pi, Fintype.card_pi]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hf i (c i j)

def truncateOrDefault (m q : ℕ) (x : ZMod q) (v : ZMod m) : ZMod m :=
  if x.val < m * (q / m) then ((x.val : ℕ) : ZMod m) else v

theorem mul_div_add_lt_mul {m Q y b : ℕ} (hy : y < m * Q) (hb : b < m) : m * (y / m) + b < m * Q := by
  have h1 : y / m < Q := Nat.div_lt_of_lt_mul hy
  have h2 : m * (y / m + 1) ≤ m * Q := Nat.mul_le_mul_left m h1
  rw [Nat.mul_succ] at h2
  omega

theorem isBalanced_truncateOrDefault (m q M : ℕ) [NeZero m] [NeZero q] [NeZero M] :
    isBalancedMap (fun p : ZMod q × (ZMod m × ZMod M) => (truncateOrDefault m q p.1 p.2.1, p.2.2)) := by
  classical
  rintro ⟨a, b⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqm : m * (q / m) ≤ q := Nat.mul_div_le q m
  have ha : a.val < m := ZMod.val_lt a
  let e : {p : ZMod q × (ZMod m × ZMod M) // (truncateOrDefault m q p.1 p.2.1, p.2.2) = (a, b)} ≃ ZMod q :=
    { toFun := fun p => if p.1.1.val < m * (q / m) then ((m * (p.1.1.val / m) + p.1.2.1.val : ℕ) : ZMod q) else p.1.1
      invFun := fun y => if hy : y.val < m * (q / m) then
          ⟨(((m * (y.val / m) + a.val : ℕ) : ZMod q), (((y.val : ℕ) : ZMod m), b)), by
            have hlt := mul_div_add_lt_mul hy ha
            have hValEq14 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
            simp only [truncateOrDefault, hValEq14, hlt, ite_true, Prod.mk.injEq, and_true]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]⟩
        else ⟨(y, (a, b)), by simp [truncateOrDefault, hy]⟩
      left_inv := by
        rintro ⟨⟨x, v, b'⟩, hp⟩
        simp only [Prod.mk.injEq] at hp
        obtain ⟨hR, rfl⟩ := hp
        by_cases hx : x.val < m * (q / m)
        · have hValLtMod : v.val < m := ZMod.val_lt v
          have hlt := mul_div_add_lt_mul hx hValLtMod
          have hValEq14 : ((m * (x.val / m) + v.val : ℕ) : ZMod q).val = m * (x.val / m) + v.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have hQuotientEq : (m * (x.val / m) + v.val) / m = x.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hValLtMod, add_zero]
          have hModEqVal : (m * (x.val / m) + v.val) % m = v.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hValLtMod]
          simp only [truncateOrDefault, hx, ite_true] at hR
          simp only [hx, ite_true, hValEq14, hlt, dite_true, hQuotientEq]
          apply Subtype.ext
          simp only [Prod.mk.injEq]
          refine ⟨?_, ?_, trivial⟩
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (mul_div_add_lt_mul hx ha) hqm), ← hR,
              ZMod.val_natCast]
            exact Nat.div_add_mod x.val m
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, hModEqVal]
        · simp only [truncateOrDefault, hx, ite_false] at hR
          subst hR
          simp [hx]
      right_inv := by
        intro y
        by_cases hy : y.val < m * (q / m)
        · have hlt := mul_div_add_lt_mul hy ha
          have hValEq14 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have hQuotientEq : (m * (y.val / m) + a.val) / m = y.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]
          simp only [hy, dite_true, hValEq14, hlt, ite_true, hQuotientEq]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.div_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt y)]
        · simp [hy] }
  rw [Nat.card_congr e, Nat.card_zmod]
  simp [Fintype.card_prod, ZMod.card]

theorem exists_lift_agreeing_mod {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (m N : ℕ) [NeZero m] [NeZero N] (hmN : m ∣ N) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, SampleDomain → ResidueVector D (q i)) (hX : Uniform2 fun o i => X i o) :
    ∃ approxX2 : ι → SampleDomain → ResidueVector D N, Uniform2 (fun o i => approxX2 i o) ∧
      ∀ i, prob (fun o => ∃ j, (((approxX2 i o j).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
        Fintype.card D * m / q i := by
  classical
  obtain ⟨M, rfl⟩ := hmN
  have : NeZero M := ⟨fun h => NeZero.ne (m * M) (by rw [h, mul_zero])⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nonempty (ι → D → ZMod m × ZMod M) := ⟨fun _ _ => (0, 0)⟩
  obtain ⟨V, hV, hind⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (ι → D → ZMod m × ZMod M) hX.1
  have hNondegPair12 : Uniform2 (pair2 (fun o i => X i o) V) := nondegenerate_pair_iff.2 ⟨hX, hV, hind.symm⟩
  let e : (∀ i, ResidueVector D (q i)) × (ι → D → ZMod m × ZMod M) ≃ ∀ i, D → ZMod (q i) × (ZMod m × ZMod M) :=
    { toFun := fun p i j => (p.1 i j, p.2 i j)
      invFun := fun b => (fun i j => (b i j).1, fun i j => (b i j).2)
      left_inv := fun p => rfl
      right_inv := fun b => rfl }
  have hPairEquivNondeg : Uniform2 (fun o => e (pair2 (fun o i => X i o) V o)) := Locality.nondegenerate_comp_equiv hNondegPair12 e
  have hCompNondeg := hPairEquivNondeg.comp (isBalanced_pi_map2 (D := D)
    (fun i (p : ZMod (q i) × (ZMod m × ZMod M)) => (truncateOrDefault m (q i) p.1 p.2.1, p.2.2))
    (fun i => isBalanced_truncateOrDefault m (q i) M))
  let splitEquiv : (ι → D → ZMod m × ZMod M) ≃ (ι × D → ZMod m) × (ι × D → ZMod M) :=
    { toFun := fun y => (fun k => (y k.1 k.2).1, fun k => (y k.1 k.2).2)
      invFun := fun z i j => (z.1 (i, j), z.2 (i, j))
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  have hSplitNondeg := Locality.nondegenerate_comp_equiv hCompNondeg splitEquiv
  obtain ⟨hR, hRProperties⟩ := ZetaTheory.RealizationSystem.liftWithHigh (D := ι × D) (k := m) (M := M)
    (fun o k => truncateOrDefault m (q k.1) (X k.1 o k.2) (V o k.1 k.2).1) (fun o k => (V o k.1 k.2).2) hSplitNondeg
  refine ⟨fun i o j => (((truncateOrDefault m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
    ZMod (m * M)), Locality.nondegenerate_comp_equiv hR (Equiv.curry ι D (ZMod (m * M))), fun i => ?_⟩
  have hQPos14 : 0 < q i := Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hsub : prob (fun o => ∃ j, (((((truncateOrDefault m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
      ZMod (m * M)).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
      prob (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    obtain ⟨j, hj⟩ := ho
    refine ⟨j, le_of_not_gt fun hlt => hj ?_⟩
    rw [hRProperties o (i, j)]
    simp only [truncateOrDefault, hlt, ite_true]
  have hunion : prob (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) ≤
      ∑ j : D, prob (fun o => m * (q i / m) ≤ (X i o j).val) := by
    unfold AuxiliaryTheory.PrimeCoordinates.prob
    have hExistsEqUnion : {ω : SampleDomain | ∃ j, m * (q i / m) ≤ (X i ω j).val} = ⋃ j, {ω : SampleDomain | m * (q i / m) ≤ (X i ω j).val} := by
      ext ω
      simp
    rw [hExistsEqUnion]
    exact measureReal_iUnion_fintype_le _
  have hXiNondeg : Uniform2 (X i) := (nondegenerate_family_iff.1 hX).1 i
  have hTailProbBound : ∀ j : D, prob (fun o => m * (q i / m) ≤ (X i o j).val) ≤ (m : ℝ) / q i := by
    intro j
    have hEvalNondeg := hXiNondeg.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : D => ZMod (q i)) j)
      (fun z => ⟨fun _ => z, rfl⟩))
    have hj : prob (fun o => m * (q i / m) ≤ (X i o j).val) =
        FiniteEntropy.prob (fun z : ZMod (q i) => m * (q i / m) ≤ z.val) :=
      Locality.prob_uniform_pred hEvalNondeg (fun z : ZMod (q i) => m * (q i / m) ≤ z.val)
    rw [hj]
    unfold FiniteEntropy.prob
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤
        (Finset.Ico (m * (q i / m)) (q i)).card := by
      apply Finset.card_le_card_of_injOn ZMod.val
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hz, ZMod.val_lt z⟩
      · exact (ZMod.val_injective _).injOn
    rw [Nat.card_Ico] at hc
    have h1 := Nat.mod_add_div (q i) m
    have h2 := Nat.mod_lt (q i) hm
    have h3 : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤ m := by omega
    convert (Nat.cast_le (α := ℝ)).2 h3 using 3
    ext z
    simp
  calc _ ≤ _ := hsub
    _ ≤ _ := hunion
    _ ≤ ∑ _j : D, (m : ℝ) / q i := Finset.sum_le_sum fun j _ => hTailProbBound j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem exists_disjoint_uniform_copy : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q q' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) → E.jointlyNondegenerate X →
      E.jointlyNondegenerate W →
      ∃ (approxX2 : ι → SampleDomain → ResidueVector E.w.D (levelModulus E 2)) (D : ι → SampleDomain → ResidueVector E.w.D (levelModulus E 3))
        (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
        E.jointlyNondegenerate approxX2 ∧ (∀ i, prob (fun ω => E.upper_companion r (approxX2 i) ω ≠ E.upper_companion r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) ∧
        E.jointlyNondegenerate D ∧ Uniform2 (fun ω => ((fun i => approxX2 i ω), (fun i => D i ω))) ∧
        Uniform2 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        Uniform2 (fun ω => ((fun i => approxX2 i ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
        AuxiliaryTheory.PrimeCoordinates.Indep (fun ω => ((fun i => approxX2 i ω), (fun i => W i ω))) (fun ω i => D i ω) := by
  intro κ
  refine ⟨κ + 2, fun E hE ι _ _ r q q' _ _ X W _ hr hq hX hW => ?_⟩
  have hPPowNeZero : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ levelModulus E 2 := pow_dvd_pow _ (depth_le_exponent_sub E r hr)
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have hUpsilonSqPos : 0 < E.Υ ^ 2 := by
    show 0 < (E.P ^ E.υ) ^ 2
    exact pow_pos (pow_pos hP0 _) 2
  obtain ⟨approxX2, hCAgreement, hCProperties⟩ := exists_lift_agreeing_mod (E.P ^ r) (levelModulus E 2) hdvd q X hX
  obtain ⟨supportC, hI1⟩ := hCAgreement.1
  obtain ⟨supportW, hI2⟩ := hW.1
  have hNondegPair12 : DependsOn (fun ω => ((fun i => approxX2 i ω), (fun i => W i ω))) ((supportC ∪ supportW : Finset CoordSlot) : Set CoordSlot) :=
    fun x y h => Prod.ext (hI1 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))))
      (hI2 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))))
  have hCDependsOnUnion : DependsOn (fun ω i => approxX2 i ω) ((supportC ∪ supportW : Finset CoordSlot) : Set CoordSlot) :=
    fun x y h => congrArg Prod.fst (hNondegPair12 h)
  obtain ⟨pairMap, J, hIJ, hPairNondeg, hDependence2⟩ :=
    AuxiliaryTheory.PrimeCoordinates.exists_disjoint_uniform_copy ((ι → ResidueVector E.w.D (levelModulus E 3)) × (ι → ResidueVector E.w.D (E.complementModulus r))) (supportC ∪ supportW)
  have hDependsOnJ : DependsOn pairMap (J : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hDependence2
  have hFstDependsOn : DependsOn (fun ω i => (pairMap ω).1 i) (J : Set CoordSlot) := fun x y h => congrArg Prod.fst (hDependsOnJ h)
  have hPairNondeg12 : Uniform2 (pair2 (fun ω i => (pairMap ω).1 i) (fun ω i => (pairMap ω).2 i)) := hPairNondeg
  have hFstNondeg : Uniform2 (fun ω i => (pairMap ω).1 i) := (nondegenerate_pair_iff.1 hPairNondeg12).1
  refine ⟨approxX2, fun i ω => (pairMap ω).1 i, fun i ω => (pairMap ω).2 i, hCAgreement, fun i => ?_, hFstNondeg,
    nondegenerate_pair_iff.2 ⟨hCAgreement, hFstNondeg, indep_of_disjoint_supports hCDependsOnUnion hFstDependsOn hIJ⟩, hPairNondeg12,
    nondegenerate_pair_iff.2 ⟨hCAgreement, hPairNondeg12, indep_of_disjoint_supports hCDependsOnUnion hDependsOnJ hIJ⟩, indep_of_disjoint_supports hNondegPair12 hFstDependsOn hIJ⟩
  have hsub : prob (fun ω => E.upper_companion r (approxX2 i) ω ≠ E.upper_companion r (X i) ω) ≤
      prob (fun o => ∃ j, (((approxX2 i o j).val : ℕ) : ZMod (E.P ^ r)) ≠ (((X i o j).val : ℕ) : ZMod (E.P ^ r))) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    by_contra hn
    push Not at hn
    exact ho (funext fun j => by rw [reduction_apply, reduction_apply]; exact hn j)
  have hQPos14 : (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast hq i
  have hQiPos : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hUpsilonPos : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast hUpsilonSqPos
  have hQuotientEq : (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hQiPos hUpsilonPos]
    push_cast
    have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hQPos14 hCardNonneg]
  calc _ ≤ _ := hsub
    _ ≤ _ := hCProperties i
    _ ≤ _ := hQuotientEq
    _ ≤ _ := card_div_upsilon_sq_le κ E hE

end Moduli

end ZetaTheory.ZeroDensityData2

end
