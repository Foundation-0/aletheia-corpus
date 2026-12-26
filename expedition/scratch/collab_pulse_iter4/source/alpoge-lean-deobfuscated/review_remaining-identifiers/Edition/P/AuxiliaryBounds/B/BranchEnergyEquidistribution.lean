/- Reading edition
Proves counting lemmas for integer lifts of residue vectors, translation invariance, and
affine progressions. These combine to show branch energies gathered at prime powers
equidistribute, with error at most Pⁿ/N′.
-/

module
public import P.AuxiliaryBounds.I.IdealCosetBranchCertificates
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.EnergyEquidistribution
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

private theorem integerLift_add_single {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℤ O) {q : ℕ} (x : ResidueVector D q) (j : D) (z : ZMod q) :
    lift2 b (x + Pi.single j z) = lift2 b x + (((x j + z).val : ℤ) - ((x j).val : ℤ)) • b j := by
  unfold lift2
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [sub_smul]
  · intro c _ hc
    simp [Pi.single_eq_of_ne hc]
  · intro h
    exact absurd (Finset.mem_univ j) h

private theorem dvd_val_add_sub_val {q Y : ℕ} [NeZero q] (hYDvd : Y ∣ q) (a z : ZMod q) (hz : Y ∣ z.val) :
    (Y : ℤ) ∣ ((a + z).val : ℤ) - (a.val : ℤ) := by
  rw [ZMod.val_add]
  have h := Nat.mod_add_div (a.val + z.val) q
  have h' : (((a.val + z.val) % q : ℕ) : ℤ) + (q : ℤ) * ((a.val + z.val) / q : ℕ) = a.val + z.val := by
    exact_mod_cast h
  have e : (((a.val + z.val) % q : ℕ) : ℤ) - (a.val : ℤ) =
      (z.val : ℤ) - (q : ℤ) * ((a.val + z.val) / q : ℕ) := by
    linarith
  rw [e]
  exact dvd_sub (Int.natCast_dvd_natCast.2 hz) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hYDvd) _)

private theorem add_mul_mod_mul_eq {Y N' r s : ℕ} (hr : r < Y) (hN : 0 < N') :
    (r + Y * s) % (Y * N') = r + Y * (s % N') := by
  have h := Nat.mod_add_div s N'
  have e : r + Y * s = (r + Y * (s % N')) + (Y * N') * (s / N') := by
    conv_lhs => rw [← h]
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have hk : s % N' + 1 ≤ N' := Nat.mod_lt s hN
  calc r + Y * (s % N') < Y + Y * (s % N') := Nat.add_lt_add_right hr _
    _ = Y * (s % N' + 1) := by ring
    _ ≤ Y * N' := Nat.mul_le_mul_left Y hk

private theorem card_filter_affine_progression_le {m N' : ℕ} [NeZero m] [NeZero N'] (c v : ZMod m) (hWitness : IsUnit v)
    (S : Finset (ZMod m)) :
    ((Finset.univ.filter fun t : ZMod N' => c + ((t.val : ℕ) : ZMod m) * v ∈ S).card : ℝ) ≤
      S.card * ((N' : ℝ) / m + 1) := by
  classical
  have hsub : (Finset.univ.filter fun t : ZMod N' => c + ((t.val : ℕ) : ZMod m) * v ∈ S) ⊆
      S.biUnion fun z => Finset.univ.filter fun t : ZMod N' => ((t.val : ℕ) : ZMod m) = (z - c) * ↑hWitness.unit⁻¹ := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨_, ht, ?_⟩
    rw [add_sub_cancel_left]
    rw [mul_assoc, hWitness.mul_val_inv, mul_one]
  have hResidueFiberCardLe : ∀ z : ZMod m,
      ((Finset.univ.filter fun t : ZMod N' => ((t.val : ℕ) : ZMod m) = z).card : ℝ) ≤ (N' : ℝ) / m + 1 := by
    intro z
    have hle : (Finset.univ.filter fun t : ZMod N' => ((t.val : ℕ) : ZMod m) = z).card ≤
        (Finset.range (N' / m + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun t => t.val / m) ?_ ?_
      · intro t _
        simp only [Finset.coe_range, Set.mem_Iio]
        have := Nat.div_le_div_right (c := m) (ZMod.val_lt t).le
        omega
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        have hxy' : x.val / m = y.val / m := hxy
        have hValModEq : x.val % m = y.val % m := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hx.trans hy.symm)
        have h1 := Nat.div_add_mod x.val m
        have h2 := Nat.div_add_mod y.val m
        exact ZMod.val_injective _ (by rw [← h1, ← h2, hxy', hValModEq])
    rw [Finset.card_range] at hle
    have h3 : ((N' / m : ℕ) : ℝ) ≤ (N' : ℝ) / m := Nat.cast_div_le
    calc _ ≤ ((N' / m + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      _ ≤ _ := by push_cast; linarith
  calc _ ≤ ((S.biUnion fun z => Finset.univ.filter fun t : ZMod N' =>
          ((t.val : ℕ) : ZMod m) = (z - c) * ↑hWitness.unit⁻¹).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ z ∈ S, ((Finset.univ.filter fun t : ZMod N' =>
          ((t.val : ℕ) : ZMod m) = (z - c) * ↑hWitness.unit⁻¹).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, ((N' : ℝ) / m + 1) := Finset.sum_le_sum fun z _ => hResidueFiberCardLe _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem card_filter_add_translate {G : Type} [AddGroup G] [Fintype G] [DecidableEq G] (R : G → Prop)
    [DecidablePred R] (g : G) :
    (Finset.univ.filter fun t => R (t + g)).card = (Finset.univ.filter R).card := by
  refine Finset.card_bij (fun t _ => t + g) ?_ ?_ ?_
  · intro t ht
    simpa using ht
  · intro a _ b _ h
    exact add_right_cancel h
  · intro y hy
    exact ⟨y - g, by simpa using hy, by simp⟩

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}

theorem gatherAt_energy_equidistributed (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    [NeZero (w.cosetFiberSize Y N')] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ w.SubFamily) (hCompatible6 : Y < (P : ℕ))
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (a : ZMod Y) (s : ZMod ((P : ℕ) ^ n)) (S : Finset (ZMod ((P : ℕ) ^ n))) :
    ((Finset.univ.filter fun t : ZMod (w.cosetFiberSize Y N') =>
        w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (T.energy β N' (a, t))) - s ∈ S).card : ℝ) / Fintype.card (ZMod (w.cosetFiberSize Y N')) ≤
      (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  have hψ : ∀ a a' x x', lift2 (w.galoisConjugateBasis β) (T.energy β N' (a, x)) - lift2 (w.galoisConjugateBasis β) (T.energy β N' (a', x')) ∈ T.𝔞 ↔
      a = a' := (T.exists_equiv_sub_mem_ideal_iff β N').choose_spec
  obtain ⟨j, hj⟩ := w.exists_is_unit_basis_image hP β n
  obtain ⟨C, hC⟩ : ∃ C : Finset (ResidueVector w.D (Y * N')),
      C = Finset.univ.filter fun x => ((T.energy β N').symm x).1 = a := ⟨_, rfl⟩
  have hMemCIffFst : ∀ x, x ∈ C ↔ ((T.energy β N').symm x).1 = a := by
    intro x
    rw [hC]
    simp
  have hMemCIffSubMemIdeal : ∀ x, x ∈ C ↔ lift2 (w.galoisConjugateBasis β) x - lift2 (w.galoisConjugateBasis β) (T.energy β N' (a, 0)) ∈ T.𝔞 := by
    intro x
    have h := hψ ((T.energy β N').symm x).1 a ((T.energy β N').symm x).2 0
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
    rw [hMemCIffFst]
    exact h.symm
  have hFilterCount : ∀ (R : ResidueVector w.D (Y * N') → Prop) [DecidablePred R],
      (Finset.univ.filter fun t : ZMod (w.cosetFiberSize Y N') => R (T.energy β N' (a, t))).card = (C.filter R).card := by
    intro R _
    refine Finset.card_bij (fun t _ => T.energy β N' (a, t)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨(hMemCIffFst _).2 (by simp), ht⟩
    · intro t₁ _ t₂ _ h
      exact (Prod.mk.inj ((T.energy β N').injective h)).2
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hx1 := (hMemCIffFst x).1 hx.1
      have hxe : T.energy β N' (a, ((T.energy β N').symm x).2) = x := by
        rw [← hx1, Prod.mk.eta, Equiv.apply_symm_apply]
      refine ⟨((T.energy β N').symm x).2, ?_, hxe⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hxe]
      exact hx.2
  have hCardCEq : (C.card : ℝ) = w.cosetFiberSize Y N' := by
    have h := hFilterCount (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.card_univ, ZMod.card] at h
    exact_mod_cast h.symm
  have hYMemIdeal : ((Y : ℕ) : 𝓞 L) ∈ T.𝔞 := by
    have h := Ideal.absNorm_mem T.𝔞
    rwa [T.absNorm_eq] at h
  obtain ⟨e, he⟩ : ∃ e : ZMod N' → ResidueVector w.D (Y * N'),
      e = fun t => Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N')) := ⟨_, rfl⟩
  have het : ∀ t, e t = Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N')) := fun t => by rw [he]
  have hinv : ∀ x t, lift2 (w.galoisConjugateBasis β) (x + e t) - lift2 (w.galoisConjugateBasis β) x ∈ T.𝔞 := by
    intro x t
    rw [het, integerLift_add_single, add_sub_cancel_left]
    have hd : (Y : ℤ) ∣ (((x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val : ℤ) - ((x j).val : ℤ)) := by
      apply dvd_val_add_sub_val (dvd_mul_right Y N')
      rw [ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (dvd_mul_right Y N')).2 (dvd_mul_left Y t.val)
    obtain ⟨k, hk⟩ := hd
    rw [hk, zsmul_eq_mul]
    push_cast
    exact T.𝔞.mul_mem_right _ (T.𝔞.mul_mem_right _ hYMemIdeal)
  have hAddEMemCIff : ∀ x t, x + e t ∈ C ↔ x ∈ C := by
    intro x t
    rw [hMemCIffSubMemIdeal, hMemCIffSubMemIdeal]
    constructor
    · intro h
      have h' := T.𝔞.sub_mem h (hinv x t)
      rwa [sub_sub_sub_cancel_left] at h'
    · intro h
      have h' := T.𝔞.add_mem (hinv x t) h
      rwa [sub_add_sub_cancel] at h'
  have hshift : ∀ t, (C.filter fun x => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (x + e t)) - s ∈ S).card =
      (C.filter fun x => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) x) - s ∈ S).card := by
    intro t
    refine Finset.card_bij (fun x _ => x + e t) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨(hAddEMemCIff x t).2 hx.1, hx.2⟩
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨y - e t, ?_, sub_add_cancel y (e t)⟩
      simp only [Finset.mem_filter, sub_add_cancel]
      exact ⟨(hAddEMemCIff (y - e t) t).1 (by rw [sub_add_cancel]; exact hy.1), hy.2⟩
  have hsum : (N' : ℝ) * (C.filter fun x => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) x) - s ∈ S).card =
      ∑ x ∈ C, ((Finset.univ.filter fun t : ZMod N' => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (x + e t)) - s ∈ S).card : ℝ) := by
    have h : ∑ t : ZMod N', ((C.filter fun x => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (x + e t)) - s ∈ S).card : ℝ) =
        (N' : ℝ) * (C.filter fun x => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) x) - s ∈ S).card := by
      simp only [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← h]
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have hcop : Nat.Coprime Y (P : ℕ) :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt (NeZero.pos Y) hCompatible6))
  have hYIsUnit : IsUnit ((Y : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime Y ((P : ℕ) ^ n)).2 (Nat.Coprime.pow_right n hcop)
  obtain ⟨u, hu⟩ : ∃ u, u = w.primePowerReduction P n (w.galoisConjugateBasis β j) := ⟨_, rfl⟩
  obtain ⟨v, hvEqYMulU⟩ : ∃ v : ZMod ((P : ℕ) ^ n), v = (Y : ZMod ((P : ℕ) ^ n)) * u := ⟨_, rfl⟩
  have hWitness : IsUnit v := by
    rw [hvEqYMulU, hu]
    exact hYIsUnit.mul hj
  have hShiftFilterCardLe : ∀ x, ((Finset.univ.filter fun t : ZMod N' => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (x + e t)) - s ∈ S).card : ℝ) ≤
      S.card * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1) := by
    intro x
    obtain ⟨r, hrEqMod⟩ : ∃ r, r = (x j).val % Y := ⟨_, rfl⟩
    obtain ⟨s0, hQuotEqDiv⟩ : ∃ s0, s0 = (x j).val / Y := ⟨_, rfl⟩
    have hValEqRemAddMul : (x j).val = r + Y * s0 := by
      rw [hrEqMod, hQuotEqDiv]
      exact (Nat.mod_add_div _ _).symm
    have hr : r < Y := hrEqMod ▸ Nat.mod_lt _ (NeZero.pos Y)
    have hs0 : s0 < N' := hQuotEqDiv ▸ Nat.div_lt_of_lt_mul (ZMod.val_lt _)
    obtain ⟨c0, hc0⟩ : ∃ c0 : ZMod ((P : ℕ) ^ n),
        c0 = w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) x) - s - ((Y * s0 : ℕ) : ZMod ((P : ℕ) ^ n)) * u := ⟨_, rfl⟩
    have key : ∀ t : ZMod N', w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (x + e t)) - s ∈ S ↔
        c0 + (((t + (s0 : ZMod N')).val : ℕ) : ZMod ((P : ℕ) ^ n)) * v ∈ S := by
      intro t
      have hShiftedValEq : (x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val = r + Y * (t + (s0 : ZMod N')).val := by
        rw [ZMod.val_add (x j), ZMod.val_natCast, Nat.add_mod_mod, ZMod.val_add t, ZMod.val_cast_of_lt hs0, hValEqRemAddMul,
          show r + Y * s0 + t.val * Y = r + Y * (t.val + s0) by ring]
        exact add_mul_mod_mul_eq hr (NeZero.pos N')
      have hrd : w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (x + e t)) - s =
          c0 + (((t + (s0 : ZMod N')).val : ℕ) : ZMod ((P : ℕ) ^ n)) * v := by
        rw [het, integerLift_add_single, map_add, map_zsmul, hShiftedValEq, hValEqRemAddMul, zsmul_eq_mul, hc0, hvEqYMulU, hu]
        push_cast
        ring
      rw [hrd]
    rw [Finset.filter_congr (fun t _ => key t)]
    have h := card_filter_add_translate (fun t : ZMod N' => c0 + ((t.val : ℕ) : ZMod ((P : ℕ) ^ n)) * v ∈ S)
      (s0 : ZMod N')
    rw [h]
    exact card_filter_affine_progression_le c0 v hWitness S
  have hM : (0 : ℝ) < w.cosetFiberSize Y N' := by exact_mod_cast NeZero.pos _
  have hNPrimePos : (0 : ℝ) < N' := by exact_mod_cast NeZero.pos _
  have hm0 : (0 : ℝ) < ((P : ℕ) ^ n : ℕ) := by exact_mod_cast NeZero.pos _
  have hCardSLePPow : (S.card : ℝ) ≤ ((P : ℕ) ^ n : ℕ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card] at h
    exact_mod_cast h
  have hbound : (N' : ℝ) * (C.filter fun x => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) x) - s ∈ S).card ≤
      (w.cosetFiberSize Y N' : ℝ) * (S.card * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1)) := by
    rw [hsum]
    calc _ ≤ ∑ _x ∈ C, ((S.card : ℝ) * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1)) := Finset.sum_le_sum fun x _ => hShiftFilterCardLe x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hCardCEq]
  have hF : ((Finset.univ.filter fun t : ZMod (w.cosetFiberSize Y N') =>
      w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (T.energy β N' (a, t))) - s ∈ S).card : ℝ) =
      (C.filter fun x => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) x) - s ∈ S).card := by
    exact_mod_cast hFilterCount (fun x => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) x) - s ∈ S)
  rw [hF, ZMod.card, ZMod.card, div_le_iff₀ hM]
  have hCastPPow : (((P : ℕ) : ℝ) ^ n) = (((P : ℕ) ^ n : ℕ) : ℝ) := by push_cast; rfl
  rw [hCastPPow]
  generalize ((C.filter fun x => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) x) - s ∈ S).card : ℝ) = K at hbound ⊢
  generalize (((P : ℕ) ^ n : ℕ) : ℝ) = m at hbound hCardSLePPow hm0 ⊢
  generalize (S.card : ℝ) = c at hbound hCardSLePPow ⊢
  generalize (w.cosetFiberSize Y N' : ℝ) = M at hbound hM ⊢
  have hCountFactorEq : M * (c * ((N' : ℝ) / m + 1)) = (M * (c / m + c / N')) * N' := by
    field_simp
  rw [hCountFactorEq] at hbound
  have h2 : K ≤ M * (c / m + c / N') := by
    rw [mul_comm] at hbound
    exact le_of_mul_le_mul_right hbound hNPrimePos
  have h3 : c / N' ≤ m / N' := div_le_div_of_nonneg_right hCardSLePPow hNPrimePos.le
  calc K ≤ M * (c / m + c / N') := h2
    _ ≤ M * (c / m + m / N') := mul_le_mul_of_nonneg_left (by linarith) hM.le
    _ = (c / m + m / N') * M := by ring

end ZeroEstimates.Field.Quantitative2.EnergyEquidistribution
