/- Reading edition
Proves a modular carry-decomposition identity and establishes nondegeneracy, exact lift
recovery, tail determinacy, and high-probability linear recurrence relations for both the
base-s and small-modulus digit towers.
-/

module
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.ZeroEstimates.M.MixedRadixZModEquivalences
public import P.ZeroEstimates.B.BackwardRecurrenceBoundsAndIndependence

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace TowerDigitHelpers

theorem zmod_carry_decomposition (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') (x : ℕ) (y : ZMod m) :
    ((((x : ℤ) + (s : ℤ) * (y.val : ℤ)) : ℤ) : ZMod m') =
      ((((x : ZMod s)).val + s * (y + ((x / s : ℕ) : ZMod m)).val : ℕ) : ZMod m') := by
  have e : y + ((x / s : ℕ) : ZMod m) = ((y.val + x / s : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ZMod.val_natCast, e, ZMod.val_natCast, ← cast_add_mul_eq_mod_add_mul_carry s m m' x y.val hm]
  push_cast
  ring

end TowerDigitHelpers

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace ChainGluingData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem nondegenerate_coordReduce_digit : ∀ d k, G.n - k = d → k ≤ G.n → Uniform2 (fun ω => coordReduce b (G.M k) (G.largeRecursionAtLevel k ω)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = G.n := by omega
    subst hk'
    have hM : G.B₀ = G.M G.n := (RecurrenceIndependence.M_n_eq_B0 G).symm
    have h := Locality.nondegenerate_comp_equiv (RecurrenceIndependence.nondegenerate_z G)
      (Equiv.piCongrRight fun _ : D => (ZMod.ringEquivCongr hM).toEquiv)
    convert h using 1
    funext ω
    funext j
    apply ZMod.val_injective
    rw [RecurrenceIndependence.digit_top_eq_integerLift_Z G ω, RecurrenceIndependence.coordReduce_integerLift_apply, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [← hM]; exact ZMod.val_lt _)]
    simp only [Equiv.piCongrRight_apply, Pi.map_apply]
    exact (ZMod.ringEquivCongr_val hM (G.Z ω j)).symm
  | succ d ih =>
    intro k hd hk
    have hUpper13 : k < G.n := by omega
    have : NeZero G.s := ⟨(RecurrenceIndependence.step_pos G).ne'⟩
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk : G.s * G.M (k + 1) = G.M k := (RecurrenceIndependence.modulus_eq_step_mul_succ_of_lt G hUpper13).symm
    have hIndep := Indep.shearMatrix hY (RecurrenceIndependence.indep_X_coordReduce_digit_succ G hUpper13).symm
      (fun x : ResidueVector D (G.stepModulus k) => Equiv.addRight (fun j => (((x j).val / G.s : ℕ) : ZMod (G.M (k + 1)))))
    have hs := RecurrenceIndependence.step_dvd_topModulus G k
    have hA : Uniform2 (fun ω => fun j => (((G.X k ω j).val : ℕ) : ZMod G.s)) := by
      have hf : Function.Surjective ((ZMod.castHom hs (ZMod G.s)).toAddMonoidHom.compLeft D) := by
        intro y
        choose f hf using fun j => ZMod.ringHom_surjective (ZMod.castHom hs (ZMod G.s)) (y j)
        exact ⟨f, funext hf⟩
      have h := Uniform2.comp (RecurrenceIndependence.nondegenerate_coord6 G hUpper13) (uniform_fibers_surjective_add_hom _ hf)
      convert h using 1
      funext ω
      funext j
      exact (ZMod.cast_eq_val (G.X k ω j)).symm
    have hIndepMap := hIndep.2.symm.mono
      (Locality.determined_comp (G.X k) fun x : ResidueVector D (G.stepModulus k) => fun j => (((x j).val : ℕ) : ZMod G.s))
      (Locality.factors_through_self _)
    have hP := nondegenerate_pair_iff.2 ⟨hA, hIndep.1, hIndepMap⟩
    have hR := Locality.nondegenerate_comp_equiv hP (TowerDigitHelpers.copySumMixedRadixEquiv (D := D) G.s (G.M (k + 1)) (G.M k) hMk)
    convert hR using 1
    funext ω
    funext j
    rw [TowerDigitHelpers.copySumMixedRadixEquiv_apply, RecurrenceIndependence.digit_eq_integerLift_coordReduce G hUpper13 ω, coordReduce_integerLift b,
      show ∀ t, coordReduce b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl,
      map_add, Finsupp.add_apply, repr_integerLift b, RecurrenceIndependence.repr_natCast_mul,
      RecurrenceIndependence.repr_iter_eq_coordReduce_val G (by omega : k + 1 ≤ G.n)]
    exact TowerDigitHelpers.zmod_carry_decomposition G.s (G.M (k + 1)) (G.M k) hMk _ _

theorem reduce_level_nondegenerate {k : ℕ} (hk : k ≤ G.n) : Uniform2 (fun ω => coordReduce b (G.M k) (G.largeRecursionAtLevel k ω)) :=
  G.nondegenerate_coordReduce_digit _ k rfl hk

theorem integerLift_reduce_level {k : ℕ} (hk : k ≤ G.n) : (fun ω => lift2 b (coordReduce b (G.M k) (G.largeRecursionAtLevel k ω))) = G.largeRecursionAtLevel k := by
  funext ω
  exact RecurrenceIndependence.integerLift_coordReduce_iter G hk ω

theorem digit_determinedBy_tail {k : ℕ} (hk : k ≤ G.n) :
    determinedBy (G.largeRecursionAtLevel k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) :=
  RecurrenceIndependence.digit_determinedBy_tail G hk

theorem digit_recurrence_prob_le {k : ℕ} (hk : k < G.n) :
    prob (fun ω => G.largeRecursionAtLevel k ω ≠ lift2 b (G.X k ω) + (G.s : 𝓞 L) * G.largeRecursionAtLevel (k + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
  have : NeZero G.s := ⟨(RecurrenceIndependence.step_pos G).ne'⟩
  have hY := G.reduce_level_nondegenerate (k := k + 1) (by omega)
  have hind : Indep (fun ω => coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω))
      (fun ω => (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) :=
    (RecurrenceIndependence.indep_X_coordReduce_digit_succ G hk).symm.mono (Locality.factors_through_self _)
      (Locality.determined_comp (G.X k) fun x : ResidueVector D (G.stepModulus k) =>
        b.equivFun.symm (fun j => (((x j).val / G.s : ℕ) : ℤ)))
  have hB : ∀ ω, maxCoordAbs b (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) ≤ G.M (k + 1) / G.u := by
    intro ω
    simp only [maxCoordAbs]
    refine Finset.sup_le fun j _ => ?_
    rw [RecurrenceIndependence.repr_equivFun_symm, Int.natAbs_natCast]
    have hx : (G.X k ω j).val < G.M (k + 1) * G.u :=
      (ZMod.val_lt (G.X k ω j)).trans_eq (by show G.stepModulus k = _; rw [RecurrenceIndependence.topModulus_eq_mul_succ G k, mul_comm])
    rw [RecurrenceIndependence.s_eq_base_factor_mul_q0 G, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ((Nat.div_lt_iff_lt_mul (RecurrenceIndependence.u_pos G)).2 hx).le
  have h := prob_integerLift_shift_ne_le b hY hind hB
  have hu : (0 : ℝ) < G.u := by exact_mod_cast RecurrenceIndependence.u_pos G
  have hMPos : (0 : ℝ) < G.M (k + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : ((G.M (k + 1) / G.u : ℕ) : ℝ) = (G.M (k + 1) : ℝ) / G.u :=
    Nat.cast_div (RecurrenceIndependence.u_dvd_M G _) hu.ne'
  refine (Locality.prob_congr fun ω => ?_).trans_le (h.trans (le_of_eq ?_))
  swap
  · rw [hc, mul_div_assoc, div_right_comm, div_self hMPos.ne', mul_one_div]
  rw [ne_eq, ne_eq, b.ext_elem_iff, b.ext_elem_iff]
  refine not_congr (forall_congr' fun j => ?_)
  clear h hind hB hY hc
  have hMk : G.M k = G.s * G.M (k + 1) := RecurrenceIndependence.modulus_eq_step_mul_succ_of_lt G hk
  have hW : b.repr (lift2 b (G.X k ω) + (G.s : 𝓞 L) * G.largeRecursionAtLevel (k + 1) ω) j =
      (((G.X k ω j).val + G.s * (coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω) j).val : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, repr_integerLift b, RecurrenceIndependence.repr_natCast_mul,
      RecurrenceIndependence.repr_iter_eq_coordReduce_val G (by omega : k + 1 ≤ G.n)]
    push_cast
    ring
  have h1 : b.repr (G.largeRecursionAtLevel k ω) j = ((((G.X k ω j).val + G.s * (coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω) j).val) % G.M k : ℕ) : ℤ) := by
    rw [RecurrenceIndependence.digit_eq_integerLift_coordReduce G hk ω, repr_integerLift b,
      show ∀ t, coordReduce b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl, hW,
      Int.cast_natCast, ZMod.val_natCast]
  have e2 : shiftByElement b (coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j =
      (((coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ZMod (G.M (k + 1))) := by
    show (coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω) j) + ((b.repr (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j : ℤ) : ZMod (G.M (k + 1))) = _
    rw [RecurrenceIndependence.repr_equivFun_symm, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : b.repr (lift2 b (shiftByElement b (coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))))) j =
      ((((coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω) j).val + (G.X k ω j).val / G.s) % G.M (k + 1) : ℕ) : ℤ) := by
    rw [repr_integerLift b, e2, ZMod.val_natCast]
  have h3 : b.repr (lift2 b (coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω)) + (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) j =
      (((coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, repr_integerLift b, RecurrenceIndependence.repr_equivFun_symm]
    push_cast
    ring
  rw [h1, hW, h2, h3, Nat.cast_inj, Nat.cast_inj, ← not_iff_not, ← ne_eq, ← ne_eq,
    TowerDigitHelpers.mod_ne_self_iff_le _ _ (Nat.pos_of_ne_zero (NeZero.ne _)),
    TowerDigitHelpers.mod_ne_self_iff_le _ _ (Nat.pos_of_ne_zero (NeZero.ne _)), hMk]
  exact TowerDigitHelpers.mul_le_add_mul_iff_le_add_div _ _ _ _ (RecurrenceIndependence.step_pos G)

theorem nondegenerate_coordReduce_small {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    Uniform2 (fun ω => coordReduce b (G.stepModulus k) (G.small (G.scaledTop c₀) k ω)) := by
  have h := (Indep.shearMatrix (RecurrenceIndependence.nondegenerate_coord6 G hk) (RecurrenceIndependence.indep_X_small_succ G c₀ hk)
    fun y : 𝓞 L => Equiv.addRight (coordReduce b (G.stepModulus k) (G.π k * y))).1
  convert h using 1
  funext ω
  rw [RecurrenceIndependence.small_eq_integerLift_coordReduce_step G _ hk ω, coordReduce_integerLift b, coordReduce_add b, coordReduce_integerLift b]
  rfl

theorem integerLift_coordReduce_small {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    (fun ω => lift2 b (coordReduce b (G.stepModulus k) (G.small (G.scaledTop c₀) k ω))) = G.small (G.scaledTop c₀) k := by
  funext ω
  rw [RecurrenceIndependence.small_eq_integerLift_coordReduce_step G _ hk ω, coordReduce_integerLift b]

theorem small_determinedBy_tail (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    determinedBy (G.small (G.scaledTop c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) :=
  RecurrenceIndependence.small_determinedBy_tail G c₀ hk

theorem small_recurrence_prob_le {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    prob (fun ω => G.small (G.scaledTop c₀) k ω ≠ lift2 b (G.X k ω) + G.π k * G.small (G.scaledTop c₀) (k + 1) ω) ≤
      1 / (G.u : ℝ) := by
  have hind : Indep (G.X k) (fun ω => G.π k * G.small (G.scaledTop c₀) (k + 1) ω) :=
    (RecurrenceIndependence.indep_X_small_succ G c₀ hk).mono (Locality.factors_through_self _)
      (Locality.determined_comp (G.small (G.scaledTop c₀) (k + 1)) fun y => G.π k * y)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast RecurrenceIndependence.u_pos G
  have hc1 : 1 ≤ c := G.law.one_le
  have hH := G.hOneLeLowerScale
  obtain ⟨side, hSideBound, hSide⟩ : ∃ side : ℕ, (∀ ω, maxCoordAbs b (G.small (G.scaledTop c₀) (k + 1) ω) ≤ side) ∧
      c ^ 4 * G.lowerScale * side * G.u ≤ G.stepModulus k := by
    rcases Nat.lt_or_ge (k + 1) G.n with hlt | hSumLe23
    · refine ⟨G.stepModulus (k + 1), fun ω => ?_, ?_⟩
      · rw [RecurrenceIndependence.small_eq_integerLift_coordReduce_step G _ hlt ω]
        exact (maxCoordAbs_integerLift_lt b _).le
      · have e : (G.stepModulus k : ℝ) = (G.u : ℝ) * ((G.stepModulus (k + 1) : ℝ) * (G.u : ℝ)) := by
          rw [RecurrenceIndependence.smallMod_step G hlt, RecurrenceIndependence.s_eq_base_factor_mul_q0 G]
          push_cast
          ring
        rw [e]
        have h0 : (0 : ℝ) ≤ (G.stepModulus (k + 1) : ℝ) * (G.u : ℝ) := by positivity
        calc c ^ 4 * G.lowerScale * (G.stepModulus (k + 1) : ℝ) * G.u = c ^ 4 * G.lowerScale * ((G.stepModulus (k + 1) : ℝ) * (G.u : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.stepModulus (k + 1) : ℝ) * (G.u : ℝ)) := mul_le_mul_of_nonneg_right G.le_u h0
    · have hUpper13 : k + 1 = G.n := by omega
      refine ⟨G.topModulus, fun ω => ?_, ?_⟩
      · rw [hUpper13, RecurrenceIndependence.small_top_eq_top    G]
        rcases hc with rfl | rfl
        · simp [ChainGluingData.scaledTop, maxCoordAbs]
        · simp only [ChainGluingData.scaledTop, Int.cast_one, one_mul]
          exact (maxCoordAbs_integerLift_lt b _).le
      · have e : (G.stepModulus k : ℝ) = (G.B₀ : ℝ) * (G.u : ℝ) := by
          rw [RecurrenceIndependence.smallMod_last G         hUpper13]
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right G.hScaleProductLeBZero hu.le
  have hB : ∀ ω, maxCoordAbs b (G.π k * G.small (G.scaledTop c₀) (k + 1) ω) ≤ ⌊c ^ 3 * G.lowerScale * side⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (maxCoordAbs b (G.π k * G.small (G.scaledTop c₀) (k + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house (G.π k : L) * maxCoordAbs b (G.small (G.scaledTop c₀) (k + 1) ω) :=
          G.law.maxCoordAbs_mul_le _ _
      _ ≤ c ^ 3 * G.lowerScale * side := by
          have h1 : (maxCoordAbs b (G.small (G.scaledTop c₀) (k + 1) ω) : ℝ) ≤ side := by exact_mod_cast hSideBound ω
          have h2 := G.houseBound3 k
          have h3 : 0 ≤ NumberField.house (G.π k : L) := NumberField.house_nonneg _
          gcongr
  have h := prob_integerLift_shift_ne_le b (RecurrenceIndependence.nondegenerate_coord6 G hk) hind hB
  refine (Locality.prob_congr fun ω => ?_).trans_le (h.trans ?_)
  · rw [RecurrenceIndependence.small_eq_integerLift_coordReduce_step G _ hk ω, coordReduce_add b, coordReduce_integerLift b]
    rfl
  · have hN : (0 : ℝ) < G.stepModulus k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hfl : (⌊c ^ 3 * G.lowerScale * side⌋₊ : ℝ) ≤ c ^ 3 * G.lowerScale * side := Nat.floor_le (by positivity)
    have hcard : (Fintype.card D : ℝ)      ≤ c := G.law.card_le
    rw [div_le_div_iff₀ hN hu]
    calc (Fintype.card D : ℝ) * (⌊c ^      3 * G.lowerScale * side⌋₊ : ℝ) * G.u ≤ c * (c ^ 3 * G.lowerScale * side) * G.u := by
          apply mul_le_mul_of_nonneg_right _ hu.le
          exact mul_le_mul hcard hfl (by   positivity) (by linarith)
      _ = c ^ 4 * G.lowerScale * side * G.u := by ring
      _ ≤ G.stepModulus k := hSide
      _ = 1 * G.stepModulus k := by ring

end ChainGluingData
end ZeroEstimates.Field
