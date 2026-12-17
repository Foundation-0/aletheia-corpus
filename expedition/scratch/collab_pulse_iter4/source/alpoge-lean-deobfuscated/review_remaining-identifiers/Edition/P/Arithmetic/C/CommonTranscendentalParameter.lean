/- Reading edition
Constructs a common transcendental parameter for a finite nonempty family by combining
component sets and controlling membership of each element or its inverse in associated
subrings.
-/

import P.Arithmetic.D.DependenceRelationsResidueLifts

namespace ArithmeticCore.Pipeline
namespace CommonParameter
open coordinateData.V IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U : ValuationSubring L} {f x y : L}

theorem gen_le_local_ring_of_mem {φ : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) : gen W.toSubring {φ} ≤ localizedCoordinateSubring W f U := fun x hx =>
  Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
    rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem parameter_mem_local_ring (h : f ∈ U) : f ∈ localizedCoordinateSubring W f U := gen_le_local_ring_of_mem (.inl rfl) h (mem_gen_of_mem rfl)

theorem inv_mem_local_ring (h : f⁻¹ ∈ U) : f⁻¹ ∈ localizedCoordinateSubring W f U := gen_le_local_ring_of_mem (.inr rfl) h (mem_gen_of_mem rfl)

theorem base_scalar_mem_local_ring (a : W) : algebraMap K L a ∈ localizedCoordinateSubring W f U := (U.mem_or_inv_mem f).elim
  (fun h => gen_le_local_ring_of_mem (.inl rfl) h (algebraMap_mem_gen a.2)) fun h => gen_le_local_ring_of_mem (.inr rfl) h (algebraMap_mem_gen a.2)

theorem components_sub_base_scalar (a : W) : residualTranscendenceLocus W (x - algebraMap K L a) = residualTranscendenceLocus W x := by
  ext V
  have m := (V.above a).2 a.2
  refine ⟨fun h => ⟨by simpa using add_mem h.1 m, fun b => ?_⟩, fun h => ⟨sub_mem h.1 m, fun b => ?_⟩⟩
  · simpa using h.2 (b - a)
  · simpa [sub_sub] using h.2 (a + b)

theorem valuation_inv_lt_one_iff : U.valuation x⁻¹ < 1 ↔ x = 0 ∨ x ∉ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [← U.valuation_le_one_iff, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))]
    simp only [x0, false_or, not_le]

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] (h : HypResidueGluing) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem mem_local_ring_of_mem_all_above (hf : Transcendental K f) (hU : LiesOver3 W U) (hx : ∀ U', LiesOver3 W U' → localizedCoordinateSubring W f U = localizedCoordinateSubring W f U' → x ∈ U') :
    x ∈ localizedCoordinateSubring W f U := by
  obtain ⟨_, _, -, hb, hQ⟩ := h.basic K L W hW
  by_cases m : HasTranscendentalResidue K U f
  · rw [(h.valuationBounds K L W hW f hf U hU).2.2.2.2.2.1 m]
    exact hx U hU rfl
  exact h.locality K L W hW f hf U hU m x (fun b _ e => (((hb b).2 x).2.1.1 (hx _ (hb b).1 e.symm)).1)
    fun Q e => (((hQ Q).2 x).2.1.1 (hx _ (hQ Q).1 e.symm)).1

theorem shift (hf : Transcendental K f) (hU : LiesOver3 W U) (a : W) (hx : x ∈ localizedCoordinateSubring W f U ∨ x⁻¹ ∈ localizedCoordinateSubring W f U) :
    x + algebraMap K L a ∈ localizedCoordinateSubring W f U ∨ (x + algebraMap K L a)⁻¹ ∈ localizedCoordinateSubring W f U := by
  obtain ⟨-, -, le, inv, -⟩ := h.valuationBounds K L W hW f hf U hU
  by_cases m : x ∈ localizedCoordinateSubring W f U
  · exact .inl (add_mem m (base_scalar_mem_local_ring a))
  have m' := hx.resolve_left m
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  have l : U.valuation x⁻¹ < 1 := ((U.valuation_le_one_iff _).2 (le m')).lt_of_ne fun e => m (inv_inv x ▸ inv _ m' e)
  have := inv _ (add_mem (one_mem _) (mul_mem m' (base_scalar_mem_local_ring a))) (U.valuation.map_one_add_of_lt (by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 ((hU _).2 a.2))))
  refine .inr ?_
  convert mul_mem m' this using 1
  rw [← mul_inv, mul_add, mul_one, mul_inv_cancel_left₀ x0]

theorem components_subset_add (a : ∀ U, LiesOver3 W U → x ∈ U ∨ y ∈ U) : residualTranscendenceLocus W x ⊆ residualTranscendenceLocus W (x + y) := fun V m => by
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have t := (mv x).1 m
  obtain ⟨P, hP⟩ := exists_place_valuation_sub_constant_lt_one (t := (V.reduce2 x)⁻¹) (fun e => t (IsAlgebraic.inv_iff.1 e)) 0
  have x0 : V.reduce2 x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))] at hP
  obtain ⟨hy, le⟩ := ((hb ⟨V, P⟩).2 y).2.1.1 ((a _ (hb ⟨V, P⟩).1).resolve_left fun e =>
    hP.not_ge (((hb ⟨V, P⟩).2 x).2.1.1 e).2)
  have e : P.1 (V.reduce2 x + V.reduce2 y) = P.1 (V.reduce2 x) := P.1.map_add_eq_of_lt_left (le.trans_lt hP)
  refine (mv _).2 ?_
  rw [V.residue_add2 m.1 hy]
  exact transcendental_of_val_ne_one P (fun z => by rw [← e, z, map_zero] at hP; exact not_lt_zero hP) (e ▸ hP.ne')

theorem components_add_eq_union (a : ∀ U, LiesOver3 W U → x ∈ U ∨ y ∈ U) : residualTranscendenceLocus W (x + y) = residualTranscendenceLocus W x ∪ residualTranscendenceLocus W y := by
  refine Set.Subset.antisymm (fun V m => ?_) (Set.union_subset (components_subset_add h hW a)
    (add_comm x y ▸ components_subset_add h hW fun U hU => (a U hU).symm))
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have : x ∈ V.V ∧ y ∈ V.V := (a _ V.above).elim (fun e => ⟨e, by simpa using sub_mem m.1 e⟩)
    fun e => ⟨by simpa using sub_mem m.1 e, e⟩
  have t := (mv _).1 m
  rw [V.residue_add2 this.1 this.2] at t
  by_contra n
  exact t ((not_not.1 fun e => n (.inl ((mv _).2 e))).add (not_not.1 fun e => n (.inr ((mv _).2 e))))

theorem not_mem_of_same_center (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, LiesOver3 W U → x ∈ U ∨ y ∈ U) (hU : LiesOver3 W U)
    (hx : x ∈ U) (hy : y ∉ U) {U' : ValuationSubring L} (hU' : LiesOver3 W U') (c : localizedCoordinateSubring W f U = localizedCoordinateSubring W f U') : y ∉ U' := by
  have hfNeZero : f ≠ 0 := fun z => hf (z ▸ isAlgebraic_zero)
  have hfNotMem : f ∉ U := fun m => hy (by simpa [← e] using sub_mem m hx)
  have i : f⁻¹ ∈ localizedCoordinateSubring W f U := inv_mem_local_ring ((U.mem_or_inv_mem f).resolve_left hfNotMem)
  have dom := (h.valuationBounds K L W hW f hf U hU).2.2.2.2.2.2.2.1
  have l : U.valuation f⁻¹ < 1 := valuation_inv_lt_one_iff.2 (.inr hfNotMem)
  have q : x * f⁻¹ = 1 - y * f⁻¹ := by rw [eq_sub_iff_add_eq, ← add_mul, e, mul_inv_cancel₀ hfNeZero]
  have m : x * f⁻¹ ∈ localizedCoordinateSubring W f U := mem_local_ring_of_mem_all_above h hW hf hU fun U' hU' c => by
    have := ((dom U' hU').1 c _ i).1
    exact (a U' hU').elim (mul_mem · this) fun m => q ▸ sub_mem (one_mem _) (mul_mem m this)
  have l' := ((dom U' hU').1 c _ m).2 (by
    rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 hx))
  intro m'
  rw [q, U'.valuation.map_one_sub_of_lt (by
    rw [map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le (((dom U' hU').1 c _ i).2 l) ((U'.valuation_le_one_iff _).2 m'))] at l'
  exact l'.false

theorem summand_or_inv_mem_local_ring (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, LiesOver3 W U → x ∈ U ∨ y ∈ U) (hU : LiesOver3 W U) :
    x ∈ localizedCoordinateSubring W f U ∨ x⁻¹ ∈ localizedCoordinateSubring W f U := by
  by_cases hx : x ∈ U
  · refine .inl (mem_local_ring_of_mem_all_above h hW hf hU fun U' hU' c => ?_)
    by_cases hy : y ∈ U
    · have : f ∈ U' := (h.valuationBounds K L W hW f hf U' hU').2.2.1 (c ▸ parameter_mem_local_ring (e ▸ add_mem hx hy))
      exact (a U' hU').elim id fun m => by simpa [← e] using sub_mem this m
    · exact (a U' hU').resolve_right (not_mem_of_same_center h hW hf e a hU hx hy hU' c)
  · exact .inr (mem_local_ring_of_mem_all_above h hW hf hU fun U' hU' c => (U'.mem_or_inv_mem x).resolve_left (not_mem_of_same_center h hW hf
      ((add_comm _ _).trans e) (fun U hU => (a U hU).symm) hU ((a U hU).resolve_left hx) hx hU' c))

theorem exists_covering_functions (hx : Transcendental K x) (hy : Transcendental K y) : ∃ f, Transcendental K f ∧
    residualTranscendenceLocus W f = residualTranscendenceLocus W x ∪ residualTranscendenceLocus W y ∧ ∀ U, LiesOver3 W U → (x ∈ localizedCoordinateSubring W f U ∨ x⁻¹ ∈ localizedCoordinateSubring W f U) ∧
      (y ∈ localizedCoordinateSubring W f U ∨ y⁻¹ ∈ localizedCoordinateSubring W f U) := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨c, hc⟩ := exists_constants_avoiding_common_residue (W := W) (σ := Fin 2) (not_algebraic_independent_pair (K := K) x y)
  have a : ∀ U, LiesOver3 W U → (x - algebraMap K L (c 0))⁻¹ ∈ U ∨ (y - algebraMap K L (c 1))⁻¹ ∈ U := fun U hU => by
    have := hc U hU
    rw [Fin.exists_fin_two] at this
    refine this.imp ?_ ?_ <;>
      exact fun l => (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)
  have s : ∀ z, Transcendental K z → ∀ b : W, residualTranscendenceLocus W (z - algebraMap K L b)⁻¹ = residualTranscendenceLocus W z := fun z hz b =>
    (h.closure K L W hW _ fun e => hz (by simpa using e.add (isAlgebraic_algebraMap (b : K)))).2.2.1.trans
      (components_sub_base_scalar b)
  have e := components_add_eq_union h hW a
  rw [s x hx, s y hy] at e
  obtain ⟨V, m⟩ := (h.closure K L W hW x hx).2.1
  have t := ((hV V).2.2.2 _ (e.ge (.inl m))).1
  refine ⟨_, t, e, fun U hU => ⟨?_, ?_⟩⟩
  · simpa using shift h hW t hU (c 0) (x := x - algebraMap K L (c 0))
      (by simpa using (summand_or_inv_mem_local_ring h hW t rfl a hU).symm)
  · simpa using shift h hW t hU (c 1) (x := y - algebraMap K L (c 1))
      (by simpa using (summand_or_inv_mem_local_ring h hW t (add_comm _ _) (fun U hU => (a U hU).symm) hU).symm)

end CommonParameter
open CommonParameter

theorem exists_common_parameter_of_finite (h : HypResidueGluing) : FiniteUnionOfResidualLoci := by
  intro K L _ _ _ _ _ _ W hW s ne
  induction ne using Finset.Nonempty.cons_induction with
  | singleton x =>
    refine fun t => ⟨x, t x (by simp), by simp, fun U hU y hy => ?_⟩
    rw [Finset.mem_singleton.1 hy]
    exact (U.mem_or_inv_mem x).imp parameter_mem_local_ring inv_mem_local_ring
  | cons x s n ne ih =>
    intro t
    obtain ⟨y, hy, e, m⟩ := ih fun z hz => t z (Finset.mem_cons_of_mem hz)
    obtain ⟨f, hf, e', m'⟩ := exists_covering_functions h hW (t x (Finset.mem_cons_self _ _)) hy
    refine ⟨f, hf, by rw [e', e]; simp [Set.iUnion_or, Set.iUnion_union_distrib], fun U hU z hz => ?_⟩
    rcases Finset.mem_cons.1 hz with rfl | hz
    · exact (m' U hU).1
    · have := ((h.valuationBounds K L W hW f hf U hU).2.2.2.2.2.2.2.2 y hy (m' U hU).2).1
      exact (m U hU z hz).imp (this ·) (this ·)

end ArithmeticCore.Pipeline
