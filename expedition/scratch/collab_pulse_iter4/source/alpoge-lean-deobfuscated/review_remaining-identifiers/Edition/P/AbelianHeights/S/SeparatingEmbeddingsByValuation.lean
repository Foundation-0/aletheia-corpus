/- Reading edition
Uses Taylor remainder bounds and residue field avoidance to find elements of valuation at
most one that separate every nontrivial embedding from the canonical one, at the level of
residues.
-/

module

public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace EmbeddingSeparation
open Polynomial IntermediateField
open scoped NNReal

theorem taylor_remainder_valuation_le {N : Type*} [Field N] (w : Valuation N ℝ≥0) (f : N[X]) (hf : ∀ i, w (f.coeff i) ≤ 1)
    {a h : N} (ha : w a ≤ 1) (hh : w h ≤ 1) :
    w (f.eval (a + h) - f.eval a - f.derivative.eval a * h) ≤ w h ^ 2 := by
  have hc : (↑f.coeffs : Set N) ⊆ w.integer := fun c hc => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact (Valuation.mem_integer_iff _ _).2 (hf n)
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (f.toSubring w.integer hc)
    ⟨a, (Valuation.mem_integer_iff _ _).2 ha⟩ ⟨h, (Valuation.mem_integer_iff _ _).2 hh⟩
  have ev : ∀ (p : w.integer[X]) (x : w.integer),
      ((p.eval x : w.integer) : N) = (p.map w.integer.subtype).eval (x : N) := fun p x => by
    rw [Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (p := p) w.integer.subtype x).symm
  have hMapSubring := Polynomial.map_toSubring f w.integer hc
  have key := congrArg (fun x : w.integer => (x : N)) hk
  simp only [ev, AddMemClass.coe_add, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Subtype.coe_mk,
    ← derivative_map, hMapSubring] at key
  rw [key, show f.eval a + f.derivative.eval a * h + (k : N) * h ^ 2 - f.eval a - f.derivative.eval a * h =
    (k : N) * h ^ 2 by ring, map_mul, map_pow]
  calc w (k : N) * w h ^ 2 ≤ 1 * w h ^ 2 := by gcongr; exact (Valuation.mem_integer_iff _ _).1 k.2
    _ = w h ^ 2 := one_mul _

theorem exists_doubling_element (hC : ScaledPointProperties) (s : FinitePlace5) {N : Type*} [Field N] (w : Valuation N ℝ≥0) (j : AlgebraicNumbers3 →+* N)
    (hj : ∀ c, w (j c) = s.v c) (S : Finset N) : ∃ c : AlgebraicNumbers3, s.v c ≤ 1 ∧ ∀ z ∈ S, 1 ≤ w (j c - z) := by
  obtain ⟨l, hlGe, hl⟩ := Nat.exists_infinite_primes (S.card + s.p + 1)
  have hlNeZero : l ≠ 0 := hl.ne_zero
  haveI : NeZero (l : AlgebraicNumbers3) := ⟨Nat.cast_ne_zero.2 hlNeZero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers3 l
  have hunit : ∀ ξ : AlgebraicNumbers3, IsPrimitiveRoot ξ l → s.v (ξ - 1) = 1 := fun ξ hξ => by
    obtain ⟨h1, h2⟩ := (hC s).2.2.2 l ξ hl hξ
    rw [h2 (by omega)] at h1
    exact (pow_eq_one_iff_of_nonneg (zero_le) (by have := hl.two_le; omega)).1 h1
  have hζ1 : s.v ζ = 1 := by
    have h := congrArg s.v hζ.pow_eq_one
    rw [map_pow, map_one] at h
    exact (pow_eq_one_iff_of_nonneg (zero_le) hlNeZero).1 h
  have hsep : ∀ a b, a < b → b < l → s.v (ζ ^ b - ζ ^ a) = 1 := fun a b hab hb => by
    have hcop : Nat.Coprime (b - a) l := Nat.coprime_comm.1
      ((Nat.Prime.coprime_iff_not_dvd hl).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    have h1 := hunit _ (hζ.pow_of_coprime _ hcop)
    rw [show ζ ^ b - ζ ^ a = ζ ^ a * (ζ ^ (b - a) - 1) by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one], map_mul, map_pow, hζ1, one_pow, one_mul, h1]
  by_contra hcon
  push_neg at hcon
  have hNearElementOfS : ∀ i ∈ Finset.range l, ∃ z ∈ S, w (j (ζ ^ i) - z) < 1 := fun i _ =>
    hcon _ (le_of_eq (by rw [map_pow, hζ1, one_pow]))
  choose! f hMapLe2 hf using hNearElementOfS
  have hInj : ∀ a ∈ Finset.range l, ∀ b ∈ Finset.range l, a < b → f a ≠ f b := by
    intro a ha b hb hab he
    have h1 := hf a ha
    have h2 := hf b hb
    rw [he] at h1
    have hlt : w (j (ζ ^ b) - j (ζ ^ a)) < 1 := by
      have := Valuation.map_sub w (j (ζ ^ b) - f b) (j (ζ ^ a) - f b)
      rw [sub_sub_sub_cancel_right] at this
      exact lt_of_le_of_lt this (max_lt h2 h1)
    rw [← map_sub, hj, hsep a b hab (Finset.mem_range.1 hb)] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) hMapLe2
  rcases lt_or_gt_of_ne hab with h | h
  · exact hInj a ha b hb h heq
  · exact hInj b hb a ha h heq.symm

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {K₀ : IntermediateField AlgebraicNumbers3 F} {N : Type*} [Field N] [Algebra F N]

theorem algHom_eq_on_base (σ : F →ₐ[K₀] N) {x : F} (hx : x ∈ K₀) : σ x = algebraMap F N x := by
  have := σ.commutes ⟨x, hx⟩
  rwa [IsScalarTower.algebraMap_apply K₀ F N] at this

theorem map_algebraic_number_eq_algebra_map (σ : F →ₐ[K₀] N) (c : AlgebraicNumbers3) :
    σ (algebraMap AlgebraicNumbers3 F c) = algebraMap F N (algebraMap AlgebraicNumbers3 F c) :=
  algHom_eq_on_base σ (K₀.algebraMap_mem c)

theorem eq_algebra_map_of_residue_agreement {s : FinitePlace5} {v : Valuation F ℝ≥0} {g : ℕ} {T : Fin g → F} (hP : IsLocallyDiscreteExtension s v)
    (hS : HasSeparableResidueRelations v T) (hT : ∀ i, T i ∈ K₀) (w : Valuation N ℝ≥0) (hw : ∀ x, w (algebraMap F N x) = v x)
    (σ : F →ₐ[K₀] N) (hσ : ∀ x, v x ≤ 1 → w (σ x - algebraMap F N x) < 1) (x : F) :
    σ x = algebraMap F N x := by
  suffices h : ∀ x, v x ≤ 1 → σ x = algebraMap F N x by
    rcases le_or_gt (v x) 1 with hx | hx
    · exact h x hx
    · have := h x⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx.le)
      rwa [map_inv₀, map_inv₀, inv_inj] at this
  intro x hx
  classical
  obtain ⟨K, π, hSK, hPiMem, hPiNeZero, hPiValue, hValPowPi⟩ := hP.level (insert x (Finset.univ.image T))
  have hxK : x ∈ K := hSK (by simp)
  have hTK : ∀ i, T i ∈ K := fun i => hSK (by simp)
  have hClosureLe2 : Subfield.closure (Set.range T) ≤ K := Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hTK i)
  have hFixClosure : ∀ y ∈ Subfield.closure (Set.range T), σ y = algebraMap F N y := fun y hy =>
    algHom_eq_on_base σ ((Subfield.closure_le (t := K₀.toSubfield)).2 (by rintro _ ⟨i, rfl⟩; exact hT i) hy)
  have hValPiPos : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hPiNeZero)
  have hP0 : w (algebraMap F N (algebraMap AlgebraicNumbers3 F π)) = s.v π := by rw [hw, hP.const]
  have key : ∀ k : ℕ, ∀ y ∈ K, v y ≤ 1 → w (σ y - algebraMap F N y) ≤ s.v π ^ k := by
    intro k
    induction k with
    | zero => intro y _ hy; rw [pow_zero]; exact (hσ y hy).le
    | succ k ih =>
      intro y hyMem hy
      obtain ⟨q, hq, hqEval, hq'⟩ := hS y hy
      have hMapEq : q.map (σ : F →+* N) = q.map (algebraMap F N) := by
        ext i; simp only [coeff_map]; exact hFixClosure _ (hq i).1
      have e1 : σ (q.eval y) = (q.map (algebraMap F N)).eval (σ y) := by
        rw [← hMapEq, eval_map]; exact (Polynomial.eval₂_at_apply (p := q) (σ : F →+* N) y).symm
      have e2 : algebraMap F N (q.eval y) = (q.map (algebraMap F N)).eval (algebraMap F N y) := by
        rw [eval_map, eval₂_at_apply]
      have hDerivEval : (q.map (algebraMap F N)).derivative.eval (algebraMap F N y) =
          algebraMap F N (q.derivative.eval y) := by
        rw [derivative_map, eval_map, eval₂_at_apply]
      have hd : w (σ y - algebraMap F N y) < 1 := hσ y hy
      have hTaylorRem := taylor_remainder_valuation_le w (q.map (algebraMap F N)) (fun i => by rw [coeff_map, hw]; exact (hq i).2)
        (a := algebraMap F N y) (h := σ y - algebraMap F N y) (by rw [hw]; exact hy) hd.le
      rw [show algebraMap F N y + (σ y - algebraMap F N y) = σ y by ring, hDerivEval, ← e1, ← e2] at hTaylorRem
      have hValProd : w (algebraMap F N (q.derivative.eval y) * (σ y - algebraMap F N y)) =
          w (σ y - algebraMap F N y) := by
        rw [map_mul, hw, hq', one_mul]
      rcases eq_or_lt_of_le (zero_le : 0 ≤ w (σ y - algebraMap F N y)) with hDeriv27 | hDeriv27
      · rw [← hDeriv27]; exact zero_le
      have hD : w (σ (q.eval y) - algebraMap F N (q.eval y)) = w (σ y - algebraMap F N y) := by
        have hlt : w (σ (q.eval y) - algebraMap F N (q.eval y) -
            algebraMap F N (q.derivative.eval y) * (σ y - algebraMap F N y)) <
            w (algebraMap F N (q.derivative.eval y) * (σ y - algebraMap F N y)) := by
          rw [hValProd]
          calc _ ≤ w (σ y - algebraMap F N y) ^ 2 := hTaylorRem
            _ < w (σ y - algebraMap F N y) := by rw [sq]; exact mul_lt_of_lt_one_left hDeriv27 hd
        have := Valuation.map_add_eq_of_lt_left w hlt
        rwa [add_sub_cancel, hValProd] at this
      have hEvalMem : q.eval y ∈ K := by
        rw [eval_eq_sum_range]
        exact K.sum_mem fun i _ => K.mul_mem (hClosureLe2 (hq i).1) (K.pow_mem hyMem _)
      by_cases hqProp4 : q.eval y = 0
      · rw [hqProp4, map_zero, map_zero, sub_zero, map_zero] at hD; rw [← hD]; exact zero_le
      obtain ⟨n, hn⟩ := hValPowPi _ hEvalMem hqProp4
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · rw [zpow_natCast] at hn
        have hm : m ≠ 0 := by rintro rfl; rw [pow_zero] at hn; exact absurd hqEval (by rw [hn]; exact lt_irrefl _)
        set y₁ := q.eval y / algebraMap AlgebraicNumbers3 F π ^ m with hRewrite17
        have hP1 : algebraMap AlgebraicNumbers3 F π ≠ 0 := fun h => by
          have := hP.const π; rw [h, map_zero] at this; exact hValPiPos.ne this
        have hyOneMem : y₁ ∈ K := K.div_mem hEvalMem (K.pow_mem hPiMem m)
        have hy₁ : v y₁ ≤ 1 := le_of_eq (by
          rw [hRewrite17, map_div₀, map_pow, hP.const, hn, div_self (pow_ne_zero _ hValPiPos.ne')])
        have hEvalFactor : q.eval y = algebraMap AlgebraicNumbers3 F π ^ m * y₁ := by
          rw [hRewrite17]; field_simp
        have hDiffFactor : σ (q.eval y) - algebraMap F N (q.eval y) =
            algebraMap F N (algebraMap AlgebraicNumbers3 F π) ^ m * (σ y₁ - algebraMap F N y₁) := by
          rw [hEvalFactor, map_mul, map_mul, map_pow, map_pow, map_algebraic_number_eq_algebra_map]; ring
        rw [hDiffFactor, map_mul, map_pow, hP0] at hD
        calc w (σ y - algebraMap F N y) = s.v π ^ m * w (σ y₁ - algebraMap F N y₁) := hD.symm
          _ ≤ s.v π * s.v π ^ k := mul_le_mul' (pow_le_of_le_one (zero_le) hPiValue.le hm) (ih y₁ hyOneMem hy₁)
          _ = s.v π ^ (k + 1) := by ring
      · rw [zpow_neg, zpow_natCast] at hn
        have : 1 ≤ (s.v π ^ m)⁻¹ := (one_le_inv₀ (pow_pos hValPiPos m)).2 (pow_le_one₀ (zero_le) hPiValue.le)
        exact absurd hqEval (not_lt.2 (by rw [hn]; exact this))
  by_contra hNonzero
  have hpos : 0 < w (σ x - algebraMap F N x) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hNonzero))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hPiValue
  exact absurd (key k x hxK hx) (not_le.2 hk)

theorem exists_bounded_separating_element (hC : ScaledPointProperties) {s : FinitePlace5} {v : Valuation F ℝ≥0}
    (hc : ∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c) [Finite (F →ₐ[K₀] N)] (w : Valuation N ℝ≥0)
    (hw : ∀ x, w (algebraMap F N x) = v x) (σ : F →ₐ[K₀] N) {x : F} (hx : v x ≤ 1)
    (hOneLe54 : 1 ≤ w (σ x - algebraMap F N x)) :
    ∃ y : F, (∀ τ : F →ₐ[K₀] N, w (τ y) ≤ 1) ∧ 1 ≤ w (σ y - algebraMap F N y) := by
  classical
  have : Fintype (F →ₐ[K₀] N) := Fintype.ofFinite _
  have hj : ∀ c, w (((algebraMap F N).comp (algebraMap AlgebraicNumbers3 F)) c) = s.v c := fun c => by
    rw [RingHom.comp_apply, hw, hc]
  obtain ⟨a, ha, hAvoid⟩ := exists_doubling_element hC s w _ hj (Finset.univ.image fun τ : F →ₐ[K₀] N => τ x)
  simp only [RingHom.comp_apply] at hAvoid
  have hConjDistGe : ∀ τ : F →ₐ[K₀] N, 1 ≤ w (τ x - algebraMap F N (algebraMap AlgebraicNumbers3 F a)) := fun τ => by
    rw [Valuation.map_sub_swap]; exact hAvoid _ (Finset.mem_image_of_mem _ (Finset.mem_univ τ))
  have hB1 : 1 ≤ w (algebraMap F N x - algebraMap F N (algebraMap AlgebraicNumbers3 F a)) :=
    hConjDistGe (IsScalarTower.toAlgHom K₀ F N)
  refine ⟨(x - algebraMap AlgebraicNumbers3 F a)⁻¹, fun τ => ?_, ?_⟩
  · rw [map_inv₀, map_sub τ, map_algebraic_number_eq_algebra_map, map_inv₀]
    exact inv_le_one_of_one_le₀ (hConjDistGe τ)
  · have hA := hConjDistGe σ
    have hB : w (algebraMap F N x - algebraMap F N (algebraMap AlgebraicNumbers3 F a)) = 1 :=
      le_antisymm (Valuation.map_sub_le w (by rw [hw]; exact hx) (by rw [hw, hc]; exact ha)) hB1
    have hDistPos : 0 < w (σ x - algebraMap F N (algebraMap AlgebraicNumbers3 F a)) := lt_of_lt_of_le one_pos hA
    have hDiffNeZero := (Valuation.ne_zero_iff _).1 hDistPos.ne'
    have hB0 : algebraMap F N x - algebraMap F N (algebraMap AlgebraicNumbers3 F a) ≠ 0 :=
      (Valuation.ne_zero_iff _).1 (by rw [hB]; exact one_ne_zero)
    rw [map_inv₀, map_inv₀, map_sub σ, map_sub (algebraMap F N), map_algebraic_number_eq_algebra_map, inv_sub_inv hDiffNeZero hB0, map_div₀, map_mul, hB, mul_one,
      le_div_iff₀ hDistPos, one_mul, sub_sub_sub_cancel_right, Valuation.map_sub_swap w (algebraMap F N x) (σ x)]
    calc w (σ x - algebraMap F N (algebraMap AlgebraicNumbers3 F a))
        = w ((σ x - algebraMap F N x) + (algebraMap F N x - algebraMap F N (algebraMap AlgebraicNumbers3 F a))) := by
          congr 1; ring
      _ ≤ max (w (σ x - algebraMap F N x)) (w (algebraMap F N x - algebraMap F N (algebraMap AlgebraicNumbers3 F a))) :=
          Valuation.map_add w _ _
      _ = w (σ x - algebraMap F N x) := by rw [hB]; exact max_eq_left hOneLe54

theorem exists_simultaneous_separator2 (hC : ScaledPointProperties) {s : FinitePlace5} {v : Valuation F ℝ≥0}
    (hc : ∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c) (w : Valuation N ℝ≥0) (hw : ∀ x, w (algebraMap F N x) = v x)
    (hA : ∀ σ : F →ₐ[K₀] N, σ ≠ IsScalarTower.toAlgHom K₀ F N →
      ∃ y : F, (∀ τ : F →ₐ[K₀] N, w (τ y) ≤ 1) ∧ 1 ≤ w (σ y - algebraMap F N y))
    (S : Finset (F →ₐ[K₀] N)) (hS : IsScalarTower.toAlgHom K₀ F N ∉ S) :
    ∃ z : F, (∀ τ : F →ₐ[K₀] N, w (τ z) ≤ 1) ∧ ∀ σ ∈ S, 1 ≤ w (σ z - algebraMap F N z) := by
  classical
  have hj : ∀ c, w (((algebraMap F N).comp (algebraMap AlgebraicNumbers3 F)) c) = s.v c := fun c => by
    rw [RingHom.comp_apply, hw, hc]
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun τ => by simp, by simp⟩
  | insert σ₀ S hSigmaNotMem ih =>
    obtain ⟨z, hz, hzSpec⟩ := ih (fun h => hS (Finset.mem_insert_of_mem h))
    obtain ⟨y, hy, hySpec⟩ := hA σ₀ (fun h => hS (by rw [← h]; exact Finset.mem_insert_self _ _))
    obtain ⟨c, hc1, hDoubling⟩ := exists_doubling_element hC s w _ hj ((insert σ₀ S).image fun σ : F →ₐ[K₀] N =>
      -((σ z - algebraMap F N z) / (σ y - algebraMap F N y)))
    simp only [RingHom.comp_apply] at hDoubling
    have hβ : ∀ σ : F →ₐ[K₀] N, w (σ y - algebraMap F N y) ≤ 1 := fun σ =>
      Valuation.map_sub_le w (hy σ) (hy (IsScalarTower.toAlgHom K₀ F N))
    have hjc : w (algebraMap F N (algebraMap AlgebraicNumbers3 F c)) ≤ 1 := by rw [hw, hc]; exact hc1
    refine ⟨z + algebraMap AlgebraicNumbers3 F c * y, fun τ => ?_, fun σ hσ => ?_⟩
    · rw [map_add, map_mul, map_algebraic_number_eq_algebra_map]
      exact Valuation.map_add_le w (hz τ) (by rw [map_mul]; exact mul_le_one' hjc (hy τ))
    · have e : σ (z + algebraMap AlgebraicNumbers3 F c * y) - algebraMap F N (z + algebraMap AlgebraicNumbers3 F c * y) =
          (σ z - algebraMap F N z) + algebraMap F N (algebraMap AlgebraicNumbers3 F c) * (σ y - algebraMap F N y) := by
        rw [map_add, map_mul, map_algebraic_number_eq_algebra_map, map_add, map_mul]; ring
      rw [e]
      have hf := hDoubling _ (Finset.mem_image_of_mem _ hσ)
      rw [sub_neg_eq_add] at hf
      rcases eq_or_lt_of_le (hβ σ) with h1 | h1
      · have hDiffNeZero2 : σ y - algebraMap F N y ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
        rw [show (σ z - algebraMap F N z) + algebraMap F N (algebraMap AlgebraicNumbers3 F c) * (σ y - algebraMap F N y) =
          (σ y - algebraMap F N y) * (algebraMap F N (algebraMap  AlgebraicNumbers3 F c) +
            (σ z - algebraMap F N z) / (σ y - algebraMap F N y))  by field_simp; ring, map_mul, h1, one_mul]
        exact hf
      · have hSigmaMem : σ ∈ S := by
          rcases Finset.mem_insert.1 hσ with rfl | h
          · exact absurd hySpec (not_le.2 h1)
          · exact h
        have hα := hzSpec σ hSigmaMem
        have hlt : w (algebraMap F N (algebraMap AlgebraicNumbers3 F c) * (σ y - algebraMap F N y)) < w (σ z - algebraMap F N z) :=
          lt_of_le_of_lt (by rw [map_mul]; exact mul_le_of_le_one_left (zero_le) hjc) (lt_of_lt_of_le h1 hα)
        rw [Valuation.map_add_eq_of_lt_left w hlt]
        exact hα

end EmbeddingSeparation

open EmbeddingSeparation Polynomial IntermediateField in
public theorem embedding_separation_spec : embeddingSeparationStep := by
  intro hV hC F _ _ s v g T hP hB hS
  classical
  haveI : FiniteDimensional (adjoin AlgebraicNumbers3 (Set.range T)) F := hB.2
  haveI : CharZero (adjoin AlgebraicNumbers3 (Set.range T)) :=
    charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers3 (adjoin AlgebraicNumbers3 (Set.range T))).injective
  haveI : Algebra.IsSeparable (adjoin AlgebraicNumbers3 (Set.range T)) F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨w, hw⟩ := hV F (AlgebraicClosure F) v
  haveI : Fintype (F →ₐ[adjoin AlgebraicNumbers3 (Set.range T)] AlgebraicClosure F) := Fintype.ofFinite _
  have hT : ∀ i, T i ∈ adjoin AlgebraicNumbers3 (Set.range T) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have hA : ∀ σ : F →ₐ[adjoin AlgebraicNumbers3 (Set.range T)] AlgebraicClosure F,
      σ ≠ IsScalarTower.toAlgHom (adjoin AlgebraicNumbers3 (Set.range T)) F (AlgebraicClosure F) →
      ∃ y : F, (∀ τ : F →ₐ[adjoin AlgebraicNumbers3 (Set.range T)] AlgebraicClosure F, w (τ y) ≤ 1) ∧
        1 ≤ w (σ y - algebraMap F (AlgebraicClosure F) y) := by
    intro σ hσ
    have : ∃ x, v x ≤ 1 ∧ 1 ≤ w (σ x - algebraMap F (AlgebraicClosure F) x) := by
      by_contra h
      push_neg at h
      exact hσ (AlgHom.ext (eq_algebra_map_of_residue_agreement hP hS hT w hw σ h))
    obtain ⟨x, hx, hOneLe54⟩ := this
    exact exists_bounded_separating_element hC hP.const w hw σ hx hOneLe54
  obtain ⟨z, hz, hzSpec2⟩ := exists_simultaneous_separator2 hC hP.const w hw hA
    (Finset.univ.erase (IsScalarTower.toAlgHom (adjoin AlgebraicNumbers3 (Set.range T)) F (AlgebraicClosure F))) (by simp)
  have hEmbeddings : ∀ σ : F →ₐ[adjoin AlgebraicNumbers3 (Set.range T)] AlgebraicClosure F,
      σ ≠ IsScalarTower.toAlgHom (adjoin AlgebraicNumbers3 (Set.range T)) F (AlgebraicClosure F) →
      1 ≤ w (σ z - algebraMap F (AlgebraicClosure F) z) := fun σ h => hzSpec2 σ (by simp [h])
  have hsplit : ∀ x : F, ((minpoly (adjoin AlgebraicNumbers3 (Set.range T)) x).map
      (algebraMap (adjoin AlgebraicNumbers3 (Set.range T)) (AlgebraicClosure F))).Splits := fun x => IsAlgClosed.splits _
  have hprim : (adjoin AlgebraicNumbers3 (Set.range T))⟮z⟯ = ⊤ :=
    (Field.primitive_element_iff_algHom_eq_of_eval _ _ hsplit z
      (IsScalarTower.toAlgHom (adjoin AlgebraicNumbers3 (Set.range T)) F (AlgebraicClosure F))).2 fun ψ h => by
      by_contra hNonzero
      have h1 := hEmbeddings ψ (Ne.symm hNonzero)
      have e : ψ z = algebraMap F (AlgebraicClosure F) z := h.symm
      rw [e, sub_self, map_zero] at h1
      exact absurd h1 (by norm_num)
  have hint : IsIntegral (adjoin AlgebraicNumbers3 (Set.range T)) z := IsIntegral.of_finite _ z
  have hRootFromEmbedding : ∀ r ∈ (minpoly (adjoin AlgebraicNumbers3 (Set.range T)) z).aroots (AlgebraicClosure F),
      ∃ τ : F →ₐ[adjoin AlgebraicNumbers3 (Set.range T)] AlgebraicClosure F, τ z = r := by
    intro r hr
    have hzu : z ∈ adjoin (adjoin AlgebraicNumbers3 (Set.range T)) (Set.univ : Set F) := subset_adjoin _ _ (Set.mem_univ z)
    obtain ⟨φ, hφ⟩ := exists_algHom_adjoin_of_splits_of_aeval
      (fun s _ => ⟨IsIntegral.of_finite _ s, hsplit s⟩) hzu (mem_aroots'.1 hr).2
    refine ⟨φ.comp ((equivOfEq (adjoin_univ _ F)).trans topEquiv).symm.toAlgHom, ?_⟩
    rw [← hφ]
    rfl
  set p := (minpoly (adjoin AlgebraicNumbers3 (Set.range T)) z).map
    (algebraMap (adjoin AlgebraicNumbers3 (Set.range T)) (AlgebraicClosure F)) with hp
  have hMonic : p.Monic := (minpoly.monic hint).map _
  have hRootValLeOne : ∀ r ∈ p.roots, w r ≤ 1 := fun r hr => by
    obtain ⟨τ, rfl⟩ := hRootFromEmbedding r hr; exact hz τ
  have hcoeff : ∀ i, v (algebraMap (adjoin AlgebraicNumbers3 (Set.range T)) F
      ((minpoly (adjoin AlgebraicNumbers3 (Set.range T)) z).coeff i)) ≤ 1 := by
    intro i
    rw [← hw, ← IsScalarTower.algebraMap_apply, ← coeff_map, ← hp]
    rcases le_or_gt i p.natDegree with hi | hi
    · rw [coeff_eq_esymm_roots_of_splits (hsplit z) hi, hMonic.leadingCoeff, one_mul, map_mul, map_pow,
        Valuation.map_neg, map_one, one_pow, one_mul]
      have hEsymmMem : p.roots.esymm (p.natDegree - i) ∈ w.integer := by
        rw [Multiset.esymm]
        refine Subring.multiset_sum_mem _ _ fun u hu => ?_
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hu
        exact Subring.multiset_prod_mem _ _ fun r hr => (Valuation.mem_integer_iff _ _).2
          (hRootValLeOne r (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hr))
      exact (Valuation.mem_integer_iff _ _).1 hEsymmMem
    · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero]; exact zero_le
  have hzr : algebraMap F (AlgebraicClosure F) z ∈ p.roots := by
    rw [mem_roots hMonic.ne_zero, IsRoot.def, hp, eval_map_algebraMap, aeval_algebraMap_apply, minpoly.aeval,
      map_zero]
  have hnd : p.roots.Nodup :=
    nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable (adjoin AlgebraicNumbers3 (Set.range T)) z))
  have hDerivValOne : v (aeval z (derivative (minpoly (adjoin AlgebraicNumbers3 (Set.range T)) z))) = 1 := by
    rw [← hw, ← aeval_algebraMap_apply, ← eval_map_algebraMap, ← derivative_map, ← hp,
      (hsplit z).eval_root_derivative hMonic hzr, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun u hu => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hu
    obtain ⟨hNonzero, hr'⟩ := hnd.mem_erase_iff.1 hr
    obtain ⟨τ, rfl⟩ := hRootFromEmbedding r hr'
    have hτ : τ ≠ IsScalarTower.toAlgHom (adjoin AlgebraicNumbers3 (Set.range T)) F (AlgebraicClosure F) := by
      rintro rfl; exact hNonzero rfl
    simp only [Function.comp_apply]
    rw [Valuation.map_sub_swap]
    exact le_antisymm (Valuation.map_sub_le w (hz τ) (hz (IsScalarTower.toAlgHom _ F _))) (hEmbeddings τ hτ)
  exact ⟨z, hint, hprim, hcoeff, hDerivValOne⟩

end ArithmeticCore.AbelianHeights2.Dual
