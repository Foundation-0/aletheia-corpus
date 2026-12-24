/- Reading edition
Combines lifting of compatible residue values to the integral closure with existence and
uniqueness properties of local parameters outside a finite exceptional set.
-/

import P.Arithmetic.P.PoleDivisorAndValuationLifting

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V Module IsLocalRing RiemannRochTools Filter
open scoped Classical

namespace ResidueLifting2
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q₀ : Fin m → Place2 K L}

theorem exists_integral_lift_of_residues (h : HypFinitePoints) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q₀) (y : ∀ V : ResidualTranscendentalValuation L W, V.residueField4)
    (h1 : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1)
    (h2 : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) :
    ∃ x ∈ hScaleBound10 W.toSubring f, ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 x = y V := by
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, hV, hb, -⟩ := h.basic K L W hW
  have one_le_second_constant : ∀ V : ResidualTranscendentalValuation L W, hasGraphSizeBound (ResidueField W) V.residueField4 := fun V => (hV V).1
  obtain ⟨hfin, -, -, hClosureSpec, hClosureAux, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨-, ⟨c₀, t₀, D₀, E₀⟩, hSections8⟩ := h.sections K L W hW f ν.tr
  have ring : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.2.1 (b.1.reduce2 f) ≤ 1 → f ∈ b.ring := fun b on e =>
    ((hb b).2 f).2.1.2 ⟨on.1, e⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    (eventually_mem_space_nsmul_pole_divisor (φ := V.reduce2 f) (y := y V) fun P e => h1 ⟨V, P⟩ on (ring ⟨V, P⟩ on e)).and
      (eventually_le_degree_add_smul_pole (((hV V).2.2.1 f).1 on) (2 * V.g - 1 + ν.componentBranchCount V))).exists
  obtain ⟨c, hcSpec, hDivisor4, hDegBound40⟩ := hSections8 c₀ c₀ n
  have pole : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → f ∉ b.localizedCoordinateSubring f →
      b.2.ev (y b.1 / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) = 0 := fun b on e => by
    have := one_le_pole_divisor_of_not_le_one fun s => e (mem_local_ring_of_mem_gen (.inl rfl) (ring b on s) (mem_gen_of_mem rfl))
    refine b.2.ev_eq_of_residue ?_
    rw [map_zero, sub_zero]
    refine valuation_div_lt_one (b.1.reduce_ne_zero_iff.2 (c.unit b on)) ?_ (mem_riemann_roch_iff_valuation_le.1 (hn _ on).1 b.2)
    rw [← c.closed b on, hDegBound40, E₀ _ on, Finsupp.add_apply]
    omega
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => by rw [hDegBound40, E₀ _ on]; exact (hn V on).2) y ⟨fun V on => by
      rw [hDegBound40, E₀ _ on]
      exact divisor_space_mono (le_add_of_nonneg_left (negPart_nonneg _)) (hn V on).1, fun b b' on hbMem29 e => by
      by_cases s : f ∈ b.localizedCoordinateSubring f
      · by_cases ne : b = b'
        · rw [ne]
        have t1 : c.t (b.localizedCoordinateSubring f) = 1 := by rw [hcSpec, t₀, ite_eq_left s, one_zpow, mul_one]
        rw [← e, t1, ResidualTranscendentalValuation.reduce_one4, ResidualTranscendentalValuation.reduce_one4, div_one, div_one]
        exact h2 b (huniq b b' on hbMem29 e ne).1 b' (huniq b' b hbMem29 on e.symm (Ne.symm ne)).1
          ((h.valuationBounds K L W hW f ν.tr _ (hb b).1).2.2.1 s) e
      · rw [pole b on s, pole b' hbMem29 (e ▸ s)]⟩
  refine ⟨x, (hClosureAux x).2 ⟨(hClosureSpec x).2 fun Q e => ?_, fun V on => (hx' V on).1⟩, fun V on => (hx' V on).2⟩
  simpa [hDivisor4, D₀, pole_divisor_eq_zero_of_le_one e] using mem_riemann_roch_iff_valuation_le.1 hx Q

theorem divisor_order_and_unique_zero (h : HypFinitePoints) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q₀) (b : GoodReductionData L W)
    (on : b.1 ∈ residualTranscendenceLocus W f) (off : b ∉ ν.N) (Q : Place2 K L) (hQ : localizedCoordinateSubring W f (compositeValuationSubring W Q) = b.localizedCoordinateSubring f) (u : L)
    (hu : u ∈ b.localizedCoordinateSubring f) (o : b.2.ord2 (b.1.reduce2 u) = 1) (z : Q.1 u < 1) :
    (∃ c : Preliminaries5 W f, c.D = point2 Q ∧ c.E b.1 = point2 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧ Q.ord2 u = 1 ∧
      ∀ Q' : Place2 K L, localizedCoordinateSubring W f (compositeValuationSubring W Q') = b.localizedCoordinateSubring f → Q'.1 u < 1 → Q' = Q := by
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, hV, hb, hs⟩ := h.basic K L W hW
  have one_le_second_constant : ∀ V : ResidualTranscendentalValuation L W, hasGraphSizeBound (ResidueField W) V.residueField4 := fun V => (hV V).1
  obtain ⟨-, huniq, hExact, -⟩ := h.exact K L W hW f m Q₀ ν
  have only : ∀ b' : GoodReductionData L W, b'.1 ∈ residualTranscendenceLocus W f → b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f → b' = b := fun b' hbMem29 e =>
    by_contra fun ne => off (huniq b b' on hbMem29 e.symm (Ne.symm ne)).1
  have hbNeZero : b.1.reduce2 u ≠ 0 := fun e => by simp [e, Place2.ord2] at o
  have v1 := b.1.reduce_ne_zero_iff.1 hbNeZero
  have u0 : u ≠ 0 := fun e => hbNeZero (e ▸ b.1.residue_zero)
  let c : Preliminaries5 W f :=
    { t := fun O => if O = b.localizedCoordinateSubring f then u⁻¹ else 1
      D := (principalDivisorOfFunction K u).filter fun Q' => localizedCoordinateSubring W f (compositeValuationSubring W Q') = b.localizedCoordinateSubring f
      E := Pi.single b.1 (point2 b.2)
      unit := fun b' hbMem29 => by
        split_ifs with e
        · rw [only b' hbMem29 e, map_inv₀, v1, inv_one]
        · exact map_one _
      generic2 := fun Q' => by
        rw [Finsupp.filter_apply, principal_divisor_apply]
        split_ifs <;> simp [Place2.ord2]
      closed := fun b' hbMem29 => by
        split_ifs with e
        · rw [only b' hbMem29 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.reduce_inv3 v1, ← o]
          simp [Place2.ord2]
        · rw [ResidualTranscendentalValuation.reduce_one4, show b'.2.ord2 1 = 0 by simp [Place2.ord2], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have hDivisor4 : ∀ Q', c.D Q' = if localizedCoordinateSubring W f (compositeValuationSubring W Q') = b.localizedCoordinateSubring f then Q'.ord2 u else 0 := fun Q' => by
    rw [← principal_divisor_apply]; rfl
  have c1 : c.E b.1 = point2 b.2 := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = 1 := by
    rw [hExact c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have key : ∀ Q' : Place2 K L, localizedCoordinateSubring W f (compositeValuationSubring W Q') = b.localizedCoordinateSubring f → Q'.1 u < 1 → point2 Q' = c.D := fun Q' e z' =>
    divisor_eq_of_le_of_degree_ge (fun R => by
      rw [hDivisor4, Finsupp.single_apply]
      split_ifs with e1 e2 e2
      · exact e1 ▸ (Q'.order_pos_iff_valuation_lt_one u0).2 z'
      · exact (e2 (e1 ▸ e)).elim
      · exact (R.order_nonneg_iff_valuation_le_one2 u).2 (((hs R).2 u).2.1.1
          ((h.valuationBounds K L W hW f ν.tr _ (hs R).1).2.2.1 (e2 ▸ hu))).1
      · rfl) (by rw [deg, Finsupp.degree_single])
  refine ⟨⟨c, (key Q hQ z).symm, c1, c0⟩, ?_, fun Q' e z' => ?_⟩
  · have := hDivisor4 Q
    rwa [← key Q hQ z, Finsupp.single_eq_same, ite_eq_left hQ, eq_comm] at this
  · exact Finsupp.single_left_injective one_ne_zero ((key Q' e z').trans (key Q hQ z).symm)

theorem exists_uniformizer_vanishing_at_point (h : HypFinitePoints) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q₀) (b : GoodReductionData L W)
    (on : b.1 ∈ residualTranscendenceLocus W f) (off : b ∉ ν.N) (Q : Place2 K L) (hQ : localizedCoordinateSubring W f (compositeValuationSubring W Q) = b.localizedCoordinateSubring f) :
    ∃ u ∈ b.localizedCoordinateSubring f, b.2.ord2 (b.1.reduce2 u) = 1 ∧ Q.1 u < 1 := by
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, hV, hb, hs⟩ := h.basic K L W hW
  have one_le_second_constant : ∀ V : ResidualTranscendentalValuation L W, hasGraphSizeBound (ResidueField W) V.residueField4 := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨hSecProp, ⟨c₀, -, -, E₀⟩, hSections8⟩ := h.sections K L W hW f ν.tr
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    eventually_le_degree_add_smul_pole (((hV V).2.2.1 f).1 on) (2 * V.g + 1 + ν.componentBranchCount V)).exists
  obtain ⟨c, -, -, hDegBound40⟩ := hSections8 c₀ c₀ n
  have hd : ∀ V ∈ residualTranscendenceLocus W f, 2 * V.g + 1 + ν.componentBranchCount V ≤ (c.E V).degree := fun V on => by
    rw [hDegBound40, E₀ _ on]; exact hn V on
  obtain ⟨y, hy, hySpec, hyProp⟩ := exists_mem_space_val_eq_sub_one h.hCombination4 (c.E b.1) (componentPlaces ν.N b.1) (P := b.2) (mt mem_component_places_iff.1 off)
    (le_trans (add_le_add_right (card_stableLead_le ν b.1) _) (hd _ on))
  have zero : ∀ b' ∈ ν.N, b'.2.ev ((Pi.single b.1 y : ∀ V : ResidualTranscendentalValuation L W, V.residueField4) b'.1 / b'.1.reduce2 (c.t (b'.localizedCoordinateSubring f))) = 0 := by
    obtain ⟨V, P⟩ := b
    rintro ⟨V', P'⟩ hN
    by_cases s : V' = V
    · subst s
      rw [Pi.single_eq_same]
      refine P'.ev_eq_of_residue ?_
      rw [map_zero, sub_zero]
      refine valuation_div_lt_one (V'.reduce_ne_zero_iff.2 (c.unit ⟨V', P'⟩ on)) ?_ (hyProp P' (mem_component_places_iff.2 hN))
      exact (sub_one_lt _).trans_eq (c.closed ⟨V', P'⟩ on)
    · rw [Pi.single_eq_of_ne s]
      exact P'.ev_eq_of_residue (by simp)
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => le_trans (by omega) (hd V on)) (Pi.single b.1 y) ⟨fun V _ => by
      by_cases s : V = b.1
      · subst s
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne s]
        exact zero_mem _, fun b₁ b₂ hbOne hbTwo e => by
      by_cases ne : b₁ = b₂
      · rw [ne]
      · rw [zero _ (huniq _ _ hbOne hbTwo e ne).1, zero _ (huniq _ _ hbTwo hbOne e.symm (Ne.symm ne)).1]⟩
  have mem : x / c.t (b.localizedCoordinateSubring f) ∈ b.localizedCoordinateSubring f :=
    ((hSecProp c).2 x hx fun V on => (hx' V on).1).1 _ (hb b).1 ((hb b).2 f).1
  generalize hu : x / c.t (b.localizedCoordinateSubring f) = u at mem
  have o : b.2.1 (b.1.reduce2 u) = WithZero.exp (-1) := by
    rw [← hu, b.1.reduce_div (hx' _ on).1 (c.unit b on), (hx' _ on).2, Pi.single_eq_same, map_div₀, hySpec,
      b.2.v_eq_sum_V (b.1.reduce_ne_zero_iff.2 (c.unit b on)), ← c.closed b on, ← WithZero.exp_sub, sub_sub_cancel_left]
  have lw := h.valuationBounds K L W hW f ν.tr _ (hb b).1
  have huMemV : u ∈ b.1.V := (((hb b).2 u).2.1.1 (lw.2.2.1 mem)).1
  obtain ⟨hQDom, hValBound⟩ := ((hs Q).2 u).2.2.1 (((lw.2.2.2.2.2.2.2.1 _ (hs Q).1).1 hQ.symm u mem).2
    (((hb b).2 u).2.2.2 ⟨huMemV, DivisorTheory.lt_one_iff_le_exp_neg_one.2 o.le⟩))
  have hQEvMemW : Q.ev u ∈ W := (W.valuation_le_one_iff _).1 hValBound.le
  refine ⟨u - algebraMap K L (Q.ev u), sub_mem mem (algebraMap_mem_local_ring hQEvMemW), ?_, Q.valuation_sub_ev_lt_one hQDom⟩
  rw [b.1.reduce_sub5 huMemV ((b.1.above _).2 hQEvMemW), b.1.reduce_algebraMap3 ⟨_, hQEvMemW⟩,
    (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 hValBound), map_zero, sub_zero, ord_eq_neg_of_valuation_eq_exp o, neg_neg]

end ResidueLifting2

theorem residue_lifting_and_parameters (h : HypFinitePoints) : ResidueGluingAndSimpleZeroLifting := by
  intro K L _ _ _ _ _ _ W hW f m Q₀ ν
  refine ⟨ResidueLifting2.exists_integral_lift_of_residues h hW ν, fun b on off Q hQ =>
    ⟨?_, fun u hu o z => (ResidueLifting2.divisor_order_and_unique_zero h hW ν b on off Q hQ u hu o z).2⟩⟩
  obtain ⟨u, hu, o, z⟩ := ResidueLifting2.exists_uniformizer_vanishing_at_point h hW ν b on off Q hQ
  exact (ResidueLifting2.divisor_order_and_unique_zero h hW ν b on off Q hQ u hu o z).1

end ArithmeticCore.Pipeline
