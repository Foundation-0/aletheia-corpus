/- Reading edition
Proves that lying in the same integral coset is transitive and preserved by degree-zero
quotients, then combines many auxiliary hypotheses into the main finiteness statement.
-/

import P.PureShimura.F.FrameMatricesAndTwistedRelations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix X
open FiniteGrowthAlgebra.ChevalleyLocal (G_map)

theorem sameIntegralCoset_quotient {p : ℕ} {e : Loc p} {b h h'} (s : e.sameIntegralCoset h h') (N : ℕ) : e.sameIntegralCoset (e.iteratedTwist b N h) (e.iteratedTwist b N h') := by
  induction N with
  | zero => exact s
  | succ N ih =>
    obtain ⟨k, m, q⟩ := ih
    exact ⟨k.map e.σ, G_map e.σ.toRingHom eq_zero_of_zsmul_eq_zero (fun a h => (e.frobeniusOnValuationRing ⟨a, h⟩).2) m, by rw [Loc.iteratedTwist, Loc.iteratedTwist, q, Matrix.map_mul, mul_assoc]⟩
theorem sameIntegralCoset_trans2 {p : ℕ} {e : Loc p} {h h' h''} (s : e.sameIntegralCoset h h') (t : e.sameIntegralCoset h' h'') : e.sameIntegralCoset h h'' :=
  let ⟨_, m, q⟩ := s
  let ⟨_, m', q'⟩ := t
  ⟨_, mul_mem m m', by rw [q', q, mul_assoc]⟩
set_option maxHeartbeats 1000000 in
theorem hYBox (k : consistentBlockSum KeyAssumptions) (psi : RetractionForLocalCharts) (pieceRange : StripDataExists) (arithmetic_action_preserves_curve : transcendentalRatioDiscVariation) (formRelation_main_properties : tubeRelationProperties) (galoisConjugation_of_inputs : galoisConjugationProperties) (reduction_step3 : Level3FrobFrameTransfer) (tow : ExistsUniqueTransitionStatement) (split_height_of_pair_axioms : stepDependsOnlyOnData) (sigma_equivariant : transferAcrossDomain)
    (hDiagInput2 : stepEquivariance) (field_construction_assembly : stepGaloisCompatibility) (step_disc_proximity_of_inputs : stepDiscProximity) : HasModel2 := fun D 𝒞 g s => by
  obtain ⟨c, c0, u⟩ := step_disc_proximity_of_inputs D 𝒞 g s
  obtain ⟨c', -, v⟩ := (k.conj2 (consistentBlockSum.conj2 psi ((polyEvalAt pieceRange).conj2 ((polyEvalAt arithmetic_action_preserves_curve).conj2 (consistentBlockSum.conj2 formRelation_main_properties (consistentBlockSum.conj2 galoisConjugation_of_inputs (consistentBlockSum.conj2 reduction_step3 (consistentBlockSum.conj2 tow (consistentBlockSum.conj2 split_height_of_pair_axioms
    (consistentBlockSum.conj2 sigma_equivariant (consistentBlockSum.conj2 hDiagInput2 field_construction_assembly))))))))))) D 𝒞 g s
  refine ⟨c + c', by omega, fun p _ e t l => ?_⟩
  obtain ⟨J, ok, ⟨-, ⟨r⟩⟩, ⟨_, arithmetic_action_preserves_curve⟩, formRelation_main_properties, galoisConjugation_of_inputs, reduction_step3, tow, split_height_of_pair_axioms, sigma_equivariant, hDiagInput2, field_construction_assembly⟩ := v p e t (by omega)
  have hRelationSymm : ∀ {P Q : CoordinateFamily e}, FormAlgebra P Q → FormAlgebra Q P := fun n => (formRelation_main_properties.1 _ _ n).1
  have tr : ∀ {P Q T : CoordinateFamily e}, FormAlgebra P Q → FormAlgebra Q T → FormAlgebra P T := fun n m => (formRelation_main_properties.1 _ _ n).2.1 _ (.inl m)
  have hEqAndRelated : ∀ {P Q : CoordinateFamily e} {h b h' b'}, CombinedMaskIndex P h b → CombinedMaskIndex Q h' b' → FormAlgebra P Q → b = b' ∧ e.sameIntegralCoset h h' := fun a b n =>
    ((formRelation_main_properties.2 _ _ _ a).2.2.2.2.1 _ _ _ b).1 n
  have hHRelationSymm : ∀ {h h'}, e.sameIntegralCoset h h' → e.sameIntegralCoset h' h := fun ⟨_, m, q⟩ => ⟨_, (J.gamma3 m).1, by rw [q, mul_assoc, (J.inv_mem4 (mem_G_top_of_integral m)).1, mul_one]⟩
  refine ⟨ComposedTransition r, fun N P h b h' m x z => ?_, ?_, ?_, ?_, ?_, ?_, fun N P h b h' Q Λ Δ Δ' m y x x' => ?_⟩
  · obtain ⟨k, mk, G', w'⟩ := (arithmetic_action_preserves_curve r ⊤ b).1 h' x
    have f : Frame2 P h b := ⟨1, one_mem _, isWeightTriangular_iff_subFamily.2 (diagonal_weightSupported (nonnegDotSubmonoid e.μ).zero_mem _), (mul_one h).symm ▸ m⟩
    obtain ⟨G, w⟩ := J.exists_twisted_relation f
    obtain ⟨k', rfl, -⟩ := (J.gamma3 mk).2
    obtain ⟨U, U', V, hUV, -⟩ := (arithmetic_action_preserves_curve r ⊤ b).2.2 N h _ G G' ((arithmetic_action_preserves_curve r ⊤ b).2.1 h G w (J.mem_group_of_frameMatrix formRelation_main_properties f)) w w' fun i j => by
      rw [← mul_assoc, mul_apply, Finset.mul_sum]
      exact sum_mem fun q _ => mul_assoc (_ : e.K) _ _ ▸ mul_mem (z i q) (k' q j).2
    obtain ⟨Q, st⟩ := (tow r ok N ⟨b, h, _, U, U', V, hUV⟩ P f).1
    obtain ⟨_, -, -, hqMem3⟩ := id st.2.1
    exact ⟨Q, _, P, Q, (formRelation_main_properties.2 _ _ _ m).1, (formRelation_main_properties.2 _ _ _ hqMem3).1, ⟨_, hqMem3⟩, ⟨_, mk, rfl⟩, st⟩
  · rintro N P h b h' Q m ⟨𝔞, P₁, Q₁, n, n', ⟨h'', hqMem3⟩, s, ⟨_, -, -, m₁⟩, ⟨k, mk, -, m₂⟩, -⟩
    obtain rfl := (hEqAndRelated m m₁ n).1
    exact ⟨h'', hqMem3, sameIntegralCoset_trans2 (sameIntegralCoset_quotient s N) (sameIntegralCoset_trans2 ⟨k, mk, rfl⟩ (hEqAndRelated m₂ hqMem3 n').2)⟩
  · rintro N P P' h' h'' Q Q' ⟨𝔞, P₁, Q₁, n, n', -, s, st⟩ ⟨𝔟, P₂, Q₂, o, o', -, s', st'⟩ q sl
    have hComposedRelation := tr (tr (hRelationSymm n) q) o
    obtain ⟨_, -, -, m₁⟩ := id st.1
    obtain ⟨_, -, -, m₂⟩ := id st'.1
    obtain ⟨k, mk, -, m₃⟩ := id st.2.1
    have hBaseEq := (hEqAndRelated m₁ m₂ hComposedRelation).1
    obtain ⟨_, G', _, -, w', -⟩ := 𝔟.ok
    rw [← hBaseEq] at w'
    have s₂ := sameIntegralCoset_trans2 (sameIntegralCoset_trans2 (hHRelationSymm s) sl) s'
    obtain ⟨Q₃, n₃, f₃⟩ := (reduction_step3 Q₁ _ _).2 _ _ m₃ (sameIntegralCoset_trans2 (hHRelationSymm ⟨k, mk, rfl⟩) (sameIntegralCoset_quotient s₂ N)) (((reduction_step3 _ _ _).1 st.1).2.2.2 N _ _ w')
    obtain ⟨𝔠, e1, e2, hComparisonAux, sc⟩ := sigma_equivariant r ok N 𝔞 _ _ P₂ Q₃ 𝔟.h 𝔟.h' G' st hComposedRelation n₃ (hBaseEq ▸ st'.1) w' s₂ f₃
    exact tr ((formRelation_main_properties.1 _ _ (tr (hRelationSymm n') n₃)).2.1 _ (.inr ((tow r ok N 𝔟 P₂ st'.1).2 _ _ (split_height_of_pair_axioms r ok N 𝔠 𝔟 _ _ (e1.trans hBaseEq) e2 hComparisonAux sc) st'))) o'
  · rintro N P h' Q η m ⟨𝔞, P₁, Q₁, n, n', ⟨_, hqMem3⟩, s, st⟩
    exact ⟨𝔞, _, _, (formRelation_main_properties.1 _ _ n).2.2.1 η m, (formRelation_main_properties.1 _ _ n').2.2.1 η m, ((formRelation_main_properties.2 _ _ _ hqMem3).2.2.1 η m).imp fun _ h => h.1, s,
      (hDiagInput2 r ok N 𝔞 _ _ st).1 η m⟩
  · rintro N P h' Q g m ⟨𝔞, P₁, Q₁, n, n', ⟨_, hqMem3⟩, ⟨k, mk, s⟩, st⟩
    obtain ⟨𝔟, e1, e2, hbStep⟩ := (hDiagInput2 r ok N 𝔞 _ _ st).2 g m
    exact ⟨𝔟, _, _, (formRelation_main_properties.1 _ _ n).2.2.2.1 g, (formRelation_main_properties.1 _ _ n').2.2.2.1 g, ⟨_, e1 ▸ (formRelation_main_properties.2 _ _ _ hqMem3).2.2.2.1 g m⟩,
      ⟨k, mk, by rw [e2, s, mul_assoc]⟩, hbStep⟩
  · rintro N P h' Q P' Q' ⟨𝔞, P₁, Q₁, n, n', ⟨_, hqMem3⟩, ⟨k, mk, s⟩, st⟩ cp hPairAux
    have hPowOne := galoisConjugation_of_inputs 1
    simp only [pow_one] at hPowOne
    obtain ⟨_, -, -, -, _, _, a₁, -⟩ := id st.1
    obtain ⟨_, -, -, -, _, _, a₂, -⟩ := id st.2.1
    obtain ⟨P₂, c₁⟩ := (hPowOne P₁).1 _ _ _ a₁
    obtain ⟨Q₂, c₂⟩ := (hPowOne Q₁).1 _ _ _ a₂
    obtain ⟨𝔟, e1, e2, hbStep⟩ := field_construction_assembly r N 𝔞 _ _ _ _ st c₁ c₂
    exact ⟨𝔟, P₂, Q₂, (((hPowOne P).2 _ cp).1 _ _ c₁).2.2 n, (((hPowOne Q₁).2 _ c₂).1 _ _ hPairAux).2.2 n', ⟨_, e1 ▸ ((hPowOne Q).2 _ hPairAux).2.2.2.2 _ _ hqMem3⟩,
      ⟨k.map e.σ, G_map e.σ.toRingHom eq_zero_of_zsmul_eq_zero (fun a h => (e.frobeniusOnValuationRing ⟨a, h⟩).2) mk, by rw [e2, s, Matrix.map_mul]⟩, hbStep⟩
  obtain ⟨U, U', ev, hEvalPair, g, ⟨a1, a2, a3, -, hLeftConclusion⟩, ⟨hRightCondition, hRightAux, hRightBound, -, hRightConclusion⟩, z⟩ := u p e t (by omega) r ok N P h b h' Q Λ Δ Δ' m y x x'
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q : (0 : ℝ) < c * p ^ (N + 1) := by positivity
  have q' : (c : ℝ) * p ^ (N + 1) ≤ (c + c' : ℕ) * p ^ (N + 1) := by gcongr; omega
  have le := Real.rpow_le_rpow_of_exponent_le p1.le (show -1 / (c * p ^ (N + 1) : ℝ) ≤ -1 / ((c + c' : ℕ) * p ^ (N + 1)) by
    rw [neg_div, neg_div]; exact neg_le_neg (one_div_le_one_div_of_le q q'))
  have lt := Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (q.trans_le q'))
  exact ⟨U, U', ev, hEvalPair, g, ⟨a1, a2, fun i => (a3 i).trans le, lt, hLeftConclusion⟩, ⟨hRightCondition, hRightAux, fun i => (hRightBound i).trans le, lt, hRightConclusion⟩, z⟩

end PureShimura2.LatticeModel.TriBits
