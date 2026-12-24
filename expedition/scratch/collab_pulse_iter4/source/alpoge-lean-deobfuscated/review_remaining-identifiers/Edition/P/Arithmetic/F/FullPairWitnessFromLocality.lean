/- Reading edition
Shows a function field has a nonzero element bounded at every place except one and small
at a given finite set, then proves the full pair witness property from locality.
-/

import P.Arithmetic.V.ValuationSubringCoverLemmas

namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing ParameterLocalRing ValuationCovers

theorem Place3.exists_function_poles_only_at {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [hasGraphSizeBound K L] (o : Place2 K L)
    (A : Finset (Place2 K L)) : ∃ x : L, x ≠ 0 ∧ ∀ Q ≠ o, Q.1 x ≤ 1 ∧ (Q ∈ A → Q.1 x < 1) := by
  classical
  set D : Divisor3 K L := Finsupp.single o ((genus2 K L : ℤ) + A.card) - ∑ Q ∈ A, point2 Q with hD
  have := degree_add_one_le_dimension_add_genus D
  have d : D.degree = genus2 K L := by simp [hD]
  obtain ⟨x, hx, x0⟩ := exists_ne_zero_of_dim_pos (D := D) (by omega)
  refine ⟨x, x0, fun Q ne => ?_⟩
  have e : D Q = -if Q ∈ A then 1 else 0 := by simp [hD, ne, Finsupp.single_apply]
  have := mem_riemann_roch_iff_valuation_le.1 hx Q
  rw [e] at this
  refine ⟨this.trans ?_, fun a => this.trans_lt ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; split_ifs <;> omega
  · rw [← WithZero.exp_zero, WithZero.exp_lt_exp, ite_eq_left a]; omega

theorem full_pair_witness_of_locality (h : HypLocality) : ReductionLocusConnected := by
  classical
  intro K L _ _ _ _ _ _ W hW f hf S sub ⟨V₁, h₁⟩ cl
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have fin := (h.closure K L W hW f hf).1.subset (Set.sdiff_subset (t := S))
  have : ∀ V : ResidualTranscendentalValuation L W, ∃ P Q, localizedCoordinateSubring W f (compositeValuationSubring W Q) = GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ f := fun V => by
    obtain ⟨_, -⟩ := hV V
    obtain ⟨t, ht, -⟩ := hasGraphSizeBound.ex (k := ResidueField W) (F := V.residueField4)
    obtain ⟨P, -⟩ := exists_mem_ne_zero_order ht
    exact ⟨P, (h.basisBounds K L W hW f hf _ (hb ⟨V, P⟩).1 ((hb ⟨V, P⟩).2 f).1).2.1⟩
  choose P Q e using this
  refine sub.antisymm (Set.sdiff_eq_empty.1 (by_contra fun ne => ?_))
  obtain ⟨x, x0, hx⟩ := Place3.exists_function_poles_only_at (Q V₁) (fin.toFinset.image Q)
  obtain ⟨a, a0, ⟨V, hVSpec, ev⟩, ha⟩ := exists_normalizing_constant_on_finite_set fin (Set.nonempty_iff_ne_empty.2 ne) x0 fun V => (hV V).2.1 _
  obtain ⟨_, -⟩ := hV V
  have val : ∀ R : Place2 K L, R.1 (x / algebraMap K L a) = R.1 x := fun R => by rw [map_div₀, R.2.2 a a0, div_one]
  have off : ∀ p R, localizedCoordinateSubring W f (compositeValuationSubring W R) = GoodReductionData.localizedCoordinateSubring ⟨V, p⟩ f → R ≠ Q V₁ := fun p R c d =>
    hVSpec.2 (cl ⟨V₁, P V₁⟩ ⟨V, p⟩ h₁ hVSpec.1 ((e V₁).symm.trans (d ▸ c)))
  have reg : ∀ p, x / algebraMap K L a ∈ GoodReductionData.localizedCoordinateSubring ⟨V, p⟩ f := fun p =>
    h.locality K L W hW f hf _ (hb ⟨V, p⟩).1 ((hb ⟨V, p⟩).2 f).1 _
      (fun b m c => ha _ ⟨m, fun s => hVSpec.2 (cl b ⟨V, p⟩ s hVSpec.1 c)⟩) fun R c => val R ▸ (hx R (off p R c)).1
  have z : (Q V).1 (x / algebraMap K L a) < 1 := val _ ▸ (hx _ (off _ _ (e V))).2
    (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 hVSpec))
  have l := (((local_ring_eq_iff_dominates (hQ (Q V)).1 (hb ⟨V, P V⟩).1).1 (e V)) _ ((e V).ge (reg _))).2
    (((hQ (Q V)).2 _).2.2.2 ⟨z.le, by rw [((Q V).ev_eq_zero_iff_lt_one z.le).2 z, map_zero]; exact zero_lt_one⟩)
  obtain ⟨p, hp⟩ := exists_mem_ne_zero_order (transcendental_of_val_ne_one (P V) (V.reduce_ne_zero_iff.2 (by
    rw [map_div₀, ev, div_self (by simpa using a0)])) (((hb ⟨V, P V⟩).2 _).2.2.1 l).2.ne)
  exact hp (((hb ⟨V, p⟩).2 _).2.1.1 (local_ring_le_valuation_subring (hb ⟨V, p⟩).1 (reg p))).2

end ArithmeticCore.Pipeline
