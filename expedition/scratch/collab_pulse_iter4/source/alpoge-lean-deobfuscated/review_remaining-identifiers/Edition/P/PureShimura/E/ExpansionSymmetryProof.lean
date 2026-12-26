/- Reading edition
Combines group, reduction, form-relation and derived inputs to prove the symmetry and
commutation properties of expansion terms.
-/

import P.PureShimura.L.LocalIntegralityAndWittActions
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.E.ExpansionAndTorusStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
section
variable {n l : ℕ} {H : Transfer4.WeightedLieData n l} {Λ : FiniteGrowthAlgebra.AuxVar2 l}
end
section
variable {p n : ℕ} (e : Loc p)
variable {e} {g g' : SquareMatrix n e.K}
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {P : CoordinateFamily e}
omit [Fact p.Prime] in
theorem expansion_term_symmetries_of_inputs (grp : GroupStructureAndHeckeTori) (red : IsogenyRelationAxioms) (formRelation_main_properties : FormalNeighborRelationAxioms) (galoisConjugation_of_inputs : FrobeniusTransportCompatible) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) : ExpansionTermSymmetries := fun D C g hg => by
  obtain ⟨c1, -, grp⟩ := grp D C g hg
  obtain ⟨c2, -, red⟩ := red D C g hg
  obtain ⟨cFst, -, formRelation_main_properties⟩ := formRelation_main_properties D C g hg
  obtain ⟨cSnd, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D C g hg
  refine ⟨c1 + c2 + cFst + cSnd + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, hPCond, hPSpec, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, hRed⟩ := red p e eg (by omega)
  obtain ⟨n1, hnProp⟩ := formRelation_main_properties p e eg (by omega)
  replace galoisConjugation_of_inputs := galoisConjugation_of_inputs p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at galoisConjugation_of_inputs
  have σ := e.hH.1
  have hMulInv : ∀ a ∈ e.hImageMem4, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.hImageMem4, IntegralChangeOfBasis (P.rightMulA η) P → ∃! j, j ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ FormAlgebra (P.rightMulA η) (P.survives j) := fun η a r =>
    let ⟨_, m, _⟩ := (hnProp _ _ _ m0).2.2.1 η a
    ((hnProp _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, HasLocalProductExpansion P η j → HasLocalProductExpansion P η' j' → HasLocalProductExpansion P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, mulRight_mulRight (P := P) _ _ ▸ mulLeft_mulLeft (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, HasLocalProductExpansion P η j → HasLocalProductExpansion P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.eventual_base_mem P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := hPSpec
    exact ⟨hPCond.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [mulRight_mulRight, mulRight_mulRight, hMulInv _ s'.1, mulRight_one] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (hRed _ _ _ _ a).1 _ m
    obtain ⟨k, -, hkFst, hkSnd⟩ := (hRed _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (hkSnd ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [hkSnd, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.nsmul_eq_zero_of_mem_kernel (model_bound_of_growth_and_coordinates D _ hg e.hundred_le_lam).1 u e2, adelic_map_one, Matrix.one_mul, show (P.rightMulA _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (hMulInv _ s'.1), Matrix.mul_one]
  · have hγ := mem_good_of_mem_levelSet (e := e) hPCond
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (hnProp _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((hnProp _ _ _ m).2.2.2.2.1 _ _ _ ((hnProp _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have hjMemG : j ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (inv_mem_and_mul_inv σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (inv_mem_and_mul_inv σ hW).1
    have hMapJEq : j.map e.σ = j := by
      have h1 := ((((galoisConjugation_of_inputs _).2 _ (((galoisConjugation_of_inputs P).2 _ hPSpec).2.1 η s.1)).1 _ _ (((galoisConjugation_of_inputs P).2 _ hPSpec).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [mulRight_mulRight, mulRight_mulRight, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, hMulInv _ hγ, Matrix.mul_one,
        show ((P.rightMulA γ).survives _).rightMulA γ⁻¹ = ((P.rightMulA γ).rightMulA γ⁻¹).survives _ from rfl, mulRight_mulRight, hMulInv _ hγ, mulRight_one] at h2
      exact un ⟨s.1, map_mem_group2 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have hPowProp : ∀ m : ℕ, HasLocalProductExpansion P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, e.I g := fun g h => FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero (by omega)) h
    obtain ⟨f, hf⟩ := e.weightLevelSet e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have hMapJPowEq : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) hMapJEq)
    have h3 := Loc.S.mul (I _ (inv_mem_and_mul_inv σ (pow_mem hjMemG i'.1)).1) (hf _ _ ((I j hjMemG).pow _) ((I j hjMemG).pow _) (hMapJPowEq _) (hMapJPowEq _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (inv_mem_and_mul_inv σ (pow_mem hjMemG i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨hjMemG, hMapJEq, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), hPowProp m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [hMapJEq] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (inv_mem_and_mul_inv σ hjMemG).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'
end PureShimura2.LatticeModel
