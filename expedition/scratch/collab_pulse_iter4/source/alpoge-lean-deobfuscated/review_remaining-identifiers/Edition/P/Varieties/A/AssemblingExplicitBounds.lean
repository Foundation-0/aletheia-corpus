/- Reading edition
Combines bounded relations, birational class counts, automorphism bounds and field counts
with uniqueness of generic point fields to prove the combined explicit bounds statement.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.H.HomogeneousCoordinateAlgebraIsomorphism
import P.Varieties.D.DenominatorsAndHomogeneousRatios
import P.Varieties.C.ConductorBoundsAndRatioFieldDescent
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2 ProjectiveVarieties2.B ProjectiveVarieties2.BirationalCase2 RatioFieldDescent
open IntermediateField hiding map

theorem RatioFieldDescent.nonempty_algEquiv_of_isFunctionField2 {Ω R R' : Type} [Field Ω] [Field R] [Field R'] [Algebra Ω R] [Algebra Ω R'] {N : ℕ} {P : Ideal (Poly2 N Ω)} {x : Fin N → R} {x' : Fin N → R'}
    (h : IsHomogeneousGenericPoint P x) (h' : IsHomogeneousGenericPoint P x') : Nonempty (R ≃ₐ[Ω] R') := by
  have e : ∀ f m, IsHomogeneous f m → (aeval x f = 0 ↔ aeval x' f = 0) := fun f m q => (h.1 f m q).symm.trans (h'.1 f m q)
  have z : ∀ l, x l = 0 ↔ x' l = 0 := fun l => by simpa using e (X l) 1 (isHomogeneous_X _ _)
  by_cases n : ∃ l, x l ≠ 0
  · obtain ⟨l, n⟩ := n
    have n' := mt (z l).2 n
    refine Homogenize3.nonempty_algEquiv_of_same_relations (Homogenize3.norm2 n h.2) (Homogenize3.norm2 n' h'.2) fun f => ?_
    obtain ⟨g, p, q⟩ := Homogenize3.exists_homogenization_iff l f
    exact (q R x n).symm.trans ((e g _ p).trans (q R' x' n'))
  · have k : ∀ l, x l = 0 := fun l => by_contra fun r => n ⟨l, r⟩
    refine Homogenize3.nonempty_algEquiv_of_same_relations (y := (0 : Fin N → R)) (y₂ := (0 : Fin N → R')) (top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, k]⟩)))
      (top_unique (h'.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, (z i).1 (k i)]⟩))) fun f => by simp

theorem combined_explicit_bounds_of_counts : CoreFoundations → BoundedRelationWithSupport → BirationalClassCount → AutomorphismCountBound → BoundedRamificationFieldCount → FamilyCountByFields → MainTheorems.ComputableFinitenessBound := by
  intro o ⟨c₁, p₁, h₁⟩ ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ hOp
  have ad := fun f g a b => ((o.addClosure f g).2 a b).1
  have hPairs := fun f g a b => ((o.addClosure f g).2 a b).2.1
  refine ⟨fun σ => c₁ σ + (c₂ σ + (c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ)), ad _ _ p₁ (ad _ _ p₂ (ad _ _ (hPairs _ _ (p₄.comp (ad _ _ .id p₃))
    (ad _ _ (hPairs _ _ (.const 2) p₃) (.const 1))) (hPairs _ _ p₃ p₃))), ?_⟩
  rintro N n d K _ _ S _ rfl
  obtain ⟨hTrace, hAdjoint, hProdLeExp⟩ := prod_absNorm_mul_discr_le_exp S
  generalize hσ : N + d + finrank ℚ K = σ
  refine ⟨fun I g => ?_, ?_⟩
  · obtain ⟨L, R, _, _, _, _, _, x, t, χ, a1, a2, a3, hIterLe, hIterLeAck, hNext, a7⟩ := h₁ σ N n d K S hσ.le I g
    exact ⟨L, R, _, ‹_›, _, _, _, x, t, χ, a1.trans le_self_add, a2, a3, hIterLe, hIterLeAck, hNext.trans le_self_add,
      fun α => (a7 α).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) (zero_le_one.trans hAdjoint))⟩
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ.le
  refine (count2 (s := Birational2 K) (Real.exp_pos ((c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) * EffectiveCase2.logConductorSize S)).le t2 fun J hJ => ?_).imp fun U u =>
    ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul, ← Nat.cast_add]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_add_self) (zero_le_one.trans hAdjoint))
  by_cases ex : ∃ I, Birational2 (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ.le J R z hJ hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) hTrace
  obtain ⟨𝓛, l1, hMain⟩ := h₄ (σ + c₃ σ) K (AlgebraicClosure K) _ (by omega) m0
  have hMapIdeal : ∀ {I : Ideal (Poly2 N K)} {x : Fin N → R} {W : IntermediateField K R}, IsHomogeneousGenericPoint (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, IsHomogeneousGenericPoint (I.map (map (algebraMap K K))) y :=
    fun h w => dropUnit h (o.field N K _ _).1 (fun f m q c => Homogenize3.aeval_smul_of_isHomogeneous22 q c _) w
  obtain ⟨U, u1, hUSpec⟩ := exists_finset_representatives_of_encard_le (p := fun (I : Ideal (Poly2 N K)) (W : IntermediateField K R) => IsAdmissibleVariety n d S I ∧ ∃ x : Fin N → R,
      IsHomogeneousGenericPoint (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (hOp K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 (fun L r => hMain L (r.trans (Nat.cast_le.2 le_add_self))) a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(hMapIdeal h w).elim fun y q => Homogenize3.fg_of_adjoin_ratios q.2, fun a q => by
          obtain ⟨b, r⟩ := interp h (q.algHom W.val) (CliffordSums.rescaleUnit (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.secondExport N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, cast_le_exp_of_mul_le_exp (abs_nonneg _) hAdjoint hProdLeExp a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := RatioFieldDescent.nonempty_algEquiv_of_isFunctionField2 h' hz
  obtain ⟨I', m, -, y, q, w⟩ := hUSpec I _ ⟨g, _, isFunctionField_map_algEquiv e h, rfl⟩
  obtain ⟨s, s1⟩ := hMapIdeal (isFunctionField_map_algEquiv e h) rfl
  obtain ⟨s', s2⟩ := hMapIdeal q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end ProjectiveVarieties2.C
