/- Reading edition
Characterizes the centralizer of a pair, transfers denominator bounds across local
conjugation, and combines fixed-point orbit bounds with a family estimate to bound cell
orbits.
-/

import P.PureShimura.A.AdelicCongruenceReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.AdelicCongruence
open Matrix L
open Transfer4 (Lower2)
open W (reindexRat)
theorem mem_centralizer_pair_iff {n : ℕ} {K : Type} [Field K] {a b k : GL (Fin n) K} : k ∈ genericFiberMap {a.1, b.1} ↔ a * k = k * a ∧ b * k = k * b :=
  ⟨fun h => have := ((Submonoid.mem_units_iff _ _).1 h).1
    ⟨Units.ext (this _ (.inl rfl)), Units.ext (this _ (.inr rfl))⟩, fun h =>
    have : ∀ z ∈ ({a.1, b.1} : Set _), z * k.1 = k.1 * z := by
      rintro _ (rfl | rfl); exacts [congrArg Units.val h.1, congrArg Units.val h.2]
    (Submonoid.mem_units_iff _ _).2 ⟨this, fun z c => Commute.units_inv_right (this z c)⟩⟩
theorem denominator_bound_of_local_conj {n N : ℕ} {a a' : FiniteGrowthAlgebra n} (h : Lower2 N a.1) (e : ∀ l : pairConsistencyIndicator, ∃ κ, Control (padicVal l) 1 κ ∧ shiftedCoordEval l a' = κ⁻¹ * shiftedCoordEval l a * κ) : Lower2 N a'.1 :=
  (intMatrix_denom_iff h.1).1 fun l => by
    obtain ⟨κ, p, q⟩ := e l
    simpa [q] using coeff_degree_bound_mul (coeff_degree_bound_mul (isLinearApproach_inv p) ((intMatrix_denom_iff h.1).2 h l) one_pos.le (by positivity)) p (by positivity) one_pos.le
theorem cell_orbit_bound_of_fixed_point (boundExists : fixedPointOrbitBound) (auxiliary_bound_of_function_estimate : LocalIntegrality2) : cellOrbitBoundStatement := fun n => by
  classical
  obtain ⟨c, h0⟩ := boundExists n
  refine ⟨c, fun D k r z Δ N M δ w g hn em d1 x hx hPointAux => ?_⟩
  have m := g.pos.2.1
  have n1 : ∀ l ∉ g.T, ‖(M : ℚ_[l.1])‖ = 1 := fun l h =>
    Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 (mt (g.pos.2.2.2 l).2 h))
  choose 𝒱 v1 v2 v3 using fun l => (g.lo l).exists_fourth_roots
  obtain ⟨j, U, y, d, a1, a2, a3⟩ := h0 D k r z Δ N M (∏ l ∈ g.T, g.I l) g.Γ (fun e => {a | a ∈ Q D ∧ e.1 ≠ 1 ∧
    (∀ a ∈ [e.1, e.2], a ∈ Q D ∧ Lower2 N a.1) ∧ (∀ l ∉ g.T, shiftedCoordEval l.1 a ∈ levelCongruenceSubgroup D M l) ∧ ∀ l : g.T, ∃ κ ∈ ProductExpansionNormBounds D.L l.1,
      shiftedCoordEval l.1 e.1 = κ⁻¹ * shiftedCoordEval l.1 δ * κ ∧ shiftedCoordEval l.1 e.2 = κ⁻¹ * shiftedCoordEval l.1 w * κ ∧ ↑(κ * shiftedCoordEval l.1 a) ∈ 𝒱 l}) hn em (grading_rep g) fun e =>
    ⟨fun a ⟨hBaseCondition, hSecondCondition, hThirdCondition, hGammaCondition, hFinalCondition⟩ => ⟨hBaseCondition, hSecondCondition, hThirdCondition, fun γ hγ => by
      obtain ⟨g1, g2⟩ := (mem_principalCongruence_iff2 three_pos dvd_rfl).1 hγ
      have t : ∀ a ∈ [e.1, e.2], γ * a * γ⁻¹ ∈ Q D ∧ Lower2 N (γ * a * γ⁻¹).1 := fun a p => ⟨mul_mem (mul_mem g1 (hThirdCondition a p).1) (inv_mem g1),
        denominator_bound_of_local_conj (hThirdCondition a p).2 fun l => ⟨_, isLinearApproach_inv (bounded_of_mem_congruence (g2 l)), by rw [map_mul, map_mul, map_inv, inv_inv]⟩⟩
      refine ⟨mul_mem g1 hBaseCondition, fun o => hSecondCondition (by simpa using o), List.forall_mem_cons.2 ⟨t _ (by simp), List.forall_mem_singleton.2
        (t _ (by simp))⟩, fun l p => ?_, fun l => ?_⟩
      · rw [map_mul]
        exact mul_mem (congruence_mono (norm_nonneg _) ((norm_natCast_le_one7 3).trans (n1 l p).ge) (norm_natCast_le_one7 M) (g2 l)) (hGammaCondition l p)
      · obtain ⟨κ, hKappaMem, hKappaGroup, hKappaLower, hKappaTerm⟩ := hFinalCondition l
        refine ⟨_, mul_mem hKappaMem (inv_mem (g2 l)), ?_, ?_, by rwa [map_mul, mul_assoc, inv_mul_cancel_left]⟩ <;>
          simp only [map_mul, map_inv, hKappaGroup, hKappaLower] <;> group⟩, by
      generalize_proofs
      set S : Set (FiniteGrowthAlgebra D.n) := {a | _} with hS
      obtain o | ⟨a₀, p₀⟩ := S.eq_empty_or_nonempty
      · exact ⟨∅, Nat.zero_le _, fun a p => absurd (o ▸ p) (Set.notMem_empty a)⟩
      choose κ hKappaMem hKappaGroup hKappaLower _ using p₀.2.2.2.2
      have t : ∀ a : S, ∀ l : g.T, ↑(κ l * shiftedCoordEval l.1 a.1) ∈ 𝒱 l := fun a l => by
        obtain ⟨κ', u1, hKappaPrimeGroup, hKappaPrimeLower, u4⟩ := a.2.2.2.2.2 l
        have t : ∀ s : padicGL D.n l.1, (κ l)⁻¹ * s * κ l = κ'⁻¹ * s * κ' → s * (κ l * κ'⁻¹) = κ l * κ'⁻¹ * s := fun s p =>
          calc _ = κ l * ((κ l)⁻¹ * s * κ l) * κ'⁻¹ := by group
            _ = _ := by rw [p]; group
        have := v2 l (κ l * κ'⁻¹) ⟨(ProductExpansionNormBounds _ _).mul_mem (hKappaMem l) (inv_mem u1), mem_centralizer_pair_iff.2 ⟨t _ ((hKappaGroup l).symm.trans hKappaPrimeGroup), t _ ((hKappaLower l).symm.trans hKappaPrimeLower)⟩⟩ _ u4
        rwa [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, inv_mul_cancel_left] at this
      obtain ⟨R, -, r2, hRProperty⟩ := exists_finset_section_image Set.univ fun (a : S) (l : g.T) => (⟨_, t a l⟩ : 𝒱 l)
      refine ⟨R.image (↑), Finset.card_image_le.trans (r2.trans ?_), fun a p => ?_⟩
      · rw [Fintype.card_pi, ← g.T.prod_coe_sort]
        exact Finset.prod_le_prod fun l _ => (Fintype.card_coe _).trans_le (v1 l)
      obtain ⟨b, u, v⟩ := hRProperty ⟨a, p⟩ trivial
      refine ⟨b, Finset.mem_image_of_mem _ u, (mem_image_iff_local_conditions g).2 ⟨mul_mem (inv_mem b.2.1) p.1, fun l => ?_⟩⟩
      rw [map_mul, map_inv]
      by_cases o : l ∈ g.T
      · have := QuotientGroup.eq.1 (congrArg Subtype.val (congrFun v ⟨l, o⟩))
        rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
      · exact congruence_le_local_compact g l (mul_mem (inv_mem (b.2.2.2.2.1 l o)) (p.2.2.2.1 l o))⟩
  refine ⟨j, U, y, d, a1, a2, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  choose s s1 s2 using hq.2
  choose ζ hOneLeZ2 topGram u u1 hKappaPrimeGroup using fun l => v3 l _ (s1 l)
  obtain ⟨p, p1, p2⟩ := auxiliary_bound_of_function_estimate D g.pos.1 g.T (fun l => if l ∈ g.T then u l else 1) (M * M ^ 2) (by positivity)
    (fun l h => by rw [ite_eq_left h]; exact u1 l) fun l h => ite_eq_right h
  have hLocalCondition := (intMatrix_denom_iff m).2 (denominator_bound_of_mem g hq)
  have t := fun l => conj_mem_congruence_of_denominator m (local_image_mem_aut hq.1 _) (hLocalCondition l) (p2 l)
  have t0 : ∀ l ∉ g.T, shiftedCoordEval l.1 (q⁻¹ * (p * q)) ∈ levelCongruenceSubgroup D M l := fun l h => by
    convert t l using 1
    rw [ite_eq_right h, map_mul, map_mul, map_inv]; group
  have t1 : ∀ l ∈ g.T, (ζ l)⁻¹ * shiftedCoordEval l.1 (p * q) ∈ ProductExpansionNormBounds D.L l := fun l h => by
    convert mul_mem (hKappaPrimeGroup l) ((g.lo l).level2.1 (mul_mem (s2 l) (congruence_le_local_compact g l (t l)))) using 1
    rw [ite_eq_left h, map_mul]; group
  have r1 := mul_mem p1 hq.1
  generalize p * q = ρ at t0 t1 r1
  have hCommuteImp : ∀ (l : pairConsistencyIndicator) a, shiftedCoordEval l a * ζ l = ζ l * shiftedCoordEval l a →
      shiftedCoordEval l (ρ⁻¹ * a * ρ) = ((ζ l)⁻¹ * shiftedCoordEval l ρ)⁻¹ * shiftedCoordEval l a * ((ζ l)⁻¹ * shiftedCoordEval l ρ) := fun l a e => by
    rw [map_mul, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc _ (ζ l), ← e]; group
  have t2 : ∀ a ∈ [δ, w], (∀ l : pairConsistencyIndicator, shiftedCoordEval l a * ζ l = ζ l * shiftedCoordEval l a) → (ρ⁻¹ * a * ρ ∈ Q D ∧ Lower2 N (ρ⁻¹ * a * ρ).1) ∧
      reindexRat (ρ⁻¹ * a * ρ).1 (reindexRat ρ⁻¹.1 x) = reindexRat ρ⁻¹.1 x := fun a b e => ⟨⟨mul_mem (mul_mem (inv_mem r1) (hPointAux a b).1) r1,
    denominator_bound_of_local_conj (hPointAux a b).2.1 fun l => if h : l ∈ g.T then ⟨_, bounded_of_mem_congruence (t1 l h), hCommuteImp l a (e l)⟩ else ⟨shiftedCoordEval l ρ, by
      simpa [n1 l h] using coeff_degree_bound_mul (hLocalCondition l) (bounded_of_mem_congruence (t0 l h)) (by positivity) one_pos.le, by rw [map_mul, map_mul, map_inv]⟩⟩, by
    rw [← reindexRat_mul, Units.val_mul, Units.mul_inv_cancel_right, Units.val_mul, reindexRat_mul, (hPointAux a b).2.2]⟩
  have e1 := fun l => (mem_centralizer_pair_iff.1 (hOneLeZ2 l).2).1
  have e2 := fun l => (mem_centralizer_pair_iff.1 (hOneLeZ2 l).2).2
  refine a3 _ ⟨(ρ⁻¹ * δ * ρ, ρ⁻¹ * w * ρ), ρ⁻¹ * q, ⟨mul_mem (inv_mem r1) hq.1, fun o => d1 (by simpa [mul_assoc, inv_mul_eq_one] using o),
    List.forall_mem_cons.2 ⟨(t2 _ (by simp) e1).1, List.forall_mem_singleton.2 (t2 _ (by simp) e2).1⟩,
    fun l h => by simpa using inv_mem (t0 l h), fun l => ⟨_, t1 l l.2, hCommuteImp _ _ (e1 l), hCommuteImp _ _ (e2 l), ?_⟩⟩, _, mapsTo_domain_of_mem_arithmetic (inv_mem r1) hx,
    (t2 _ (by simp) e1).2, (t2 _ (by simp) e2).2, by rw [← reindexRat_mul, ← Units.val_mul]; congr 2; group⟩
  convert topGram l using 1
  refine (QuotientGroup.eq.2 ?_).symm
  convert s2 l using 1
  rw [map_mul, map_inv]; group
end PureShimura2.PadicLevelBounds.AdelicCongruence
