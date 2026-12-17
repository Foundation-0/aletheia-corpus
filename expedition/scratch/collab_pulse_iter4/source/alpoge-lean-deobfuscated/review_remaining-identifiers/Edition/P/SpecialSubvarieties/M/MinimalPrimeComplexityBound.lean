/- Reading edition
Shows that cutting a definable set by a minimal prime of its vanishing ideal keeps
complexity bounded by an Ackermann iterate. This yields the comparison bound for maximal
weakly special components.
-/

import P.SpecialSubvarieties.H.HBranchStatementInterfaces
import P.SpecialSubvarieties.M.MinimalPrimeComponentsAndSmallHeights
import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds

set_option autoImplicit false
namespace ShimuraComponentBounds.H.PeriodDomainPowers
open MvPolynomial PureShimuraBounds2 PureShimuraBounds2.AlgebraicHeight
open PureShimuraBounds2.K (hcLe3 le_affineLineGrading_of_le)

theorem intMatrixCastLinearMap {κ : Type} [Fintype κ] {R : ℕ} (b : 1 ≤ R) {q : Ideal (MvPolynomial κ ℂ)} (k : q = Ideal.span {f ∈ q | productCoeff R f}) :
    coeffBound2 R fun x : κ → ℂ => ∀ f ∈ q, eval x f = 0 := fun _ x _ x' u h => by
  obtain ⟨ι, j, e⟩ : ∃ ι : κ → FiniteCoords.ι ℂ (κ → ℂ), Function.Injective ι ∧ ∀ (a : κ → ℂ) f, ev a (rename ι f) = eval a f :=
    ⟨fun i => (i, ()), fun _ _ => congrArg Prod.fst, fun a f => eval_rename _ _ f⟩
  have : Ideal.span {f ∈ q | productCoeff R f} ≤ RingHom.ker (eval x') := Ideal.span_le.2 fun f ⟨i, p⟩ => by
    have : ev x (rename ι f) = ev x (C 0) ↔ ev x' (rename ι f) = ev x' (C 0) := u _ _ (boundedPoly_rename j p) (boundedPoly_C (bounded_zero3 b))
    rw [e, e, ev, ev, eval_C, eval_C] at this
    exact this.1 (h f i)
  exact fun f i => this (k.le i)
theorem complexInvariant_minPrime (defectIdeal : K.LatticeIndexBound) {κ : Type} [Fintype κ] {R : ℕ} {S T : (κ → ℂ) → Prop} (b : ScaleAtLeast65536 R) (c : Fintype.card κ ≤ R) (d : coeffBound2 R S) {q}
    (o : q ∈ (vanishingIdeal ℂ {x | S x}).minimalPrimes) (e : ∀ x, T x ↔ S x ∧ ∀ f ∈ q, eval x f = 0) : coeffBound2 (A 9 R) T := by
  have k := ((defectIdeal Unit κ R (fun p => S p.2) () b (Nat.zero_le _) c fun _ _ _ _ u => d _ _ _ _ (eqv_snd u)).2 q (.inr o)).2 (·.elim)
  have l := le_ack_iterate2 9 R
  generalize A 9 R = R' at k l ⊢
  exact fun _ x _ x' u h => (e x').2 ⟨d _ _ _ _ (K.P.eqv_of_le u l) ((e x).1 h).1, intMatrixCastLinearMap (le_trans (K.P.eq_zero_of_zsmul_eq_zero b) l) k _ _ _ _ u ((e x).1 h).2⟩
theorem composeLeft (n1 : Siegel2.F.hNPos4) (tensor2 : Siegel2.F.ModelDimensionFormula) (defectIdeal : K.LatticeIndexBound) : HolomorphicCoordinateHeightComparison := fun P κ _ X θ 𝒯 _ _ _ m b c y z d =>
  let ⟨_, o, e⟩ := exists_minimal_prime_cut_out n1 (tensor2 P κ X θ 𝒯 m).1 y z
  complexInvariant_minPrime defectIdeal b c d o e
theorem flagWeights_of_zilberPink_bound {ι : Type} [Fintype ι] {x : ι → ℂ} {R : ℕ} (b : ScaleAtLeast65536 R) (h : ZilberPink3.RelationInput x R R) (i) : flagWeightsSatisfy (A 9 R) (x i) := by
  obtain ⟨k, _, y, l, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  obtain ⟨n, n0, a, P, p0, p1, p2, hSmallSpec⟩ := small (x := y i) l ((Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (y j))
    (Finset.mem_univ i)).trans (((div_le_iff₀ p).1 t).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) R.cast_nonneg)))
  have g : ScaleAtLeast65536 (A 8 R) := b.trans (le_ack_iterate2 8 R)
  have u : flagWeightsSatisfy (A 8 R) ((n : k) * y i) := ⟨P, p0, p1.trans (le_ack_iterate2 8 R), fun j => (p2 j).trans (Int.ofNat_le.2 (le_affineLineGrading_of_le (hcLe3 b) _ 8)), hSmallSpec⟩
  have v : flagWeightsSatisfy (A 8 R) ((n : ℤ) : k) := of_int_cast_abs_le ((Nat.abs_cast n).trans_le (Int.ofNat_le.2 (a.trans (le_affineLineGrading_of_le (hcLe3 b) _ 8)))) (le_trans (by decide) g)
  have w := alg_bound_mono (bounded_mul6 (bounded_inv v) u (le_trans (by decide) g)) ((iterate_le_A_one_of_large g).trans_eq (A_comp_eq_add 1 8 R))
  rw [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0)] at w
  exact e i ▸ K.P.height_bound_map (algebraMap k ℂ) w

end ShimuraComponentBounds.H.PeriodDomainPowers
