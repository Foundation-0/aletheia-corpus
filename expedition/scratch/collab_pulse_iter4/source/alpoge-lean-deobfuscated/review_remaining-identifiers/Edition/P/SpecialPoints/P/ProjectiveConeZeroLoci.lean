/- Reading edition
Studies zero loci of polynomials on scaled projective coordinates, proving Galois-style
monotonicity, primality criteria, and definability with bounded complexity of maximal
invariant components.
-/

import P.SpecialPoints.O.OptimalityUnderFiniteIndexDescent
import P.SpecialPoints.B.BoundedEquationsForPeriodModels
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.V.VanishingIdealGeneratorBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Q.H
open MvPolynomial PureShimuraBounds2.K PureShimuraBounds2.termModel PureShimuraBounds2.B.LayeredIndex Set Pointwise
variable {B : Type} {r N : ℕ} (X : Set B) (φ : B → Fin r → ℂ)
def scaledOrbitSet (𝒢 : Set (MvPolynomial (Fin r) ℂ)) : Set B := {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0}
def natSmulCancels (W : Set B) : Set (Fin r → ℂ) := {x | ∃ y ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • φ y}
abbrev imageVanishingIdeal (W : Set B) := vanishingIdeal ℂ (natSmulCancels φ W)
variable {X φ} {W Z : Set B} {𝒢 𝒢' : Set (MvPolynomial (Fin r) ℂ)} {P f g : MvPolynomial (Fin r) ℂ} {x x' : Fin r → ℂ}
  {p : Ideal (MvPolynomial (Fin r) ℂ)}
theorem mem_coneIdeal_iff : P ∈ imageVanishingIdeal φ W ↔ ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0 :=
  ⟨fun h y u s s0 => h _ ⟨y, u, s, s0, rfl⟩, fun h _ ⟨y, u, s, s0, e⟩ => (congrArg (eval · P) e).trans (h y u s s0)⟩
theorem coneIdeal_antitone (h : W ⊆ Z) : imageVanishingIdeal φ Z ≤ imageVanishingIdeal φ W := fun _ a => mem_coneIdeal_iff.2 fun y u => mem_coneIdeal_iff.1 a y (h u)
theorem zeroLocus_antitone (h : 𝒢 ⊆ 𝒢') : scaledOrbitSet X φ 𝒢' ⊆ scaledOrbitSet X φ 𝒢 := fun _ a => ⟨a.1, fun P b => a.2 P (h b)⟩
theorem subset_zeroLocus_of_le (x : W ⊆ X) (h : p ≤ imageVanishingIdeal φ W) : W ⊆ scaledOrbitSet X φ p := fun y u => ⟨x u, fun _ a => mem_coneIdeal_iff.1 (h a) y u⟩
theorem zero_locus_subset_of_vanishing_ideal_le (h : imageVanishingIdeal φ (scaledOrbitSet X φ 𝒢) ≤ p) : scaledOrbitSet X φ p ⊆ scaledOrbitSet X φ 𝒢 := zeroLocus_antitone fun P a => h (mem_coneIdeal_iff.2 fun _ u => u.2 P a)
theorem zeroLocus_subset_of_span (h : p = Ideal.span 𝒢) : scaledOrbitSet X φ 𝒢 ⊆ scaledOrbitSet X φ p := subset_zeroLocus_of_le (sep_subset _ _) (h.le.trans (Ideal.span_le.2 fun P a =>
  mem_coneIdeal_iff.2 fun _ u => u.2 P a))
theorem prob (n : W.Nonempty) (x : W ⊆ X) (h : ∀ f g, W ⊆ scaledOrbitSet X φ {f} ∪ scaledOrbitSet X φ {g} → W ⊆ scaledOrbitSet X φ {f} ∨ W ⊆ scaledOrbitSet X φ {g}) : (imageVanishingIdeal φ W).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun a => n.elim fun y u => by simpa using mem_coneIdeal_iff.1 a y u 1 one_ne_zero, fun {f g} a =>
    (h f g fun y u => ?_).imp (fun l => mem_coneIdeal_iff.2 fun y u => (l u).2 f rfl) fun l => mem_coneIdeal_iff.2 fun y u => (l u).2 g rfl⟩
  have k : ∀ (P : MvPolynomial (Fin r) ℂ) s, (aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) P).eval s = eval (s • φ y) P := fun P s => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => rw [map_add, Polynomial.eval_add, a, b, map_add]
    | mul_X p i a => rw [map_mul, Polynomial.eval_mul, a, map_mul, aeval_X, eval_X, Polynomial.eval_C_mul, Polynomial.eval_X, mul_comm _ s]; rfl
  have z : ∀ f, aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) f = 0 → y ∈ scaledOrbitSet X φ {f} := fun f e =>
    ⟨x u, fun P a s _ => by rw [← k, a, e, Polynomial.eval_zero]⟩
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (Polynomial.funext fun s => (k _ s).trans
    ((eval_zero_of_nonzero_scalings (mem_coneIdeal_iff.1 a y u) s).trans Polynomial.eval_zero.symm)))).imp (z f) (z g)
theorem eval_eq_zero_iff_of_equiv (l : 1 ≤ N) (e : Eqv complexEquality N () x () x') (h : productCoeff N P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : Fin r → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (Fin r × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (productCoeff_rename2 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => AlgebraicHeight.bounded_zero3 l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem definable_zeroLocus2 (l : 1 ≤ N) (d : coeffBound2 N (· ∈ natSmulCancels φ X)) (h : ∀ P ∈ 𝒢, productCoeff N P) : coeffBound2 N (· ∈ natSmulCancels φ (scaledOrbitSet X φ 𝒢)) := by
  rintro _ _ _ x' e ⟨y, u, s, s0, rfl⟩
  obtain ⟨y', u', s', s1, rfl⟩ := d _ _ _ _ e ⟨y, u.1, s, s0, rfl⟩
  refine ⟨y', ⟨u', fun P a t t0 => ?_⟩, s', s1, rfl⟩
  have := (joinedRays P (s' • φ y')).2 (fun n k => (eval_eq_zero_iff_of_equiv l e ⟨(homogeneousComponent_isHomogeneous n P).totalDegree_le.trans (k.trans (h P a).1),
    fun m => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [(h P a).2 m, AlgebraicHeight.bounded_zero3 l]⟩).1 ((joinedRays P (s • φ y)).1 (fun t t0 => by
        rw [smul_smul]; exact u.2 P a _ (mul_ne_zero t0 s0)) n k)) _ (div_ne_zero t0 s1)
  rwa [smul_smul, div_mul_cancel₀ _ s1] at this
theorem complex_dimension_pi_eq_card (σ : Type) [Fintype σ] : lexKey ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem exists_finite_homogeneous_generators (b : ScaleAtLeast65536 N) (c : r ≤ N) (d : coeffBound2 N (· ∈ natSmulCancels φ W)) (h : p ∈ insert (imageVanishingIdeal φ W) (imageVanishingIdeal φ W).minimalPrimes) :
    p = Ideal.span {f ∈ p | productCoeff (A 11 N) f} := by
  have : levelPowerOperator (hcLe3 b) (lexKey ℂ (Fin r → ℂ)) 0 := ⟨((complex_dimension_pi_eq_card _).trans (Fintype.card_fin r)).trans_le c⟩
  have := ((everyAtom.defectIdeal Unit (Fin r) (A 2 N) (fun a => a.2 ∈ natSmulCancels φ W) () (Setup6.hundred_le_lam b) (le_affineLineGrading_of_le (hcLe3 b) _ 2) ((Fintype.card_fin r).le.trans (Setup6.standardProductBasis c))
    (IsBoundedDefinable.up (j := 2) ((IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) d).comp (Unit × (Fin r → ℂ)) Prod.snd _)).h).2 p h).2 (·.elim)
  rwa [Setup6.A_comp_eq_add] at this
variable {C : Set B → Prop} (cl : ∀ 𝒢, C (scaledOrbitSet X φ 𝒢)) (matrixCentralizer : ∀ V, C V → ∃ 𝒢, V = scaledOrbitSet X φ 𝒢)
include cl matrixCentralizer
theorem zero_locus_of_minimal_prime (x : Z ⊆ X) (m : p ∈ (imageVanishingIdeal φ Z).minimalPrimes) (n : (scaledOrbitSet X φ p).Nonempty) : ShiftedBaseIndex C (scaledOrbitSet X φ p) := by
  classical
  refine ⟨cl _, n, fun U V a b l => by_contra fun k => ?_⟩
  obtain ⟨𝒜, rfl⟩ := matrixCentralizer U a
  obtain ⟨ℬ, rfl⟩ := matrixCentralizer V b
  obtain ⟨f, f1, f2⟩ := not_subset.1 fun h => k (.inl (zeroLocus_antitone h))
  obtain ⟨g, g1, g2⟩ := not_subset.1 fun h => k (.inr (zeroLocus_antitone h))
  obtain ⟨T, t⟩ : ∃ T : Finset (Ideal _), ∀ q, q ∈ T ↔ q ≠ p ∧ q ∈ (imageVanishingIdeal φ Z).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing _ (imageVanishingIdeal φ Z)).toFinset.erase p, fun q => by rw [Finset.mem_erase, Finite.mem_toFinset]⟩
  have : Ideal.span {f * g} ⊓ T.inf id ≤ p := le_trans (fun u h => mem_coneIdeal_iff.2 fun y o => by
    have o' := singleton_subset_iff.2 o
    have := prob (φ := φ) (singleton_nonempty y) (o'.trans x) fun _ _ => by simp only [singleton_subset_iff]; exact id
    obtain ⟨q, cartanForm_map_one, complement_mul_add⟩ := Ideal.exists_minimalPrimes_le (coneIdeal_antitone (φ := φ) o')
    rcases eq_or_ne q p with rfl | e
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h.1
      intro s s0
      rw [map_mul, map_mul]
      exact mul_eq_zero_of_right _ (mul_eq_zero.2 ((l (subset_zeroLocus_of_le (o'.trans x) complement_mul_add rfl)).imp (·.2 f f1 s s0) (·.2 g g1 s s0)))
    · exact mem_coneIdeal_iff.1 (complement_mul_add (Finset.inf_le (f := id) ((t q).2 ⟨e, cartanForm_map_one⟩) h.2)) y rfl) m.1.2
  rcases m.1.1.inf_le.1 this with h | h
  · exact (m.1.1.mem_or_mem ((Ideal.span_singleton_le_iff_mem _).1 h)).elim f2 g2
  · obtain ⟨q, cartanForm_map_one, complement_mul_add⟩ := m.1.1.inf_le'.1 h
    exact ((t q).1 cartanForm_map_one).1 (complement_mul_add.antisymm (m.2 ((t q).1 cartanForm_map_one).2.1 complement_mul_add))
theorem definable_maximal_component {G : Type} [Group G] [MulAction G B] {Λ : Subgroup G} {T j C' S S' K K'} (q : DescentData Λ T j C C' S S' K K') (b : ScaleAtLeast65536 N) (c : r ≤ N)
    (d : coeffBound2 N (· ∈ natSmulCancels φ X)) (h : ∀ P ∈ 𝒢, productCoeff N P) (i : hbMem Λ (scaledOrbitSet X φ 𝒢) ⊆ scaledOrbitSet X φ 𝒢) (w : Maximal (fun Y => ShiftedBaseIndex C' Y ∧ Y ⊆ scaledOrbitSet X φ 𝒢) W) :
    coeffBound2 (A 11 N) (· ∈ natSmulCancels φ W) := by
  obtain ⟨Y, a, rfl⟩ := q.composeLeft w.1.1
  rintro _ _ _ x' e ⟨_, ⟨γ, g, y, u, rfl⟩, s, s0, rfl⟩
  have o := q.irreducible_smul g a
  have l : γ • Y ⊆ scaledOrbitSet X φ 𝒢 := subset_gamma_orbit.trans ((gammaOrbit_smul g).le.trans w.1.2)
  have := prob (φ := φ) o.2.1 (l.trans (sep_subset _ _)) fun _ _ => o.2.2 _ _ (cl _) (cl _)
  obtain ⟨p, m, k⟩ := Ideal.exists_minimalPrimes_le (coneIdeal_antitone (φ := φ) l)
  have t := subset_zeroLocus_of_le (l.trans (sep_subset _ _)) k
  obtain ⟨y', u', z⟩ := definable_zeroLocus2 (𝒢 := {f ∈ p | productCoeff (A 11 N) f}) (Setup6.constantLift b (by decide)) (PureShimuraBounds2.F.predicate_bound_mono2 d (Setup6.standardProductBasis le_rfl)) (fun _ => And.right) _ _ _ _ e
    ⟨_, zeroLocus_antitone (fun _ => And.left) (t (smul_mem_smul_set u)), s, s0, rfl⟩
  exact ⟨y', w.2 ⟨q.sbo (zero_locus_of_minimal_prime cl matrixCentralizer (sep_subset _ _) m (o.2.1.mono t)), (gammaOrbit_mono (zero_locus_subset_of_vanishing_ideal_le m.1.2)).trans i⟩ ((gammaOrbit_smul g).ge.trans (gammaOrbit_mono t))
    (subset_gamma_orbit (zeroLocus_subset_of_span (exists_finite_homogeneous_generators b c (definable_zeroLocus2 (le_trans (by decide) b) d h) (.inr m)) u')), z⟩

end PureShimuraBounds2.Q.H
