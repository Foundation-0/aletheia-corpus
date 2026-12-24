/- Reading edition
P.M15890 · Which algebraic relation holds between a theta ratio and coordinates on a torus?

Let B be an abelian variety with a normalized exponential u : ℂ^g → B(ℂ), a surjective homomorphism,
attached to functions t_1, …, t_g on an open subset U of B. Let the full lattice Λ be contained in
the kernel of u. Let y = (y₀, y₁) be entire, with y(z + l) = c(z) y(z) for each l ∈ Λ and some
continuous c depending on l. Then there is a polynomial Q ≠ 0 in g + 1 variables with
  Q(t_1(u(z)), …, t_g(u(z)), y₁(z)/y₀(z)) = 0  whenever u(z) ∈ U and y₀(z) ≠ 0
(`normalized_exponential_section_data`, source lines 72–92). The proof applies P.M76826 to
A = u⁻¹(U) and τ = (t_k ∘ u).

· D is the closure of the fundamental parallelotope for a ℤ-basis of Λ. It is compact, and
  subtracting the integer parts of the coordinates moves every point into it (80–88).
· A and τ are invariant under Λ because u(z + l) = u(z) (89–92).
· Local fractions (42–68). Near x take an affine open W that contains u(x), and a basic open subset
  D(s) ⊆ W ∩ U that is not empty. On D(s) each t_k is p_k/s^(n_k) with a section p_k on W. With
  n = Σ n_k the functions
    b = s(u(z))^(n+1)  and  p_k(u(z)) s(u(z))^(n+1−n_k)
  are holomorphic on u⁻¹(W), and the second is b t_k(u(z)) where b ≠ 0. The extra 1 in the exponent
  makes sure that b ≠ 0 implies s(u(z)) ≠ 0, also when all n_k are 0.
· b is not identically zero near any point (18–40). More generally, if O is a nonempty Zariski
  open subset of B, then u⁻¹(O) meets every nonempty open subset of ℂ^g. The set of points near
  which u avoids O is open, and by the identity theorem on balls it is closed. If it were not empty,
  it would be all of ℂ^g. But u is surjective and O contains a complex point.

P.M80050 applies the result to ratios of theta coordinates.
-/

import P.AdditionalResults.R.ReducedSchemeMorphismGluing
import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition
import P.AdditionalResults.A.AlgebraicDependenceOfQuasiPeriodicMaps

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Torsion5 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
open Filter Topology Hypotheses Torsion5.EndoMap
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : Hypotheses.IsNormalizedExponential (σ := i) t u)
include hu

theorem frequently_preimage_nonempty_open {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).schemeHom ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).schemeHom ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).schemeHom ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, hMem115, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).schemeHom default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.holomorphic W 0).1 x (top_le_preimage_iff_default_mem.2 hMem115)
    obtain ⟨y, hYMem, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v hVBall c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, top_le_preimage_iff_default_mem.1 c⟩ (top_le_preimage_iff_default_mem.1 (hε hVBall))
    refine (preimage_basic_open_iff_ev_ne_zero (hε hVBall) s).1 (top_le_preimage_iff_default_mem.2 s2) ((CompactHolomorphicControl.analyticOnNhd_of_differentiableOn Metric.isOpen_ball
      ((hu.holomorphic W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hYMem ?_ hVBall)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds hYMem] with w a b
    exact by_contra fun e => a fun q hq => s1 ((preimage_basic_open_iff_ev_ne_zero (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := alg_closed_points_very_dense i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (top_le_preimage_iff_default_mem.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem exists_local_common_denominator (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b : (Fin g → ℂ) → ℂ)
    (p : (Fin g → ℂ) → Fin g → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).schemeHom ⁻¹ᵁ U ∧ p z = b z • fun k => Hypotheses.ev (u z).schemeHom U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, hMem115, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).schemeHom default) trivial
  obtain ⟨q, hQW, hQU⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, hMem115⟩ ⟨_, top_le_preimage_iff_default_mem.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, hQU⟩ hQW
  have := hW.isLocalization_basicOpen s
  choose n p hp using fun k => IsLocalization.Away.surj s
    (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.holomorphic W 0).1
  refine ⟨_, fun z => Hypotheses.ev (u z).schemeHom W s ^ (∑ k, n k + 1), fun z k => Hypotheses.ev (u z).schemeHom W (p k) *
    Hypotheses.ev (u z).schemeHom W s ^ (∑ k, n k + 1 - n k), o, top_le_preimage_iff_default_mem.2 hMem115, (hu.holomorphic W s).2.pow _,
    differentiableOn_pi.2 fun k => (hu.holomorphic W _).2.mul ((hu.holomorphic W s).2.pow _), fun z hz =>
      (frequently_preimage_nonempty_open hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((preimage_basic_open_iff_ev_ne_zero (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (preimage_basic_open_iff_ev_ne_zero hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), funext fun k => ?_⟩
  have := congrArg (evalHom3 _ h1) (hp k)
  rw [map_mul, map_pow, ← ev_eq_eval_hom, ← ev_eq_eval_hom, ← ev_eq_eval_hom, ev_restrict s1 h1] at this
  erw [ev_restrict (B.X.left.basicOpen_le s) h1, ev_restrict (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this, mul_assoc, ← pow_add, Nat.add_sub_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans (Nat.le_succ _)), mul_comm]
  rfl

end

theorem normalized_exponential_section_data {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : Hypotheses.IsNormalizedExponential (σ := i) t u) (k : IsFullLattice2 Λ) (h₁ : Λ ≤ u.ker) {y : (Fin g → ℂ) → Fin 2 → ℂ}
    (hy : Differentiable ℂ y) (h₂ : ∀ l ∈ Λ, ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
      ∀ z, y (z + l) = c z • y z) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧ ∀ z,
      ⊤ ≤ (u z).schemeHom ⁻¹ᵁ U → y z 0 ≠ 0 → MvPolynomial.eval
        (fun o => o.elim (y z 1 / y z 0) fun i => Hypotheses.ev (u z).schemeHom U (t i)) Q = 0 := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  let b := Module.Free.chooseBasis ℤ Λ.toIntSubmodule
  refine AlgebraicDependence.QuasiPeriodicData.exists_algebraic_relation2 (A := {z | ⊤ ≤ (u z).schemeHom ⁻¹ᵁ U})
    (D := closure (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _))) (Λ := Λ)
    (τ := fun z k => Hypotheses.ev (u z).schemeHom U (t k))
    ⟨(hu.holomorphic U 0).1, (ZSpan.fundamentalDomain_isBounded _).isCompact_closure,
      differentiableOn_pi.2 fun k => (hu.holomorphic U _).2, hy, fun z => ?_, fun l hl => ?_, exists_local_common_denominator hu⟩
    (by simp)
  · refine ⟨_, ?_, subset_closure (ZSpan.fract_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) z)⟩
    exact (b.ofZLatticeBasis_span ℝ).le (ZSpan.floor (b.ofZLatticeBasis ℝ _) z).2
  · obtain ⟨c, c1, c2⟩ := h₂ l hl
    refine ⟨c, c1, fun z => ?_⟩
    have e : u (z + l) = u z := by rw [map_add, h₁ hl, add_zero]
    exact ⟨by simp only [Set.mem_ofPred_eq, e], by simp only [e], c2 z⟩

end ThetaArithmetic.T
