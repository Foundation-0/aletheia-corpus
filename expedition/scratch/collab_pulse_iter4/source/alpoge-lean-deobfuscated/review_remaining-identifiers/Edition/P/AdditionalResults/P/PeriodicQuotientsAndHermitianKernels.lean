/- Reading edition
P.M13208 · A positive definite Hermitian form with integral imaginary part on the period lattice

Let u : ℂᵍ → B(ℂ) be a normalized exponential for an abelian variety B (P.M17225): a surjective
homomorphism along which regular functions become holomorphic, together with functions t₁, …, t_g
near the origin of B whose pullbacks have the identity as derivative at 0. Assume that the kernel Λ
of u is a full lattice. The last theorem (source lines 164–190) gives a positive definite Hermitian
matrix H such that Im H(l, l') is an integer for all l, l' in Λ. Here H(z, w) = w* H z.

1. Pullbacks are local quotients (lines 19–67). Let τ = t_k ∘ u, defined on the open set A of
   points that u sends into the domain U of the t_k. Near any x, also outside A, there are
   holomorphic b and p such that every point with b ≠ 0 lies in A and satisfies p = b τ. They come
   from t_k = p₀/sⁿ on a basic open D(s) ⊆ U in an affine chart around u(x). Pull back p₀s and
   sⁿ⁺¹ so that b ≠ 0 forces s ≠ 0 even when n = 0. The identity theorem and surjectivity of u
   imply that every nonempty Zariski open set has dense preimage in ℂᵍ (lines 19–41). Thus b
   cannot vanish identically on a neighbourhood.

2. Smallest denominators (lines 71–130). Let τ be holomorphic on A and Λ-periodic, with such local
   quotients. P.M84988 gives near every point a holomorphic pair (q, p') with p' = τ q on A that
   is not identically zero near any point. If (a₀, a₁) is holomorphic on a smaller open set and
   a₁ = τ a₀ holds at its points in A, then (a₀, a₁) = c (q, p') with c holomorphic there. Hence two
   such pairs differ by a holomorphic factor on their common domain. Translates by Λ have the same
   property because A and τ are periodic. So these pairs form a local theta system for Λ with two
   components.

3. A form for each τ (lines 132–162). Since Λ is a full lattice, P.M80173 gives a Hermitian matrix
   H and a normalized theta function (ϑ₀, ϑ₁) with ϑ₁ = τ ϑ₀ on A. It is not identically zero. So
   by P.M09232 H is positive semidefinite, Im H is integral on Λ, and translation by v with
   H v = 0 does not change ϑ₀ and ϑ₁. If such a v lies in A, then τ(v) = τ(0). Here 0 in A is
   used, and the points near 0 where (ϑ₀, ϑ₁) ≠ 0.

4. The sum (lines 164–190). Let H be the sum of the forms H_k for t₁, …, t_g. It is positive
   semidefinite and Im H is integral on Λ. Suppose v* H v = 0. All the terms are nonnegative, so
   H_k v = 0 for every k. Then every t_k ∘ u is constant on the points ζ v with ζ near 0. But the
   derivative of these g functions at 0 in the direction v is v itself, so v = 0.
-/

import P.AdditionalResults.R.ReducedSchemeMorphismGluing
import P.AdditionalResults.G.GluingNormalizedThetaRepresentatives
import P.AdditionalResults.L.LocalMinimalHolomorphicDenominator

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Torsion5 Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
open Hypotheses Torsion5.EndoMap
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : Hypotheses.IsNormalizedExponential (σ := i) t u)
include hu

theorem frequently_point_mem_nonempty_open {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).schemeHom ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).schemeHom ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).schemeHom ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, huInChart, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).schemeHom default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.holomorphic W 0).1 x (top_le_preimage_iff_default_mem.2 huInChart)
    obtain ⟨y, hyInChartBall, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v hWitness c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, top_le_preimage_iff_default_mem.1 c⟩ (top_le_preimage_iff_default_mem.1 (hε hWitness))
    refine (preimage_basic_open_iff_ev_ne_zero (hε hWitness) s).1 (top_le_preimage_iff_default_mem.2 s2) ((CompactHolomorphicControl.analyticOnNhd_of_differentiableOn Metric.isOpen_ball
      ((hu.holomorphic W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hyInChartBall ?_ hWitness)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds hyInChartBall] with w a b
    exact by_contra fun e => a fun q hq => s1 ((preimage_basic_open_iff_ev_ne_zero (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := alg_closed_points_very_dense i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (top_le_preimage_iff_default_mem.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem exists_local_section_fraction (k : Fin g) (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ),
    IsOpen V ∧ x ∈ V ∧ DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧
    (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).schemeHom ⁻¹ᵁ U ∧ p z = b z * Hypotheses.ev (u z).schemeHom U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, huInChart, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).schemeHom default) trivial
  obtain ⟨q, hqInChart, hqInU⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, huInChart⟩ ⟨_, top_le_preimage_iff_default_mem.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, hqInU⟩ hqInChart
  have := hW.isLocalization_basicOpen s
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj s (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.holomorphic W 0).1
  refine ⟨_, fun z => Hypotheses.ev (u z).schemeHom W s ^ (n + 1), fun z => Hypotheses.ev (u z).schemeHom W p *
    Hypotheses.ev (u z).schemeHom W s, o, top_le_preimage_iff_default_mem.2 huInChart, (hu.holomorphic W s).2.pow _,
    (hu.holomorphic W _).2.mul (hu.holomorphic W s).2, fun z hz =>
      (frequently_point_mem_nonempty_open hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((preimage_basic_open_iff_ev_ne_zero (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (preimage_basic_open_iff_ev_ne_zero hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), ?_⟩
  have := congrArg (evalHom3 _ h1) hp
  rw [map_mul, map_pow, ← ev_eq_eval_hom, ← ev_eq_eval_hom, ← ev_eq_eval_hom, ev_restrict s1 h1] at this
  erw [ev_restrict (B.X.left.basicOpen_le s) h1, ev_restrict (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this]
  ring

end

def IsMinimalHolomorphicPair (A : Set (Fin g → ℂ)) (τ : (Fin g → ℂ) → ℂ) (W : Set (Fin g → ℂ))
    (q : (Fin g → ℂ) → Fin 2 → ℂ) : Prop :=
  IsOpen W ∧ DifferentiableOn ℂ q W ∧ (∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0) ∧
    (∀ z ∈ W, z ∈ A → q z 1 = τ z * q z 0) ∧ ∀ W₂ ⊆ W, IsOpen W₂ →
      ∀ a : (Fin g → ℂ) → Fin 2 → ℂ, DifferentiableOn ℂ a W₂ →
        (∀ z ∈ W₂, z ∈ A → a z 1 = τ z * a z 0) →
          ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z • q z

theorem eq_on_of_eq_where_ne_zero {W : Set (Fin g → ℂ)} (hW : IsOpen W) {F G b : (Fin g → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F W) (hG : DifferentiableOn ℂ G W) (hb : ∀ z ∈ W, ∃ᶠ y in 𝓝 z, b y ≠ 0)
    (h : ∀ z ∈ W, b z ≠ 0 → F z = G z) : ∀ z ∈ W, F z = G z := fun z hz =>
  tendsto_nhds_unique_of_frequently_eq (hF.continuousOn.continuousAt (hW.mem_nhds hz))
    (hG.continuousOn.continuousAt (hW.mem_nhds hz))
    (((hb z hz).and_eventually (hW.mem_nhds hz)).mono fun y hy => h y hy.2 hy.1)

theorem local_theta_system_of_fractions {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) → ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (hp : ∀ l ∈ Λ, ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z)
    (hl : ∀ x, ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ), IsOpen V ∧ x ∈ V ∧
      DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
      ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z * τ z) : IsLocalThetaSystem Λ (IsMinimalHolomorphicPair A τ) := by
  refine ⟨fun x => ?_, fun W q h => ⟨h.1, h.2.1, h.2.2.1⟩, fun W q W' q' h h' =>
    h.2.2.2.2 _ Set.inter_subset_left (h.1.inter h'.1) q' (h'.2.1.mono Set.inter_subset_right)
      fun z hz => h'.2.2.2.1 z hz.2, fun l hl W q ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  · obtain ⟨V, b, p, v1, v2, hbHolomorphic, p1, hbFrequentlyNonzero, hRest⟩ := hl x
    obtain ⟨W, q, p', hOpenW, hxInW, hWSubsetV, hqHolomorphic, hpPrimeHolomorphic, hCrossProduct, hMinimalDenominator⟩ := exists_local_minimal_denominator v1 v2 p1 hbHolomorphic (hbFrequentlyNonzero x v2)
    have key : ∀ z ∈ W, b z ≠ 0 → p' z = τ z * q z := fun z hz h =>
      mul_right_cancel₀ h (by rw [← hCrossProduct z hz, (hRest z (hWSubsetV hz) h).2]; ring)
    obtain ⟨c₀, -, c2⟩ := hMinimalDenominator W subset_rfl hOpenW b p (hbHolomorphic.mono hWSubsetV) (p1.mono hWSubsetV) fun _ _ => rfl
    refine ⟨W, fun z => ![q z, p' z], hxInW, hOpenW, differentiableOn_pi.2 fun i => by
      fin_cases i; exacts [hqHolomorphic, hpPrimeHolomorphic], fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · refine ((hbFrequentlyNonzero z (hWSubsetV hz)).and_eventually (hOpenW.mem_nhds hz)).mono fun y hy e => hy.1 ?_
      rw [c2 y hy.2, show q y = 0 from congrFun e 0, mul_zero]
    · exact eq_on_of_eq_where_ne_zero (hOpenW.inter hA) (hpPrimeHolomorphic.mono Set.inter_subset_left) ((hτ.mono Set.inter_subset_right).mul
        (hqHolomorphic.mono Set.inter_subset_left)) (fun z hz => hbFrequentlyNonzero z (hWSubsetV hz.1)) (fun z hz => key z hz.1) z
        ⟨hz, hz'⟩
    · have a0 := differentiableOn_pi.1 a1
      have s' := s.trans hWSubsetV
      obtain ⟨c, c1, c2⟩ := hMinimalDenominator W₂ s o (a · 0) (a · 1) (a0 0) (a0 1)
        (eq_on_of_eq_where_ne_zero o ((p1.mono s').mul (a0 0)) ((a0 1).mul (hbHolomorphic.mono s')) (fun z hz => hbFrequentlyNonzero z (s' hz))
          fun z hz h => by
            rw [a2 z hz (hRest z (s' hz) h).1, (hRest z (s' hz) h).2]
            ring)
      refine ⟨c, c1, fun z hz => funext fun i => ?_⟩
      fin_cases i
      · exact c2 z hz
      · exact eq_on_of_eq_where_ne_zero o (a0 1) (c1.mul (hpPrimeHolomorphic.mono s)) (fun z hz => hbFrequentlyNonzero z (s' hz)) (fun z hz h => by
          rw [a2 z hz (hRest z (s' hz) h).1, Pi.mul_apply, key z (s hz) h, c2 z hz]
          ring) z hz
  · have d : ∀ l : Fin g → ℂ, Differentiable ℂ (· + l) := fun l => by fun_prop
    refine ⟨h1.preimage (d l).continuous, h2.comp (d l).differentiableOn fun _ h => h,
      fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · have := h3 _ hz
      rwa [← map_add_right_nhds, frequently_map] at this
    · exact (h4 (z + l) hz ((hp l hl z).1.2 hz')).trans (by rw [(hp l hl z).2])
    · obtain ⟨c, c1, c2⟩ := h5 ((· + -l) ⁻¹' W₂) (fun z hz => by simpa using s hz)
        (o.preimage (d _).continuous) (fun z => a (z + -l))
        (a1.comp (d _).differentiableOn fun _ h => h) fun z hz hz' => by
          rw [a2 _ hz ((hp _ (neg_mem hl) z).1.2 hz'), (hp _ (neg_mem hl) z).2]
      exact ⟨fun z => c (z + l), c1.comp (d l).differentiableOn fun z hz => by simpa using hz,
        fun z hz => by simpa using c2 (z + l) (by simpa using hz)⟩

theorem exists_hermitian_kernel_const {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) → ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (h₀ : 0 ∈ A) (h : IsLocalThetaSystem Λ (IsMinimalHolomorphicPair A τ)) (k : IsFullLattice2 Λ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosSemidef ∧
      (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (hermitianForm H l l').im = n) ∧ ∀ v ∈ A, H *ᵥ v = 0 → τ v = τ 0 := by
  obtain ⟨H, ϑ, h1, h2⟩ := h.doubleLowerThreshold k
  have e : ∀ z ∈ A, ϑ z 1 = τ z * ϑ z 0 := fun z hz => by
    obtain ⟨W, q, w, r⟩ := h.ex z
    obtain ⟨c, -, hc⟩ := h2 W q r z w
    simp only [hc, Pi.smul_apply, smul_eq_mul, r.2.2.2.1 z w hz]
    ring
  have f : ∃ᶠ y in 𝓝 0, ϑ y ≠ 0 := by
    obtain ⟨W, q, w, r⟩ := h.ex 0
    refine ((r.2.2.1 0 w).and_eventually (r.1.mem_nhds w)).mono fun y hy => ?_
    obtain ⟨c, c0, hc⟩ := h2 W q r y hy.2
    rw [hc]
    exact smul_ne_zero c0 hy.1
  obtain ⟨p1, p2, hSpec⟩ := h1.scaled_adjoint_product_nonneg k fun c => by simp [c] at f
  refine ⟨H, p1, p2, fun v hWitness h0 => ?_⟩
  have c : ContinuousAt (· + v) (0 : Fin g → ℂ) := by fun_prop
  have m : A ∈ 𝓝 (0 + v) := hA.mem_nhds (by rwa [zero_add])
  have := tendsto_nhds_unique_of_frequently_eq
    (ContinuousAt.comp (f := (· + v)) (hτ.continuousOn.continuousAt m) c)
    (hτ.continuousOn.continuousAt (hA.mem_nhds h₀))
    (((f.and_eventually (hA.mem_nhds h₀)).and_eventually (c m)).mono fun y ⟨⟨hThetaNe, y2⟩, hY3⟩ => by
      have a := e _ hY3
      rw [hSpec v h0, e y y2] at a
      refine (mul_right_cancel₀ (fun z => hThetaNe (funext fun i => ?_)) a).symm
      fin_cases i
      · exact z
      · exact (e y y2).trans (by rw [z, mul_zero]; rfl))
  simpa using this

theorem exists_posDef_integral_on_kernel {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : Hypotheses.IsNormalizedExponential (σ := i) t u) (k : IsFullLattice2 u.ker) : ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧
      ∀ l ∈ u.ker, ∀ l' ∈ u.ker, ∃ n : ℤ, (hermitianForm H l l').im = n := by
  classical
  have o := (hu.holomorphic U 0).1
  choose H h1 h2 h3 using fun a : Fin g => exists_hermitian_kernel_const o (hu.holomorphic U (t a)).2 hu.mem
    (local_theta_system_of_fractions (Λ := u.ker) o (hu.holomorphic U (t a)).2 (fun l hl z => by
      have : u (z + l) = u z := by rw [map_add, show u l = 0 from hl, add_zero]
      simp only [Set.mem_ofPred_eq, this, and_self]) (exists_local_section_fraction hu a)) k
  have hPSD : (∑ a, H a).PosSemidef := posSemidef_sum _ fun a _ => h1 a
  refine ⟨∑ a, H a, posDef_iff_dotProduct_mulVec.2 ⟨hPSD.isHermitian, fun v hWitness =>
    (hPSD.dotProduct_mulVec_nonneg v).lt_of_ne' fun c => hWitness ?_⟩, fun l hl l' hl' => ?_⟩
  · rw [sum_mulVec, dotProduct_sum, Finset.sum_eq_zero_iff_of_nonneg
      fun a _ => (h1 a).dotProduct_mulVec_nonneg v] at c
    have d : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have d1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.deriv d (zero_smul _ _).symm
    have m : ∀ᶠ s : ℂ in 𝓝 0, s • v ∈ {z | ⊤ ≤ (u z).schemeHom ⁻¹ᵁ U} :=
      d.continuousAt (o.mem_nhds (by rw [zero_smul]; exact hu.mem))
    exact d1.unique ((hasDerivAt_const (0 : ℂ) fun a => Hypotheses.ev (u 0).schemeHom U (t a)).congr_of_eventuallyEq
      (m.mono fun s hs => funext fun a => h3 a _ hs (by
        rw [mulVec_smul, (h1 a).dotProduct_mulVec_zero_iff.1 (c a (Finset.mem_univ a)),
          smul_zero])))
  · choose n hn using fun a => h2 a l hl l' hl'
    refine ⟨∑ a, n a, ?_⟩
    simp only [hermitianForm] at hn ⊢
    rw [sum_mulVec, dotProduct_sum, Complex.im_sum]
    simp [hn]

end ThetaArithmetic.T
