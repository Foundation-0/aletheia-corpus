/- Reading edition
Builds unique p-adic lifts of ring maps through étale charts, constructs Frobenius lifts
with prescribed coordinates, and studies how exponential gauge transforms and derivations
act on local algebraic chart data.
-/

import P.PureShimura.W.WeightGapDivisibilityFiltration

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
open Matrix LatticeModel LatticeModel.TriBits
open PureShimura2.IsPrimrecBoundedIndex (FlatConnectionData withinBounds_zero transport_map connection_trans frobenius_congr_mod_p span_le_comap isChartPlace_span_p flat_connection_self EtaleIdentityChart eq_zero_of_mem_all_pow)
open Transfer4 (WeightedLieData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : SquareMatrix n A}
  {Z Z' : Vec2 n A}

variable {U V : degreeFactor2 p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
theorem exists_unique_adic_lift (el : liftingProperty) (hp : p.Prime) (U : degreeFactor2 p W m) {I : Ideal B} (c : IsAdicComplete I B) (u : (p : B) ∈ I) (w : W →+* B)
    (τ : Fin m → B) (y : U.S →+* B ⧸ I) (h1 : ∀ a, y (U.j a) = mk I (w a)) (h2 : ∀ i, y (U.t i) = mk I (τ i)) :
    ∃! y' : U.S →+* B, (∀ f, mk I (y' f) = y f) ∧ y'.comp U.j = w ∧ ∀ i, y' (U.t i) = τ i :=
  (existsUnique_congr fun _ => and_congr RingHom.ext_iff ⟨fun e => ⟨RingHom.ext fun a => by simpa using RingHom.congr_fun e (.C a),
    fun i => by simpa using RingHom.congr_fun e (.X i)⟩, fun e => MvPolynomial.ringHom_ext
      (fun a => by simpa using RingHom.congr_fun e.1 a) fun i => by simpa using e.2 i⟩).1 (el p _ _ B _ hp U.pad U.intervalProjection2 I c u
    (MvPolynomial.eval₂Hom w τ) y (MvPolynomial.ringHom_ext (by simpa using h1) (by simpa using h2)))
theorem etale_chart_of_lifting (el : liftingProperty) (w : IsPadicHenselRing p W) (U : degreeFactor2 p W m) : EtaleIdentityChart p U.t := fun B _ I c u x τ h => by
  obtain ⟨y, ⟨a, -, d⟩, un⟩ := exists_unique_adic_lift el w.1 U c u (x.comp U.j) τ ((mk I).comp x) (fun _ => rfl) fun i =>
    (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨y, ⟨fun f => Ideal.Quotient.eq.1 (a f), d⟩, fun y' e =>
    un y' ⟨fun f => Ideal.Quotient.eq.2 (e.1 f), uniqueLift u (exists_pth_power_mod_p w) fun f => e.1 _, e.2⟩⟩
theorem exists_frobenius_lift_coords (el : liftingProperty) (hp : p.Prime) (U : degreeFactor2 p W m) (ignoreExtra : Lift p σ) (τ : Fin m → U.S) (h : ∀ i, τ i - U.t i ^ p ∈ pIdeal p U.S) :
    ∃ φ : U.S →+* U.S, Lift p φ ∧ φ.comp U.j = U.j.comp σ ∧ ∀ i, φ (U.t i) = τ i := by
  obtain ⟨y, e⟩ : ∃ y : U.S →+* U.S ⧸ pIdeal p U.S, ∀ f, y f = mk _ (f ^ p) := ⟨⟨⟨⟨fun f => mk _ (f ^ p), by simp⟩, fun a b => by
    simp [mul_pow]⟩, by simp [hp.ne_zero], fun a b => by
      obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp a b
      show mk _ _ = mk _ _ + mk _ _
      rw [← map_add, Ideal.Quotient.eq, e, add_sub_cancel_left, mem_span_singleton]
      try simp only [mul_assoc]
      exact dvd_mul_right _ _⟩, fun _ => rfl⟩
  obtain ⟨φ, ⟨a, b⟩, -⟩ := exists_unique_adic_lift el hp U U.pad.2 (mem_span_singleton_self _) (U.j.comp σ) τ y (fun a => (e _).trans
    (Ideal.Quotient.eq.2 (by simpa using span_le_comap U.j (ignoreExtra a))).symm) fun i => (e _).trans (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨φ, fun f => Ideal.Quotient.eq.1 ((a f).trans (e f)), b⟩
theorem sum_dual_derivation_smul (dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0) (v : Fin m → Vec2 n R) (i) : ∑ j, a.d i (a.t j) • v j = v i := by
  simp [dt]
theorem ad_map_derivation (d : right2 A) (v : Vec2 n A) : ad H.L A (d ∘ v) = (ad H.L A v).map d := by
  ext; simp [ad_apply_eq_sum, mul_comm]
theorem compat_commutator {M : Type} [Ring M] {e a b s B C B' C' u v u' v' : M} (ha : a + e * B = B' * e) (hb : b + e * C = C' * e)
    (k1_2 : s + (b * B + e * u) = u' * e + B' * b) (k2 : s + (a * C + e * v) = v' * e + C' * a) (h : v - u = B * C - C * B) :
    (v' - u') * e = (B' * C' - C' * B') * e := by
  obtain rfl := eq_sub_of_add_eq ha
  obtain rfl := eq_sub_of_add_eq hb
  obtain rfl := eq_add_of_sub_eq h
  rw [sub_mul, ← sub_eq_iff_eq_add.2 k1_2, ← sub_eq_iff_eq_add.2 k2]; noncomm_ring
theorem exp_map_derivation (E : TaggedIndex H μ A) (z : ActiveKeysBounded H μ Λ Z) (d : right2 A) : (ex H Z).map d = ad H.L A (d ∘ Z) * ex H Z := by
  have z' : ActiveKeysBounded H μ Λ (d ∘ Z) := fun i e => z i fun c => e ((congrArg d c).trans (map_zero d))
  have c : ad H.L A Z * ad H.L A (d ∘ Z) = ad H.L A (d ∘ Z) * ad H.L A Z := by rw [← sub_eq_zero, ← L.ad_bracket_eq_commutator, E.exists_fourth_roots z z', L.ad_zero]
  have i : d (Ring.inverse 2) = 0 := by
    have := congrArg d E.eq_zero_of_zsmul_eq_zero
    rw [d.map_one_eq_zero, mul_two, map_add] at this
    rw [← one_mul (d _), ← E.eq_zero_of_zsmul_eq_zero, mul_assoc, two_mul, this, mul_zero]
  rw [ex, Matrix.map_add _ (map_add d), Matrix.map_add _ (map_add d), derivation_map_one, Matrix.map_smul _ _ fun a => by simp [i], sq,
    PureShimura2.IsPrimrecBoundedIndex.natSmulCancels.map_mul_leibniz, ← ad_map_derivation, c, ← two_smul A, smul_smul, E.eq_zero_of_zsmul_eq_zero, mul_add, mul_add, mul_smul_comm, E.degree_blockSum_ge z' z z, smul_zero, add_zero,
    zero_add, mul_one, one_smul]
theorem exp_mem_weight_group (E : TaggedIndex H μ A) (z : ActiveKeysBounded H μ ⊤ Z) : ex H Z ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ := by
  have o : ∀ i, ActiveKeysBounded H μ ⊤ (Pi.single i (Z i)) := fun i j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact z j (by rwa [Pi.single_eq_same] at e)
  have o' : ∀ i, ex H (Pi.single i (Z i)) ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring A) := fun i => by
    by_cases c : Z i = 0
    · rw [c, Pi.single_zero, TaggedIndex.ex_zero]; exact one_mem _
    rw [show Pi.single i (Z i) = Z i • (Pi.single i 1 : Vec2 n A) by rw [← Pi.single_smul, smul_eq_mul, mul_one], ex, L.ad_smul, smul_pow,
      smul_smul]
    exact FiniteGrowthAlgebra.SecondAuxIndex.rootElt_mem_G (FiniteGrowthAlgebra.SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero (ν := μ) (by rw [(z i c).1]; norm_num)) trivial trivial
  have : ∀ s : Finset (Fin n), ActiveKeysBounded H μ ⊤ (∑ i ∈ s, Pi.single i (Z i)) ∧ ex H (∑ i ∈ s, Pi.single i (Z i)) ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring A) :=
    fun s => Finset.sum_induction _ (fun v => ActiveKeysBounded H μ ⊤ v ∧ ex H v ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring A)) (fun _ _ a b =>
      ⟨IsIrreducibleClosed.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ (⊤ : FiniteGrowthAlgebra.AuxVar2 l)}) a.1 b.1, E.ex_add a.1 b.1 ▸ mul_mem a.2 b.2⟩)
      ⟨fun _ e => (e rfl).elim, TaggedIndex.ex_zero (H := H) (A := A) ▸ one_mem _⟩ fun i _ => ⟨o i, o' i⟩
  exact Finset.univ_sum_single Z ▸ (this _).2
theorem weight_lower_of_mul_regular (r : IsRegular (p : A)) (h : isWeightTriangular H μ (hCofWeight p H μ A * g)) : isWeightTriangular H μ g := fun i j q =>
  (r.pow _).1 (((diagonal_mul _ _ _ _).symm.trans (h i j q)).trans (mul_zero _).symm)
theorem isUnit_conj_of_weight_lower (E : TaggedIndex H μ A) (h : isLatticeAutomorphism H Λ g) (f : isWeightTriangular H μ g) : IsUnit (liftToGenericFiber H (-μ) g) :=
  nonsing_inv_nonsing_inv g (bounded_det2 h) ▸ E.neg2.isUnit_lift_inv_of_neg_det (nonsing_inv h) (by
    rw [neg_neg]; exact (isUnit_iff_isUnit_det _).1 (E.isUnit_lift_of_lowerTriangular (nonsing_inv h) (inv10 f (bounded_det2 h))))
theorem exists_iterated_contraction (E : TaggedIndex H μ A) (P : TorsionApproximation p A) (w : HasIndexFactorization p H μ ⊤ G) (f : isWeightTriangular H μ G) :
    ∃ Z u, ActiveKeysBounded H (-μ) ⊤ Z ∧ isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u ∧ Intertwining2 φ G (hCofWeight p H μ A * u) (ex H Z) := by
  obtain ⟨k, g, k1_2, k2, g1, g2, c⟩ := E.exists_triangular_factorization2 P φ w (by
    obtain ⟨g, h, rfl⟩ := w
    exact weightOneDet_shift_mul_eq_lift_det (p := p) (g := g) ▸ (isUnit_iff_isUnit_det _).1 (isUnit_conj_of_weight_lower E h (weight_lower_of_mul_regular P.1 f)))
  obtain ⟨Z, ⟨z, hOneLeZ2⟩, -⟩ := E.neg2.hundred_le_lam k1_2 (isUnit_conj_of_weight_lower E k1_2 k2)
  have hm := level2.2 ⟨bounded_mul4 k1_2 (E.neg2.exp_isLatticeAutomorphism z), isWeightTriangular_mul k2 (neg_neg μ ▸ (exp_lower_and_dvd_sub_one (c := 0) P z).1), hOneLeZ2⟩
  have e : k * ex H Z * ex H (-Z) = k := by rw [mul_assoc, mul_eq_one_comm.1 (E.neg2.ex_neg_mul_ex z), mul_one]
  generalize k * ex H Z = v at hm e
  rw [Intertwining2] at c
  refine ⟨_, _, activeKeysBounded_neg z, bounded_mul4 (nonsing_inv (map_ringHom2 hm φ)) (bounded_mul4 (level2.2 ⟨g1, weight_lower_of_mul_regular P.1 (weightLowerTriangular_of_mul_right k2 (bounded_det2 k1_2).isRegular (c ▸ isWeightTriangular_mul (isWeightTriangular_map k2 φ) f)),
    g2⟩) hm), ?_⟩
  rw [Intertwining2, ← mul_assoc, ← commutes_index_pair_of_weight (nonsing_inv (map_ringHom2 hm φ)), mul_assoc, mul_assoc, mul_assoc g, e, ← mul_assoc _ g, c, ← e, Matrix.map_mul,
    mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det2 (map_ringHom2 hm φ))]
def bracket2 (a : LocalAlgebraicChart n m R) (x : R →+* A) (d : Fin m → right2 A) (φ : A →+* A) (G : SquareMatrix n A) : LocalAlgebraicChart n m A :=
  ⟨fun i => x (a.t i), d, fun i => x ∘ a.A i, φ, G⟩
theorem LiftingHypotheses.pull (K : LiftingHypotheses p H μ) (ok : a.withinBounds p H μ Λ) (P : TorsionApproximation p A) (ignoreExtra : Lift p φ) (intervalProjection2 : EtaleIdentityChart p fun i => x (a.t i)) {d : Fin m → right2 A}
    (dt : ∀ i j, d i (x (a.t j)) = if i = j then 1 else 0) (f : IsLiftCompatible p H a φ x G) : (bracket2 a x d φ G).withinBounds p H μ Λ := by
  have := P.2
  have h : ∀ i f, d i (x f) = x (a.d i f) := fun i f => by
    rw [(withinBounds_zero ok).chain_of_normal (mem_span_singleton_self (p : A)) (d i) f]; simp [dt]
  refine ⟨⟨P, ignoreExtra⟩, intervalProjection2, dt, fun i c e => ok.sub i c fun z => e ((congrArg x z).trans (map_zero x)), fun i j c => ?_,
    ok.hsCompat.imp fun e u => ?_, fun i => ?_, (K.wn ok P ignoreExtra f).1⟩
  · show d i (x _) - d j (x _) = (ad H.L A (x ∘ _) *ᵥ (x ∘ _)) c
    rw [h, h, ← map_sub, ok.hgIntegrable, ad_map_ringHom, map_mulVec_comp3]; rfl
  · have := u.map x
    rw [RingHom.map_det] at this; exact this
  · rw [← sum_dual_derivation_smul (a := bracket2 a x d φ G) dt (bracket2 a x d φ G).A i]; exact (K.wn ok P ignoreExtra f).2 _
variable (H) in
def shiftChart (a : LocalAlgebraicChart n m R) (Z : Vec2 n R) (G : SquareMatrix n R) : LocalAlgebraicChart n m R := ⟨a.t, a.d, fun i => ex H Z *ᵥ a.A i + a.d i ∘ Z, a.φ, G⟩
theorem exists_triangular_factorization2 {a : LocalAlgebraicChart n m A} (E : TaggedIndex H μ A) (ok : a.withinBounds p H μ ⊤) (z : ActiveKeysBounded H (-μ) ⊤ Z) (w : HasIndexFactorization p H μ ⊤ G) (c : Intertwining2 a.φ a.G G (ex H Z)) :
    (shiftChart H a Z G).withinBounds p H μ ⊤ ∧ ∀ d, isGaugeCompatible H a (shiftChart H a Z G) d (.id A) (.id A) (ex H Z) := by
  have := ok.pad.1.2
  have u := E.neg2.ex_neg_mul_ex z
  have h : ∀ i, (ex H Z).map (a.d i) + ex H Z * ad H.L A (a.A i) = ad H.L A ((shiftChart H a Z G).A i) * ex H Z := fun i => by
    rw [exp_map_derivation E.neg2 z, (E.neg2.exp_isLatticeAutomorphism z).1.2, ← add_mul, ← L.ad_add, add_comm]; rfl
  have fl : ∀ (x : A →+* A) d, isGaugeCompatible H a (shiftChart H a Z G) d x x ((ex H Z).map x) := fun x =>
    (withinBounds_zero ok).map_derivation_compat (η := .id A) (mem_span_singleton_self (p : A)) fun i => by
      show _ + _ * ad _ _ (∑ j, a.d i (a.t j) • a.A j) = ad _ _ (∑ j, a.d i (a.t j) • (shiftChart H a Z G).A j) * _
      rw [sum_dual_derivation_smul ok.dt, sum_dual_derivation_smul ok.dt, h]
  have cm : ∀ i j, ((ex H Z).map (a.d i)).map (a.d j) = ((ex H Z).map (a.d j)).map (a.d i) := fun i j => Matrix.ext fun b c =>
    sub_eq_zero.1 (((withinBounds_zero ok).chain_of_normal (x := .id A) (mem_span_singleton_self (p : A)) ⁅a.d j, a.d i⁆ _).trans (by
      simp [Derivation.commutator_apply, ok.dt, apply_ite (a.d _)]))
  have hCommRel : ∀ i j, a.d i ∘ (shiftChart H a Z G).A j - a.d j ∘ (shiftChart H a Z G).A i = ad H.L A ((shiftChart H a Z G).A i) *ᵥ (shiftChart H a Z G).A j := fun i j => by
    have k := fun i j => congrArg (·.map (a.d j)) (h i)
    simp only [Matrix.map_add _ (map_add (a.d _)), PureShimura2.IsPrimrecBoundedIndex.natSmulCancels.map_mul_leibniz] at k
    refine E.inj ((E.neg2.exp_isLatticeAutomorphism z).1.1.mul_right_cancel ?_)
    rw [L.ad_sub, ad_map_derivation, ad_map_derivation, L.ad_bracket_eq_commutator]
    exact compat_commutator (h i) (h j) (k i j) (cm j i ▸ k j i) (by
      rw [← ad_map_derivation, ← ad_map_derivation, ← L.ad_sub, ← L.ad_bracket_eq_commutator]; exact congrArg _ (funext (ok.hgIntegrable i j)))
  have hsCompat : ∀ i c, H.wt c ⬝ᵥ μ = -1 → (shiftChart H a Z G).A i c = a.A i c := fun i c q => by
    show (ex H Z *ᵥ a.A i) c + a.d i (Z c) = _
    rw [show Z c = 0 from by_contra fun e => by
      have := (z c e).1
      rw [dotProduct_neg] at this; omega, map_zero, add_zero, ← add_sub_cancel 1 (ex H Z), add_mulVec, one_mulVec, Pi.add_apply,
      add_eq_left]
    refine Finset.sum_eq_zero (s := .univ) (f := fun j => (ex H Z - 1) c j * a.A i j) fun j _ =>
      mul_eq_zero_of_left (zero_dvd_iff.1 ((exp_lower_and_dvd_sub_one ok.pad.1 z).2 c j ?_)) _
    have := abs_le.1 (E.w j)
    rw [dotProduct_neg, dotProduct_neg]; omega
  refine ⟨⟨ok.pad, ok.intervalProjection2, ok.dt, fun _ _ _ => trivial, fun i j => congrFun (hCommRel i j), ok.hsCompat.imp fun e q => by
    simpa only [fun i j => hsCompat i (e j).1 (e j).2.1] using q, fun i => ?_, w⟩, fl _⟩
  have := connection_trans (symm_of_mul_eq_one2 (g := ex H Z) (fl (.id A) _) u) (connection_trans (flat_connection_self ok i) (fl a.φ _))
  rw [← show _ = _ from c, mul_assoc, mul_eq_one_comm.1 u, mul_one] at this
  rw [← sum_dual_derivation_smul ok.dt (shiftChart H a Z G).A i]; exact this

namespace LiftingHypotheses
variable (K : LiftingHypotheses p H μ) (ok : a.withinBounds p H μ ⊤)
include K ok
theorem weight_lower_iff_frobenius_comm (I : LiftingInputData p H μ σ k a U) (z : U.S →+* A) (P : TorsionApproximation p A) (ignoreExtra : Lift p φ) (f : IsLiftCompatible p H a φ (z.comp I.x) G) :
    isWeightTriangular H μ G ↔ z.comp I.c.φ = φ.comp z := by
  have := P.2
  obtain ⟨⟨e1, -⟩, e2, -, G₀, hAtZero3, c⟩ := I.fr
  obtain ⟨o, -, u, u1, -, hLeMul3⟩ := I.ok
  have hRegularMap : isWeightTriangular H μ (G₀.map z) := by
    have d := bounded_det2 (map_ringHom2 (mem_group_of_lieGroup e1) I.c.φ)
    rw [← nonsing_inv_mul_cancel_left _ G₀ d, ← show _ = _ from c, hLeMul3]
    exact isWeightTriangular_map (isWeightTriangular_mul (inv10 (isWeightTriangular_map e2 _) d) (isWeightTriangular_mul (isWeightTriangular_mul (diagonal_isTriangular _) (level2.1 u1).2.1) e2)) z
  refine ⟨fun h => ?_, fun e => (K.exists_unique_uniformization ok P ignoreExtra _).unique (uniformization_map_comp hAtZero3 z e.symm) f ▸ hRegularMap⟩
  have r := isRegular_det_of_upper P.1 ((K.hRelation3 P).level_one_of_gauge_input (gateInput_map2 (K.wn ok U.pad o.pad.2 hAtZero3).1 z))
  have hFinMod := frobenius_congr_mod_p (x := z) ignoreExtra o.pad.2
  obtain ⟨Y, t, -⟩ := K.exists_unique_transport ok P (x := (z.comp I.c.φ).comp I.x) (x' := (φ.comp z).comp I.x) fun f => hFinMod _
  obtain ⟨unitFactor, t0, rfl⟩ := hAtZero3
  obtain rfl : Y * (unitFactor * a.G.map I.x).map z = G := (K.exists_unique_uniformization ok P ignoreExtra _).unique ⟨_, K.spliceComm ok P (transport_map z (span_le_comap z) t0) t, by
    rw [Matrix.map_mul, mul_assoc]; rfl⟩ f
  have q := K.hgZero2 (Z := 0) ok P (fun _ e => (e rfl).elim) ((z.comp I.c.φ).comp I.x)
  simp only [smul_zero, TaggedIndex.ex_zero, mul_one] at q
  have q := q.unique ⟨t.1, Y, t, weightLowerTriangular_of_mul_right hRegularMap r h⟩ ⟨(K.transport_refl2 ok P _).1, 1, K.transport_refl2 ok P _, diagonal_isTriangular _⟩
  exact (EtaleIdentityChart.ext o.intervalProjection2 (mem_span_singleton_self _) hFinMod fun i => by
    rw [(I.guardedPhi i).2, ← (I.guardedPhi i).1]; exact RingHom.congr_fun q _).symm
variable (el : liftingProperty) (auxInput5 : ChartDerivationBasis) (w : IsPadicHenselRing p W) (ignoreExtra : Lift p σ)
include el auxInput5 w ignoreExtra
theorem exists_chart_instance_of_unit (x : R →+* U.S) (guardedPhi : ∀ i, x (a.t i) = U.t i) (u : IsUnit (weightOneMinor H μ (a.G.map x))) :
    ∃ I : LiftingInputData p H μ σ 0 a U, I.x = x := by
  have P := U.pad
  have E := K.hRelation3 P
  have := P.2
  obtain ⟨g, g1, g2⟩ := gateInput_map2 ok.wn x
  obtain ⟨Z, ⟨z, hOneLeZ2⟩, -⟩ := E.hundred_le_lam (nonsing_inv g1) (E.isUnit_lift_inv_of_neg_det g1 (by rwa [g2, weightOneDet_shift_mul_eq_lift_det] at u))
  obtain ⟨x', ⟨hFinMod, Y, t, hEq⟩, -⟩ := K.hgZero2 ok P z (x.comp a.φ)
  obtain ⟨φ, f1, f2, hCombined3⟩ := exists_frobenius_lift_coords el K.hp U ignoreExtra (fun i => x' (a.t i)) fun i => by
    simpa [guardedPhi] using add_mem (hFinMod (a.t i)) (Ideal.mem_comap.1 (span_le_comap x (ok.pad.2 (a.t i))))
  obtain rfl : φ.comp x = x' := EtaleIdentityChart.ext ok.intervalProjection2 (mem_span_singleton_self (p : U.S)) (fun f => by
    simpa using sub_mem (frobenius_congr_mod_p (x := x) f1 ok.pad.2 f) (hFinMod f)) fun i => (congrArg φ (guardedPhi i)).trans (hCombined3 i)
  have f : IsLiftCompatible p H a φ x (Y * a.G.map x) := ⟨Y, t, rfl⟩
  have hRegular : isWeightTriangular H μ (Y * a.G.map x) := weightLowerTriangular_of_mul_right hOneLeZ2 (bounded_det2 (bounded_mul4 (nonsing_inv g1) (E.exp_isLatticeAutomorphism z))).isRegular (by
    rw [g2, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 g1), E.shift_mul_exp z, ← mul_assoc]; exact isWeightTriangular_mul hEq (diagonal_isTriangular _))
  obtain ⟨Z, v, z, v1, c⟩ := exists_iterated_contraction (φ := φ) E P (K.wn ok P f1 f).1 hRegular
  obtain ⟨-, d, hd, -⟩ := auxInput5 p W m U w
  obtain ⟨o, fl⟩ := exists_triangular_factorization2 E (K.pull ok P f1 ((funext guardedPhi).symm ▸ etale_chart_of_lifting el w U) (fun i j => (guardedPhi j).symm ▸ (hd i).2 j) f) z
    ⟨_, (level2.1 v1).1, rfl⟩ c
  exact ⟨⟨x, _, ex H Z, fun i => ⟨guardedPhi i, guardedPhi i⟩, ⟨o, f2, v, v1, fun _ _ => mem_span_singleton.2 ((pow_zero (p : U.S)).symm ▸ one_dvd _),
    rfl⟩, ⟨(E.neg2.exp_isLatticeAutomorphism z).1, fun _ _ s => E.map_ex s Z ▸ exp_mem_weight_group (E.neg2.map s) fun i e => z i fun q =>
      e ((congrArg s q).trans (map_zero s))⟩, neg_neg μ ▸ (exp_lower_and_dvd_sub_one (c := 0) P z).1, fl, _, f, c⟩, rfl⟩
omit ok in
theorem exists_extension_along_map (I : LiftingInputData p H μ σ k a U) (V : degreeFactor2 p W m) (π : U.S →+* V.S) (h : harm U V π) : ∃ I', I.IsChartMorphism I' π := by
  have := V.pad.2
  obtain ⟨⟨e1, e0⟩, e2, fl, G₀, hAtZero3, c⟩ := I.fr
  obtain ⟨o, -, u, u1, u0, hLeMul3⟩ := I.ok
  have guardedPhi := fun i => (congrArg π (I.guardedPhi i).2).trans (h.2 i)
  obtain ⟨φ, f1, f2, hCombined3⟩ := exists_frobenius_lift_coords el K.hp V ignoreExtra (fun i => π (I.c.φ (I.c.t i))) fun i => by
    simpa [guardedPhi] using span_le_comap π (o.pad.2 (I.c.t i))
  have e : φ.comp π = π.comp I.c.φ := EtaleIdentityChart.ext o.intervalProjection2 (mem_span_singleton_self _) (frobenius_congr_mod_p f1 o.pad.2) fun i =>
    (congrArg φ (guardedPhi i)).trans (hCombined3 i)
  obtain ⟨-, d, hd, -⟩ := auxInput5 p W m V w
  have hRelAll : ∀ δ, isGaugeCompatible H a I.c δ (π.comp I.x) π (I.e.map π) := fun δ => symm_of_mul_eq_one2 ((withinBounds_zero o).map_derivation_compat (mem_span_singleton_self (p : V.S))
    (fun i => symm_of_mul_eq_one2 (fl _) (nonsing_inv_mul _ (bounded_det2 (mem_group_of_lieGroup e1)))) δ) (by
      rw [← Matrix.map_mul, mul_nonsing_inv _ (bounded_det2 (mem_group_of_lieGroup e1)), Matrix.map_one _ (map_zero π) (map_one π)])
  exact ⟨⟨π.comp I.x, bracket2 I.c π d φ (I.c.G.map π), I.e.map π, fun i => ⟨(congrArg π (I.guardedPhi i).1).trans (h.2 i), guardedPhi i⟩,
    ⟨K.pull o V.pad f1 ((funext guardedPhi).symm ▸ etale_chart_of_lifting el w V) (fun i j => (guardedPhi j).symm ▸ (hd i).2 j) (K.uniformization_of_frobenius_lift o V.pad e), f2, _, map_ringHom2 u1 π,
      tail_congr_map u0 π, show I.c.G.map π = _ by rw [hLeMul3, Matrix.map_mul, pScaling_map]⟩, ⟨(map_ringHom2 (mem_group_of_lieGroup e1) π).1, fun F _ s => e0 F (s.comp π)⟩,
    isWeightTriangular_map e2 π, hRelAll, _, uniformization_map_comp hAtZero3 π e, commutesWithCalc_map c π e⟩, h, rfl, rfl, e, rfl, fun _ => rfl⟩
end LiftingHypotheses
theorem chart_frobenius_lift_theorem (el : liftingProperty) (auxInput5 : ChartDerivationBasis) : FrobeniusStructureExistence := transfer_of_forall fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w ignoreExtra => by
  subst e
  exact ⟨K.exists_chart_instance_of_unit ok el auxInput5 w ignoreExtra, fun _ I => ⟨K.exists_extension_along_map el auxInput5 w ignoreExtra I, fun _ _ _ z _ => K.weight_lower_iff_frobenius_comm ok I z⟩⟩

end PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
