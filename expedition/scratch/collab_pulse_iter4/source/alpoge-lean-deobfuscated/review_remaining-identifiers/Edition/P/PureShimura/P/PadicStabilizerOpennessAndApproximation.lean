/- Reading edition
Combines ℓ-adic logarithms, bounded linear splittings, and powering estimates to prove
local approximation by congruence subgroups and approximate powers of ℓ-adic stabilizer
elements by rational elements.
-/

import P.PureShimura.P.ProjectionPairsAndCongruenceSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.A
open Matrix Filter Topology IsUltrametricDist PureShimura2.L PureShimura2.E.TorsionApproximation Module
open NormedSpace (exp)
open E (toPadicSquareMatrix UniformResiduesBelowDepth FormAlgebra)
open GeometricPointStabilizers (centralizerSet UnipotentApproximationInput)
open E.LevelThreeApproximation (fourPermutations congruence_image_isBoundedInvClosed SymplecticGrowth)
open Transfer4 (queryKey)
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n}

theorem exists_rational_approx2 (mk : extendLie n) {Q : SquareMatrix n ℤ} (hQ : (domainActionMatrix ℝ Q).PosDef) {s s' : SquareMatrix n ℚ_[l]} (i : s' * s = 1)
    (q : sᵀ * domainActionMatrix ℚ_[l] Q * s = domainActionMatrix ℚ_[l] Q) {ι : Type} [Finite ι] (F : ∀ (R : Type) [CommRing R], SquareMatrix n R → SquareMatrix n R → ι → R)
    (f1 : ∀ (R : Type) [CommRing R] (S : Subring R) e e', Support2 S e → Support2 S e' → ∀ p, F R e e' p ∈ S)
    (f2 : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') e e' p, f (F R e e' p) = F R' (f.mapMatrix e) (f.mapMatrix e') p)
    (hCombined3 : ∀ (k : ℕ) u u', F ℚ_[l] (s ^ k * u) (u' * s' ^ k) = F ℚ_[l] u u') {ε : ℝ} (h : 0 < ε) :
    ∃ (e e' g g' : SquareMatrix n ℚ) (k j : ℕ), 0 < j ∧ e * e' = 1 ∧ g * g' = 1 ∧ Support2 (integersAwayFrom l) (g * e') ∧ Support2 (integersAwayFrom l) (e * g') ∧
      F ℚ e e' = F ℚ g g' ∧ ‖s' ^ (k + j) * ratMatrixCastHom ℚ_[l] (g * e') * s ^ k - 1‖ < ε := by
  obtain ⟨C, H⟩ := reduce2 (l := l) mk hQ
  have hPowMul5 : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' G b using fun k : ℕ => H _ _ (hPowMul5 k) (inv_pow' q k)
  obtain ⟨X, -, φ, hPhiStrictMono, tt⟩ := (isCompact_closedBall (0 : SquareMatrix n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * ratMatrixCastHom ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (G k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using f1 _ ExpansionTermIndex (of fun i j k => e k i j) (of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, F ℚ (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := exists_int_of_norm_le_one (f1 _ _ _ _ (G k).s (G k).s' p) (by
      have m := f1 _ _ _ _ (norm_le_one_iff_supported_padicInt.1 (G k).b) (norm_le_one_iff_supported_padicInt.1 (G k).b') p
      rw [← hCombined3 k, ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (hPowMul5 k), one_mul, mul_one, ← f2] at m
      exact m)
    have v := hB p k
    rw [show F (ℕ → ℚ) (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = F ℚ (e k) (e' k) p from
      f2 _ _ (Pi.evalRingHom (fun _ : ℕ => ℚ) k) _ _ p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => F ℚ (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (hPhiStrictMono (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  refine ⟨e k, e' k, e k', e' k', k, j + 1, j.succ_pos, (G k).inv, (G k').inv, (G k').s.mul (G k).s', (G k).s.mul (G k').s', eq,
    lt_of_eq_of_lt ?_ ((hProd5 (G k).b' _).trans_lt d)⟩
  rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (ratMatrixCastHom _ (e k)), ← map_mul, (G k).inv, map_one, one_mul, hPowMul5, ← add_assoc, ← hj, map_mul]
  simp only [mul_assoc]

theorem mem_submodule_of_tendsto_scaled (𝒩 : Submodule ℚ_[l] (SquareMatrix n ℚ_[l])) {t : ℕ → ℚ_[l]} {a : ℕ → SquareMatrix n ℚ_[l]} {X} (h : ∀ i, t i ≠ 0 ∧ 1 + t i • a i - 1 ∈ 𝒩)
    (ha : Tendsto a atTop (𝓝 X)) : X ∈ 𝒩 := 𝒩.closed_of_finiteDimensional.mem_of_tendsto ha (.of_forall fun i =>
  (𝒩.smul_mem_iff (h i).1).1 (add_sub_cancel_left 1 (t i • a i) ▸ (h i).2))

theorem exists_padic_log_automorph {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) {w : SquareMatrix n ℚ_[l]} (a : harm L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ y, (∀ 𝒩 : Submodule ℚ_[l] (SquareMatrix n ℚ_[l]), (∀ m : ℕ, w ^ m - 1 ∈ 𝒩) → ad L ℚ_[l] y ∈ 𝒩) ∧
      (∀ G : Submonoid (SquareMatrix n ℚ_[l]), w ∈ G → IsTangentAtOne l G (ad L ℚ_[l] y)) ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, harm L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := size2 (l := l) d
  obtain ⟨y, rfl⟩ := E.LevelThreeApproximation.shiftDerivation hIndexJ X _ b (fun k => ⟨pow_ne_zero k relativeMass, by rw [a1]; exact isAut_pow a _⟩) tendsto_pow_prime_zero a2
  refine ⟨y, fun 𝒩 h => mem_submodule_of_tendsto_scaled 𝒩 (fun k => ⟨pow_ne_zero k relativeMass, by rw [a1]; exact h _⟩) a2,
    fun G m => IsTangentAtOne.of_tendsto_scaled_mem (fun k => by rw [a1]; exact pow_mem m _) a2, fun z hz => ?_, fun s hs e => log_mul_le d a1 a2 (by rw [hs y, e])⟩
  have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
  have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem exists_splitting_bound {V : centralizerSet n ℚ_[l]} {A : SquareMatrix n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := by rintro _ ⟨x, m, rfl⟩; exact s x m
  have inj : ∀ x ∈ V.map A.mulVecLin, A *ᵥ x = 0 → x = 0 := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have e := Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (f := A.mulVecLin) le) (finrank_map_eq_of_injective_on inj)
  obtain ⟨C, -, hC⟩ := ((A * A).mulVecLin.domRestrict (V.map A.mulVecLin)).exists_antilipschitzWith
    (eq_bot_iff.2 fun x m => Subtype.ext (inj _ x.2 (h _ (le x.2) ((mulVec_mulVec _ _ _).trans m))))
  refine ⟨max 1 (C * ‖A‖), le_max_left _ _, fun x m => ?_⟩
  obtain ⟨y, my, hImageEq⟩ := e.ge ⟨x, m, rfl⟩
  obtain ⟨z, correctedSubmonoid, rfl⟩ := e.ge my
  replace hImageEq : A *ᵥ A *ᵥ z = A *ᵥ x := hImageEq
  have d : dist z 0 ≤ C * dist ((A * A) *ᵥ z) ((A * A) *ᵥ 0) := hC.le_mul_dist ⟨z, correctedSubmonoid⟩ 0
  rw [mulVec_zero, dist_zero_right, dist_zero_right, ← mulVec_mulVec, hImageEq] at d
  exact ⟨z, le correctedSubmonoid, d.trans ((mul_le_mul_of_nonneg_left (norm_mulVec_le2 A x) C.2).trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))), by rw [mulVec_sub, hImageEq, sub_self]⟩

section
variable {π π' : SquareMatrix n ℚ_[l]}
theorem stabilizer_of_exp_subspace {W : centralizerSet n ℚ_[l]} {v : SquareMatrix n ℚ_[l]} (h : IsCongruenceAdjointElement L W v) (k : ∀ x ∈ W, ad L ℚ_[l] x ∈ hNLeMul3 π π') : MixedShimura2 L π π' v :=
  compatible_iff_sub_one_mem.2 ⟨h.1, NonUnitalAlgebra.adjoin_le (S := hNLeMul3 π π') (by rintro _ ⟨x, m, rfl⟩; exact k x m) h.2.2⟩
variable (L π π') in
def IsSmallCentralElement (ζ : SquareMatrix n ℚ_[l]) : Prop := MixedShimura2 L π π' ζ ∧ ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 ∧ ∀ g, MixedShimura2 L π π' g → g * ζ = ζ * g
theorem IsSmallCentralElement.inv2 {ζ : SquareMatrix n ℚ_[l]} (h : IsSmallCentralElement L π π' ζ) : ‖ζ‖ ≤ 1 ∧ ∃ ζ', IsSmallCentralElement L π π' ζ' ∧ ζ * ζ' = 1 := by
  obtain ⟨ζ', i, b, b'⟩ := exists_inverse_norm_le_one (h.2.1.trans_lt (pow_lt_one₀ hrZeroCond.le trace_duality_and_real_span two_ne_zero))
  refine ⟨b, ζ', ⟨h.1.inv2 i, ?_, fun g a => ?_⟩, i⟩
  · rw [norm_sub_rev, show 1 - ζ' = (ζ - 1) * ζ' by rw [sub_mul, i, one_mul]]
    exact (hProd5 b' _).trans h.2.1
  · rw [← mul_one (ζ' * g), ← i, ← mul_assoc, mul_assoc ζ', h.2.2 g a, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
theorem IsSmallCentralElement.one2 : IsSmallCentralElement L π π' 1 := ⟨MixedShimura2.one2, by simp, by simp⟩
variable (L π π') in
def correctedSubmonoid (H : Submonoid (SquareMatrix n ℚ_[l])) : Submonoid (SquareMatrix n ℚ_[l]) where
  carrier := {g | ∃ α ∈ H, MixedShimura2 L π π' α ∧ ∃ ζ, IsSmallCentralElement L π π' ζ ∧ g = α * ζ}
  one_mem' := ⟨1, one_mem _, MixedShimura2.one2, 1, IsSmallCentralElement.one2, (one_mul 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, a, ζ, z, rfl⟩ ⟨β, m', a', ξ, z', rfl⟩
    refine ⟨_, mul_mem m m', a.mul a', ζ * ξ, ⟨z.1.mul z'.1, ?_, fun g b => by
      rw [← mul_assoc, z.2.2 g b, mul_assoc, z'.2.2 g b, mul_assoc]⟩, by
      rw [mul_assoc, ← mul_assoc ζ, ← z.2.2 β a', mul_assoc, mul_assoc]⟩
    rw [show ζ * ξ - 1 = ζ * (ξ - 1) + (ζ - 1) by noncomm_ring]
    exact norm_add_le_of_le4 ((norm_mul_le_of_norm_le_one z.inv2.1 _).trans z'.2.1) z.2.1
theorem tangent_mem_central_ext_of_fixed (H : Submonoid (SquareMatrix n ℚ_[l])) {c : Vec2 n ℚ_[l]} (li : ad L ℚ_[l] c ∈ hNLeMul3 π π') (f : π' *ᵥ c = c) :
    IsTangentAtOne l (correctedSubmonoid L π π' H) (ad L ℚ_[l] c) := fun ε e => by
  have p2 := pow_pos (hrZeroCond (l := l)) 2
  filter_upwards [eventually_norm_pow_mul_lt (l := l) ‖c‖ p2, eventually_norm_pow_mul_lt (l := l) (‖c‖ ^ 2) (mul_pos e p2)] with k k1_2 k2
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k relativeMass
  obtain ⟨h, -, r, hRSpec, b⟩ := exp_ad_mem_and_estimates (L := L) (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) (Submodule.mem_span_singleton_self c))
    (by rw [norm_smul, norm_pow]; exact k1_2.le)
  have hAdMemImpliesPair : ∀ {p p' : SquareMatrix n ℚ_[l]}, ad L ℚ_[l] c ∈ hNLeMul3 p p' → MixedShimura2 L p p' _ := fun m => stabilizer_of_exp_subspace h fun x a => by
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [ad_smul]; exact SMulMemClass.smul_mem d m
  refine ⟨ad L ℚ_[l] c + ((l : ℚ_[l]) ^ k)⁻¹ • r, ⟨1, one_mem _, MixedShimura2.one2, _, ⟨hAdMemImpliesPair li, norm_sub_one_le_sq h, fun g a =>
    (hAdMemImpliesPair (p := g) (p' := 0) ⟨by rw [a.1 c, a.perm_apply_eq_of_fixes_torsion f], mul_zero _⟩).2.1.symm⟩, ?_⟩, ?_⟩
  · rw [one_mul, hRSpec, smul_add, smul_inv_smul₀ t0, ad_smul, add_assoc]
  · rw [add_sub_cancel_left, norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 t0)]
    rw [norm_smul, mul_pow, pow_two ‖(l : ℚ_[l]) ^ k‖, mul_assoc] at b
    rw [← norm_pow] at k2
    exact lt_of_mul_lt_mul_right (b.trans_lt ((mul_lt_mul_of_pos_left k2 (norm_pos_iff.2 t0)).trans_eq (mul_assoc _ _ _).symm)) p2.le
end

theorem norm_pow_prime_pow_sub_one_le2 {ζ : SquareMatrix n ℚ_[l]} (h : ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (N : ℕ) : ‖ζ ^ l ^ N - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (N + 1) := by
  have p0 := hrZeroCond (l := l)
  induction N with
  | zero => simpa using h.trans (pow_le_of_le_one p0.le trace_duality_and_real_span.le two_ne_zero)
  | succ N ih =>
    obtain ⟨c, d, e⟩ := one_add_pow_eq (ih.trans (pow_le_one₀ p0.le trace_duality_and_real_span.le)) l
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at e
    rw [e, add_assoc, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ_[l], pow_succ' _ (N + 1)]
    exact norm_add_le_of_le4 ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ih p0.le)) ((norm_mul_le _ _).trans (mul_le_mul
      (d.trans (ih.trans (pow_le_of_le_one p0.le trace_duality_and_real_span.le N.succ_ne_zero))) ih (norm_nonneg _) p0.le))

omit [Fact l.Prime] in
theorem mem_principalCongruenceSubgroup_iff {D : Datum2} {M : ℕ} {γ : IntGL D.n} : γ ∈ D.level2 M ↔ γ ∈ D.level2 1 ∧ domainActionMatrix (ZMod M) γ.1 = 1 := by
  rw [(canonical_heights_holds3 D M).1, (canonical_heights_holds3 D 1).1, ← sub_eq_zero, ← map_one (domainActionMatrix (ZMod M)), ← map_sub, ← Matrix.ext_iff]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ => one_dvd _⟩, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (h.2 i j)⟩,
    fun h => ⟨h.1.1, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (h.2 i j)⟩⟩

variable {D : Datum2} {π π' : SquareMatrix D.n ℚ} (r : IsTranslationBound D.L π π')
include r
theorem exists_nbhd_approx_by_congruence {M : ℕ} (M0 : 0 < M) (sp : ∀ x, π *ᵥ x = x → ad D.L ℚ x ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.level2 3, MixedShimura2 D.L π π' (hgZero2 ℚ γ) ∧ A = hgZero2 ℚ γ - 1}) :
    ∃ ε > 0, ∀ g, MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') g → ‖g - 1‖ ≤ ε → ∀ ε' > 0,
      ∃ g' ∈ correctedSubmonoid D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') (fourPermutations l (D.level2 M)), ‖g' - g‖ < ε' := by
  have hSubmoduleCriterion : ∀ S : Submodule ℚ_[l] (SquareMatrix D.n ℚ_[l]), (∀ γ ∈ D.level2 3, MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') (hgZero2 ℚ_[l] γ) → hgZero2 ℚ_[l] γ - 1 ∈ S) →
      ∀ x, ad D.L ℚ_[l] (ratMatrixCastHom ℚ_[l] π *ᵥ x) ∈ S := fun S hS x =>
    (Submodule.span_le (p := S.comap (adLinear D.L ℚ_[l] ∘ₗ (ratMatrixCastHom ℚ_[l] π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad D.L ℚ_[l] (ratMatrixCastHom ℚ_[l] π *ᵥ _) ∈ S
      rw [cast_mulVec_cast, ← cast_ad_eq]
      have m := sp _ (r.pp x)
      generalize ad D.L ℚ (π *ᵥ x) = A at m
      induction m using Submodule.span_induction with
      | mem A m =>
        obtain ⟨γ, m, a, rfl⟩ := m
        have e : ratMatrixCastHom ℚ_[l] (hgZero2 ℚ γ) = hgZero2 ℚ_[l] γ := ratCast_intCast_matrix γ.1
        rw [map_sub, map_one, e]
        exact hS γ m (e ▸ a.map ℚ_[l])
      | zero => rw [map_zero]; exact S.zero_mem
      | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
      | smul c A _ a => rw [cast_matrix_smul]; exact S.smul_mem _ a) ((mem_span_iff_functionals (U := ⊤)).2 fun _ => trivial)
  replace r := r.map ℚ_[l]
  generalize ratMatrixCastHom ℚ_[l] π = P at r hSubmoduleCriterion ⊢
  generalize ratMatrixCastHom ℚ_[l] π' = P' at r hSubmoduleCriterion ⊢
  have u := killing_det_ne_zero (R := ℚ_[l]) D.mem
  have hCongruenceGroupSpec := congruence_image_isBoundedInvClosed (l := l) (D.level2 3)
  have hGroupPair : ∀ g ∈ correctedSubmonoid D.L P P' (fourPermutations l (D.level2 M)), MixedShimura2 D.L P P' g := by rintro _ ⟨α, -, a, ζ, z, rfl⟩; exact a.mul z.1
  have hLinearApproach : Control (correctedSubmonoid D.L P P' (fourPermutations l (D.level2 M))) := by
    rintro _ ⟨α, m, a, ζ, z, rfl⟩
    obtain ⟨b, α', m', i, -⟩ := congruence_image_isBoundedInvClosed _ α m
    obtain ⟨b', ζ', z', i'⟩ := z.inv2
    have e : α * ζ * (α' * ζ') = 1 := by rw [mul_assoc, z'.2.2 α' (a.inv2 i), ← mul_assoc ζ, i', one_mul, i]
    exact ⟨(norm_mul_le_of_norm_le_one b _).trans b', _, ⟨α', m', a.inv2 i, ζ', z', rfl⟩, e, mul_eq_one_comm.1 e⟩
  obtain ⟨W, hW⟩ : ∃ W : centralizerSet D.n ℚ_[l], ∀ x, x ∈ W ↔ IsTangentAtOne l (correctedSubmonoid D.L P P' (fourPermutations l (D.level2 M))) (ad D.L ℚ_[l] x) :=
    ⟨(tangentSubmodule l _).comap (adLinear D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ SymplecticGrowth (W : Set (Vec2 D.n ℚ_[l])) W := hSubmoduleCriterion _ fun γ m a x hMax2 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 fun ε he => ?_) hMax2
    rw [a.1.ad_mulVec_eq_conj (cast_integral_matrix_inv_products γ).1]
    filter_upwards [(hW x).1 hMax2 ε he] with k ⟨b, ⟨_, ⟨δ, m', rfl⟩, a', ζ, z, e⟩, d⟩
    have hInversePair := a.inv2 (cast_integral_matrix_inv_products γ).1
    have m1 := roundedWeight_le_scaled (one_dvd 3) m
    refine ⟨hgZero2 ℚ_[l] γ * b * hgZero2 ℚ_[l] γ⁻¹, ⟨_, ⟨γ * δ * γ⁻¹, mem_principalCongruenceSubgroup_iff.2 ⟨mul_mem (mul_mem m1 (mem_principalCongruenceSubgroup_iff.1 m').1) (inv_mem m1), by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, (mem_principalCongruenceSubgroup_iff.1 m').2, mul_one, ← map_mul, γ.mul_inv, map_one]⟩, by
      rw [cast_integral_matrix_mul, cast_integral_matrix_mul]⟩, (a.mul a').mul hInversePair, ζ, z, ?_⟩, ?_⟩
    · rw [mul_assoc _ _ ζ, z.2.2 _ hInversePair, ← mul_assoc, mul_assoc _ _ ζ, ← e, mul_add, add_mul, mul_one, (cast_integral_matrix_inv_products γ).1, mul_smul_comm,
        smul_mul_assoc]
    · rw [← sub_mul, ← mul_sub]
      exact ((hProd5 (hCongruenceGroupSpec _ ⟨_, inv_mem m, rfl⟩).1 _).trans (norm_mul_le_of_norm_le_one (hCongruenceGroupSpec _ ⟨_, m, rfl⟩).1 _)).trans_lt d
  have hSubProjectionMem : ∀ y, ad D.L ℚ_[l] y ∈ hNLeMul3 P P' → y - P *ᵥ y ∈ W := fun y li => (hW _).2 (tangent_mem_central_ext_of_fixed _ (by
    rw [ad_sub]; exact sub_mem li (r.ad_mem_of_fixed (r.pp y))) (r.hCenter _ (r.act2 li.1)))
  obtain ⟨o, hOperatorSpec, hOperatorProperty⟩ := exists_killing_orthogonal_involutive (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o (W ⊓ LinearMap.range P.mulVecLin), P *ᵥ b = 0 := fun b hBMem => by
    have k2 : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ SymplecticGrowth {P *ᵥ b} ⊥ := hSubmoduleCriterion _ fun γ m a x hMax2 => by
      obtain rfl : x = P *ᵥ b := hMax2
      haveI : NeZero M := ⟨M0.ne'⟩
      obtain ⟨i, i0, hPowMem⟩ : ∃ i, 0 < i ∧ hgZero2 ℚ_[l] γ ^ i ∈ fourPermutations l (D.level2 M) := ⟨Nat.card (SquareMatrix D.n (ZMod M))ˣ, Nat.card_pos, γ ^ _,
        mem_principalCongruenceSubgroup_iff.2 ⟨pow_mem (roundedWeight_le_scaled (one_dvd 3) m) _, congrArg Units.val ((map_pow (Units.map (domainActionMatrix (ZMod M)).toMonoidHom) γ _).trans
          pow_card_eq_one')⟩, (map_pow (domainActionMatrix ℚ_[l]) γ.1 _).symm⟩
      obtain ⟨j, hTau15, hPowerEstimate⟩ := scale2 (congruence_image_isBoundedInvClosed _) hPowMem (pow_pos (hrZeroCond (l := l)) 2)
      have hIteratedPowerPair := (a.pow i).pow j
      obtain ⟨w, hWCentralizer, hWRelation, hWBound, -⟩ := exists_padic_log_automorph D.mem hIteratedPowerPair.1 hPowerEstimate.le
      have li := hWCentralizer (hNLeMul3 P P').toSubmodule fun m => (compatible_iff_sub_one_mem.1 (hIteratedPowerPair.pow m)).2
      have hProjectionMemW : P *ᵥ w ∈ W := by
        simpa using sub_mem ((hW w).2 (hWRelation _ ⟨_, pow_mem hPowMem j, hIteratedPowerPair, 1, IsSmallCentralElement.one2, (mul_one _).symm⟩)) (hSubProjectionMem w li)
      have e2 := hWBound (P *ᵥ b) (by
        rw [← r.act' li.1 (r.pp b), mulVec_mulVec b, r.sub, ← mulVec_mulVec]
        exact eq_zero_of_killing_nondegenerate u fun x => by
          rw [← r.bounded_generated_field_properties, ← neg_eq_zero, ← killing_ad_mulVec_left, ad_mul_vec_antisymm, neg_dotProduct, (hOperatorSpec _ b).1 hBMem _ ⟨id x _ hProjectionMemW, r.uniform_points_of_bounds _ ⟨_, rfl⟩ _ ⟨_, rfl⟩⟩,
            neg_zero])
      choose A hA using (((canonical_heights_holds3 D 3).1 γ).1 m).2
      have hGammaSubOne : γ.1 - 1 = (3 : ℤ) • (of A : SquareMatrix D.n ℤ) := Matrix.ext fun p q => hA p q
      have hPowerAction := E.LevelThreeApproximation.finite_order_congruent_four_eq_id (P *ᵥ b) (i * j) (mul_pos i0 hTau15).ne' (of A) (by
        rw [← hGammaSubOne, add_sub_cancel, map_sub, map_pow, map_one, sub_mulVec, one_mulVec, pow_mul]; exact sub_eq_zero.2 e2)
      rw [← hGammaSubOne, map_sub, map_one] at hPowerAction
      exact hPowerAction
    rw [← r.pp, ← r.hCenter (P *ᵥ b) (ext_iff_mulVec.2 fun y => by
      rw [← mulVec_mulVec, ad_mul_vec_antisymm, show _ *ᵥ P *ᵥ b = 0 from k2 y _ rfl, neg_zero, zero_mulVec]), mulVec_mulVec, r.o, zero_mulVec]
  refine E.TorsionApproximation.exists_finite_valuation_conditions (l := l) hLinearApproach {g | MixedShimura2 D.L P P' g} (fun g m x hMax2 => (hGroupPair g m).mul hMax2) fun X t a h1 h2 h3 => ?_
  obtain ⟨y, rfl⟩ := E.LevelThreeApproximation.shiftDerivation D.mem X t a (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) h2 h3
  have li := mem_submodule_of_tendsto_scaled (hNLeMul3 P P').toSubmodule (fun i => ⟨(h1 i).1, (compatible_iff_sub_one_mem.1 (h1 i).2).2⟩) h3
  rw [← hW, ← sub_add_cancel y (P *ᵥ y)]
  refine add_mem (hSubProjectionMem y li) ((hOperatorProperty (W ⊓ LinearMap.range P.mulVecLin)).le ((hOperatorSpec _ _).2 fun x hMax2 => ?_)).1
  rw [← r.bounded_generated_field_properties, z x hMax2, zero_dotProduct]

theorem exists_rational_approx_pow_stabilizer (mk : extendLie D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : Vec2 D.n ℚ} {x : Vec2 D.n ℝ} (hx : x ∈ D.X)
    (unipotentCriterion_holds : ad D.L ℚ t * π = π * ad D.L ℚ t) (hxPolar : ad D.L ℝ x * ratMatrixCastHom ℝ π = ratMatrixCastHom ℝ π * ad D.L ℝ x)
    (hAdKernel : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(killingMatrix2 D.L ℝ * twistMatrix D.L fun i => (t i : ℝ))).PosDef)
    {s s' : SquareMatrix D.n ℚ_[l]} (i : s * s' = 1) (a : MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') s)
    (h : ∀ z, ratMatrixCastHom ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', ratMatrixCastHom ℚ_[l] π *ᵥ z' = z' → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ UniformResiduesBelowDepth D l M, ∃ (j : ℕ) (w : SquareMatrix D.n ℚ_[l]), 0 < j ∧ MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧
      ratMatrixCastHom ℚ_[l] τ = s ^ j * w := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  obtain ⟨c₁, P, c1, hProjectionSpec⟩ := exists_int_multiple_integral2 π
  obtain ⟨c₂, P', c2, hProjectionPrimeSpec⟩ := exists_int_multiple_integral2 π'
  have hCastTEqSmul : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have hCastKillingProduct : ∀ (K : Type) [Field K] [CharZero K], domainActionMatrix K (-(killingMatrix2 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(killingMatrix2 D.L K * twistMatrix D.L fun i => (t i : K)) := fun K _ _ => by
    have := ad_map_ringHom (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, map_zsmul2, map_zsmul2, map_one, map_pow, killingMatrix_mapMatrix, this, hCastTEqSmul, ad_smul, twistMatrix, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have hAdKernel2 : ∀ (K : Type) [Field K] [CharZero K] z, (ad D.L K fun i => (t i : K)) *ᵥ z = 0 →
      (ad D.L K fun i => (t i : K)) *ᵥ ratMatrixCastHom K π *ᵥ z = 0 := fun K _ _ z hz => by
    rw [mulVec_mulVec, ← cast_ad_eq, ← map_mul, unipotentCriterion_holds, map_mul, cast_ad_eq, ← mulVec_mulVec, hz, mulVec_zero]
  have fx : ∀ (K : Type) [Field K] [CharZero K] g z, MixedShimura2 D.L (ratMatrixCastHom K π) (ratMatrixCastHom K π') g → ad D.L K z * ratMatrixCastHom K π = ratMatrixCastHom K π * ad D.L K z →
      g *ᵥ ratMatrixCastHom K π *ᵥ z = ratMatrixCastHom K π *ᵥ z → g *ᵥ z = z := fun K _ _ g z a c f => by
    have := a.perm_apply_eq_of_fixes_torsion ((r.map K).hCenter _ ((r.map K).act2 c))
    rwa [mulVec_sub, f, sub_left_inj] at this
  have mappedRelation := r.map ℚ_[l]
  have st := fx _ s (fun i => (t i : ℚ_[l])) a (by rw [← cast_ad_eq, ← map_mul, unipotentCriterion_holds, map_mul]) (h _ (mappedRelation.pp _) (hAdKernel2 _ _ (ad_mulVec_self _))).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos hrZeroCond 2
  obtain ⟨E, E', G, G', k, j, hTau15, hEMulEPrime, hGMulGPrime, hESpec, hGSpec, hDecomp, hApproxBound⟩ := exists_rational_approx2 (l := l) mk
    (Q := -(killingMatrix2 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [hCastKillingProduct]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) i' (by
      have e1 := harm.twistMatrix (y := fun i => (t i : ℚ_[l])) a.1 i
      rw [st] at e1
      rw [hCastKillingProduct, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.1.killingMatrix2 i])
    (fun R _ e e' => Sum.elim (chartData2 D.L T e e') (Sum.elim (fun p : _ × _ => (e' * domainActionMatrix R P * e) p.1 p.2)
      fun p : _ × _ => (e' * domainActionMatrix R P') p.1 p.2))
    (by
      rintro R _ S e e' m m' (p | p | p)
      exacts [structureData_mem_of_supported m m' p, ((m'.mul (Support2.int P)).mul m) _ _, (m'.mul (Support2.int P')) _ _])
    (by
      rintro R R' _ _ f e e' (p | p | p)
      exacts [map_structureData f p, by simp [mul_apply], by simp [mul_apply]])
    (fun k u u' => by
      have hPowMul5 := pow_mul_pow_eq_one k i'
      have b := (a.inv2 i).pow k
      have e1 : u' * s' ^ k * domainActionMatrix ℚ_[l] P * (s ^ k * u) = u' * domainActionMatrix ℚ_[l] P * u := by
        rw [← ratCast_intCast_matrix, hProjectionSpec, cast_matrix_smul, mul_assoc u' (s' ^ k), mul_smul_comm, b.2.1, ← smul_mul_assoc, ← mul_assoc u', mul_assoc _ (s' ^ k),
          ← mul_assoc (s' ^ k), hPowMul5, one_mul]
      have e2 : u' * s' ^ k * domainActionMatrix ℚ_[l] P' = u' * domainActionMatrix ℚ_[l] P' := by
        rw [← ratCast_intCast_matrix, hProjectionPrimeSpec, cast_matrix_smul, mul_assoc u', mul_smul_comm, b.2.2]
      funext p
      rcases p with p | p | p
      exacts [congrFun (structureData_invariant_of_aut (isAut_pow a.1 k) hPowMul5 (pow_mulVec_eq_of_fixed (by rw [hCastTEqSmul, mulVec_smul, st]) k)) p, congrFun (congrFun e1 p.1) p.2,
        congrFun (congrFun e2 p.1) p.2]) (lt_min e p2)
  obtain ⟨hProductStructure, hProductSpec⟩ := isAut_of_structureData_eq (L := D.L) (T := T) hEMulEPrime hGMulGPrime (funext fun p => congrFun hDecomp (.inl p))
  have e1 : E' * domainActionMatrix ℚ P * E = G' * domainActionMatrix ℚ P * G := Matrix.ext fun p q => congrFun hDecomp (.inr (.inl (p, q)))
  have e2 : E' * domainActionMatrix ℚ P' = G' * domainActionMatrix ℚ P' := Matrix.ext fun p q => congrFun hDecomp (.inr (.inr (p, q)))
  have hProductRightInverse : G * E' * (E * G') = 1 := by rw [mul_assoc, ← mul_assoc E', mul_eq_one_comm.1 hEMulEPrime, one_mul, hGMulGPrime]
  have hProductPair : MixedShimura2 D.L π π' (G * E') := by
    refine ⟨hProductStructure, smul_right_injective _ (Int.cast_ne_zero.2 c1 : (c₁ : ℚ) ≠ 0) ?_, smul_right_injective _ (Int.cast_ne_zero.2 c2 : (c₂ : ℚ) ≠ 0) ?_⟩
    · have := congrArg (fun X => G * (X * E')) e1
      simp only [mul_assoc, hEMulEPrime, mul_one] at this
      simp only [← mul_smul_comm _ (G * E'), ← smul_mul_assoc _ π, ← hProjectionSpec]
      rw [mul_assoc, this, ← mul_assoc, hGMulGPrime, one_mul]
    · simp only [← mul_smul_comm, ← hProjectionPrimeSpec]
      rw [mul_assoc, e2, ← mul_assoc, hGMulGPrime, one_mul]
  generalize G * E' = τ at *
  generalize E * G' = τ' at *
  obtain ⟨w, hWEq⟩ : ∃ w, w = s' ^ (k + j) * ratMatrixCastHom ℚ_[l] τ * s ^ k := ⟨_, rfl⟩
  rw [← hWEq] at hApproxBound
  have hSPrimeFixesCastT : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have hTauFixesT : τ *ᵥ t = t := by
    rw [hCastTEqSmul, mulVec_smul] at hProductSpec
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) hProductSpec
  have hWPair : MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') w := hWEq ▸ (((a.inv2 i).pow _).mul (hProductPair.map _)).mul (a.pow _)
  have wt : (w *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    rw [hWEq, ← mulVec_mulVec, ← mulVec_mulVec, pow_mulVec_eq_of_fixed st, cast_mulVec_cast, hTauFixesT, pow_mulVec_eq_of_fixed hSPrimeFixesCastT]
  obtain ⟨y, hYCentralizer, -, y2, hYSpec⟩ := exists_padic_log_automorph D.mem hWPair.1 (hApproxBound.trans_le (min_le_right _ _)).le
  have li := hYCentralizer (hNLeMul3 _ _).toSubmodule fun m => (compatible_iff_sub_one_mem.1 (hWPair.pow m)).2
  have hKernelAtY := h _ (mappedRelation.pp y) (hAdKernel2 _ _ ((ad_mul_vec_antisymm _ y).trans (neg_eq_zero.2 (hYCentralizer (SymplecticGrowth {fun i => (t i : ℚ_[l])} ⊥) (fun m z correctedSubmonoid => by
    rw [Set.mem_singleton_iff.1 correctedSubmonoid, sub_mulVec, pow_mulVec_eq_of_fixed wt, one_mulVec, sub_self]; rfl) _ rfl))))
  have cm : Commute s w := (hYSpec s a.1 (fx _ s y a li.1 hKernelAtY.1)).symm
  have hTauFactorization : ratMatrixCastHom ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = ratMatrixCastHom ℚ_[l] τ := by
      rw [hWEq, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := exists_factor_of_ker_le2 (A := ad D.L ℚ t) (B := (τ - 1) * π) fun z hz => by
    have k1_2 := hAdKernel2 ℚ_[l] (fun i => (z i : ℚ_[l])) (by rw [← cast_ad_eq, cast_mulVec_cast, hz]; exact funext fun _ => Rat.cast_zero)
    have k2 := cast_mulVec_cast (K := ℚ_[l]) τ (π *ᵥ z)
    rw [← cast_mulVec_cast, hTauFactorization, ← mulVec_mulVec, y2 _ ((mappedRelation.act' li.1 (mappedRelation.pp _)).symm.trans (hKernelAtY.2 _ (mappedRelation.pp _) k1_2)),
      pow_mulVec_eq_of_fixed (h _ (mappedRelation.pp _) k1_2).1, cast_mulVec_cast] at k2
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => Rat.cast_injective (congrFun k2 i).symm
  have hTauFixesX : ratMatrixCastHom ℝ τ *ᵥ x = x := fx ℝ _ x (hProductPair.map ℝ) hxPolar (by
    have := congrArg (fun A => ratMatrixCastHom ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, cast_ad_eq, ← mulVec_mulVec, sub_mulVec, one_mulVec, hAdKernel, mulVec_zero] at this
    exact sub_eq_zero.1 this)
  obtain ⟨m, m0, hm⟩ := exists_pow_congruent_one M0 c hProductRightInverse hESpec hGSpec
  have im := pow_mul_pow_eq_one m hProductRightInverse
  have fx' : ratMatrixCastHom ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact pow_mulVec_eq_of_fixed hTauFixesX m
  refine ⟨τ ^ m, ⟨⟨isAut_pow hProductStructure m, fun z hz => ?_⟩, exists_pow_denominator_bound (Fact.out : l.Prime).pos im (supportedOn_pow hESpec m) (supportedOn_pow hGSpec m), hm⟩, j * m, w ^ m,
    mul_pos hTau15 m0, hWPair.pow m, (norm_pow_sub_one_le2 ((hApproxBound.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ hrZeroCond.le trace_duality_and_real_span.le)) m).trans_lt
      (hApproxBound.trans_le (min_le_left _ _)), by rw [map_pow, hTauFactorization, (cm.pow_left j).mul_pow, ← pow_mul]⟩
  exact R.mulVec_mem_domain_of_translate (isAut_map_ringHom (Rat.castHom ℝ) (isAut_pow hProductStructure m)) (g' := ratMatrixCastHom ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
    (connectedComponentIn_subset _ _ hx) (fx'.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)

end PureShimura2.EffectiveLieBound.A
