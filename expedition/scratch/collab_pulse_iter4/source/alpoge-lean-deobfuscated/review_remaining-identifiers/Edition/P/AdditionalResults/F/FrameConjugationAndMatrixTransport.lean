/- Reading edition
Constructs conjugate frames from their modular invariants and transports compatible
integer matrices while preserving determinants, primitivity and congruence relations up to
sign.
-/

module
public import P.AdditionalResults.L.LatticeHomothetiesAndTorsionTransport
public import P.Consequences.F.FrickeAndWeierstrassPropertyAssembly
public import P.Consequences.J.JInvariantCorePropertiesBundlePart2
public import P.Consequences.O.OrbitPolynomialQExpansionIntegralityPart2
public import P.Consequences.M.ModularInvariantPolynomialWrappersPart2
public import P.Consequences.G.GaloisTransportOfModularOrbitValues
public import P.Consequences.C.CyclotomicRestrictionOfEmbeddings

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace LargeGaloisImages.C
variable {σ : ℂ ≃+* ℂ} {P Q P' Q' : SixthRootPoint} {X : EntrywiseBound} {τ : ℍ}

theorem u_ne_zero (P : SixthRootPoint) : P.u ≠ 0 := fun h => latticeDisc_ne_zero P.τ (by rw [← P.u_pow_six, h]; simp)

theorem eq_of_valuation_le (P : SixthRootPoint) : modularJ P.τ = P.c₄ ^ 3 := by
  rw [← j_invariant_full_properties.2.2.2.1, latticeJ, ← P.u_pow_six, SixthRootPoint.c₄, div_pow, ← pow_mul]

theorem c4_cube_sub_c6_sq (P : SixthRootPoint) : P.c₄ ^ 3 - P.c₆ ^ 2 = 1728 := by
  have := u_ne_zero P
  have h := P.u_pow_six
  rw [latticeDiscriminant] at h
  rw [SixthRootPoint.c₄, SixthRootPoint.c₆]
  field_simp
  linear_combination -1728 * h

theorem exists_point_of_invariants {a b : ℂ} (r : a ^ 3 - b ^ 2 = 1728) (h : modularJ τ = a ^ 3) :
    ∃ P : SixthRootPoint, P.τ = τ ∧ P.c₄ = a ∧ P.c₆ = b := by
  have D := latticeDisc_ne_zero τ
  rw [← j_invariant_full_properties.2.2.2.1, latticeJ, div_eq_iff D] at h
  have h' : latticeC6 τ ^ 2 = b ^ 2 * latticeDiscriminant τ := by
    linear_combination h + latticeDiscriminant τ * r + 1728 * (show latticeDiscriminant τ = _ from rfl : latticeDiscriminant τ =
      (latticeC4 τ ^ 3 - latticeC6 τ ^ 2) / 1728)
  suffices ∃ u, latticeC4 τ = a * u ^ 2 ∧ latticeC6 τ = b * u ^ 3 by
    obtain ⟨u, e, e'⟩ := this
    have k : u ^ 6 = latticeDiscriminant τ := by rw [latticeDiscriminant, e, e']; linear_combination -u ^ 6 / 1728 * r
    have := u_ne_zero ⟨τ, u, k⟩
    exact ⟨⟨τ, u, k⟩, rfl, (div_eq_iff (pow_ne_zero _ this)).2 e, (div_eq_iff (pow_ne_zero _ this)).2 e'⟩
  by_cases a0 : a = 0
  · have hBNeZero6 : b ≠ 0 := fun hBNeZero6 => by simp [a0, hBNeZero6] at r
    obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (latticeC6 τ / b) three_pos
    exact ⟨u, by simpa [a0] using h,           by rw [e]; field_simp⟩
  obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (latticeC4 τ / a) two_pos
  rw [eq_div_iff a0] at e
  have k : latticeC6 τ ^ 2 = (b * u ^ 3) ^ 2 := mul_left_cancel₀ (pow_ne_zero 3 a0) (by
    rw [← e] at h; linear_combination a ^ 3 * h' - b ^ 2 * h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 k with k | k
  · exact ⟨u, by linear_combination -e, k⟩
  · exact ⟨-u, by linear_combination -e, by linear_combination k⟩

theorem exists_frame_of_conjugate_j (h : σ (modularJ P.τ) = modularJ τ) : ∃ P' : SixthRootPoint, P'.τ = τ ∧ σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ := by
  obtain ⟨P', a, b, c⟩ := exists_point_of_invariants (a := σ P.c₄) (b := σ P.c₆) (τ := τ)
    (by rw [← map_pow, ← map_pow, ← map_sub, c4_cube_sub_c6_sq, map_ofNat]) (by rw [← h, eq_of_valuation_le, map_pow])
  exact ⟨P', a, b.symm, c.symm⟩

theorem invariant_scaling_is_integer (c : WithoutComplexMultiplication2 τ) {β : ℂ} (hBetaNeZero4 : β ≠ 0) (h₂ : β ^ 4 * (periodPairOf τ).g₂ = (periodPairOf τ).g₂)
    (h₃ : β ^ 6 * (periodPairOf τ).g₃ = (periodPairOf τ).g₃) : ∃ k : ℤ, β = k := by
  obtain ⟨L, m, a, b, -⟩ := exists_rescaled_period_pair (periodPairOf τ) hBetaNeZero4
  obtain ⟨X, h, e⟩ := exists_matrix_of_lattice_map (τ := τ) hBetaNeZero4 fun ω k =>
    (m ω).1 (by rwa [lattice_eq_of_invariants_eq (a.trans h₂) (b.trans h₃)])
  obtain ⟨k, rfl⟩ := c X h
  exact ⟨k, by simpa [point2, smul_mulVec] using e ![1, 0]⟩

theorem invariants_ne_zero_of_noCM (c : WithoutComplexMultiplication2 P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have := u_ne_zero P
  constructor <;> intro h
  · have g : (periodPairOf P.τ).g₂ = 0 := by simpa [SixthRootPoint.c₄, latticeC4, this] using h
    obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    have w : ((1 + s) / 2) ^ 6 = 1 := by
      linear_combination (s ^ 4 + 6 * s ^ 3 + 12 * s ^ 2 + 2 * s - 21) / 64 * e
    obtain ⟨k, r⟩ := invariant_scaling_is_integer c (β := (1  + s) / 2) (fun z => by simp [z] at w) (by simp [g]) (by simp [w])
    have : ((2 * k - 1) ^ 2 : ℤ) = -3 := by
      have : ((2 * k - 1) ^ 2 : ℂ) = -3 := by rw [← r]; linear_combination e
      exact_mod_cast this
    nlinarith [sq_nonneg (2 * k - 1)]
  · have g : (periodPairOf P.τ).g₃ = 0 := by simpa [SixthRootPoint.c₆, latticeC6, this] using h
    obtain ⟨k, r⟩ := invariant_scaling_is_integer c Complex.I_ne_zero (by simp) (by simp [g])
    simpa using congrArg Complex.im r

theorem frame_eq_of_invariants (n₄ : P.c₄ ≠ 0) (hc6NeZero : P.c₆ ≠ 0) (t : P.τ = Q.τ) (h₄ : P.c₄ = Q.c₄) (h₆ : P.c₆ = Q.c₆) : P = Q := by
  have a := u_ne_zero P
  have b := u_ne_zero Q
  obtain ⟨τ, u, d⟩ := P
  obtain ⟨τ', u', d'⟩ := Q
  subst t
  simp only [SixthRootPoint.c₄, SixthRootPoint.c₆, ne_eq, div_eq_zero_iff, not_or] at *
  obtain ⟨n₄, -⟩ := n₄
  obtain ⟨hc6NeZero, -⟩ := hc6NeZero
  field_simp at h₄ h₆
  obtain rfl : u = u' := mul_left_cancel₀ (pow_ne_zero 2 a) (by linear_combination u' * h₄ - h₆)
  rfl

theorem eq_or_eq_neg_of_mulVec {R : Type} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (h : ∀ a, A *ᵥ a = B *ᵥ a ∨ A *ᵥ a = -(B *ᵥ a)) : A = B ∨ A = -B := by
  by_contra c
  simp only [not_or, Matrix.ext_iff_mulVec, not_forall, neg_mulVec] at c
  obtain ⟨⟨a, ha⟩, b, hb⟩ := c
  rcases h (a + b) with k | k <;> rw [mulVec_add, mulVec_add] at k
  · exact ha (by rwa [(h b).resolve_right hb, add_left_inj] at k)
  · exact hb (by rwa [(h a).resolve_left ha, neg_add, add_right_inj] at k)

theorem mulVec_ne_zero_of_det_unit {R : Type} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R} (h : IsUnit M.det) {a : Fin 2 → R}
    (a0 : a ≠ 0) : M *ᵥ a ≠ 0 := fun z =>
  a0 (by rw [← one_mulVec a, ← nonsing_inv_mul M h, ← mulVec_mulVec, z, mulVec_zero])

theorem exists_conjugate_period_pair (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) : ∃ (c : ℂ) (M : PeriodPair), c ≠ 0 ∧
    (∀ z, z ∈ M.lattice ↔ c * z ∈ (periodPairOf P'.τ).lattice) ∧ M.g₂ = σ (periodPairOf P.τ).g₂ ∧
    M.g₃ = σ (periodPairOf P.τ).g₃ ∧ ∀ x w, M.weierstrassP w = σ x ↔
      σ (x / P.u) = (periodPairOf P'.τ).weierstrassP (c * w) / P'.u := by
  have a := (map_ne_zero σ).2 (u_ne_zero P)
  have b := u_ne_zero P'
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (σ P.u / P'.u) two_pos
  have c0 : c ≠ 0 := fun z => div_ne_zero a b (by rw [← e, z]; simp)
  obtain ⟨M, m, g₂, g₃, w⟩ := exists_rescaled_period_pair (periodPairOf P'.τ) c0
  simp only [SixthRootPoint.c₄, SixthRootPoint.c₆, latticeC4, latticeC6, map_div₀, map_mul, map_pow, map_ofNat] at h₄ h₆
  refine ⟨c, M, c0, m, ?_, ?_, fun x z => ?_⟩
  · rw [g₂, pow_mul c 2 2, e]; field_simp at h₄ ⊢; linear_combination -h₄
  · rw [g₃, pow_mul c 2 3, e]; field_simp at h₆ ⊢; linear_combination -h₆
  · rw [(w z).1, e, map_div₀, div_eq_iff a, eq_comm]; ring_nf

theorem exists_conjugate_isogeny (h : IsMobiusTransform X P.τ Q.τ) (p₄ : σ P.c₄ = P'.c₄) (p₆ : σ P.c₆ = P'.c₆) (hQc4 : σ Q.c₄ = Q'.c₄)
    (hQC6Map : σ Q.c₆ = Q'.c₆) : ∃ X', IsMobiusTransform X' P'.τ Q'.τ ∧ ∀ N M M', 1 < N → GaloisTorsionMatrix σ P P' N M → GaloisTorsionMatrix σ Q Q' N M' →
      reduceMod N X' * M = M' * reduceMod N X ∨ reduceMod N X' * M = -(M' * reduceMod N X) := by
  obtain ⟨c, M₁, c0, m₁, a₂, a₃, w₁⟩ := exists_conjugate_period_pair p₄ p₆
  obtain ⟨d, M₂, d0, m₂, b₂, b₃, w₂⟩ := exists_conjugate_period_pair hQc4 hQC6Map
  obtain ⟨β, hBetaNeZero4, hβ⟩ := exists_scalar_of_compatible h
  obtain ⟨k₁, k₂⟩ := galois_conjugate_lattice_map (σ : ℂ →+* ℂ) a₂ a₃ b₂ b₃ hBetaNeZero4 hβ.mul_mem_lattice
  simp only [RingHom.coe_coe] at k₁ k₂
  have e : ∀ z, d * (σ β * (z / c)) = d * σ β / c * z := fun z => by ring
  have e' : ∀ z, c * (z / c) = z := fun z => by field_simp
  obtain ⟨X', h', hβ'⟩ := exists_matrix_of_lattice_map (τ := P'.τ) (τ' := Q'.τ) (β := d * σ β / c) (by simp [c0, d0, hBetaNeZero4])
    fun ω k => by rw [← e, ← m₂]; exact k₁ _ (by rwa [m₁, e'])
  refine ⟨X', h', fun N M M' hNPos4 r r' => eq_or_eq_neg_of_mulVec fun a => ?_⟩
  have : Fact (1 < N) := ⟨hNPos4⟩
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have k := k₂ (torsionPoint N a P.τ) (torsionPoint_mem_lattice_iff.not.2 a0) (torsionPoint N (M *ᵥ a) P'.τ / c)
    (by rw [m₁, e']; exact torsionPoint_mem_lattice_iff.not.2 (mulVec_ne_zero_of_det_unit r.2.2.1 a0)) (by rw [w₁, e']; exact r.2.2.2 a a0)
  rw [m₂, w₂, e, (hβ.torsionPoint_scaling a).1, (hβ.torsionPoint_scaling a).2, (hβ'.torsionPoint_scaling _).1, (hβ'.torsionPoint_scaling _).2] at k
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  by_cases z : reduceMod N X *ᵥ a = 0
  · rw [k.1.1 z, z]; simp
  by_contra n
  rw [not_or] at n
  exact Modular2.torsion_wp_ne_of_ne_and_ne_neg N _ _ (k.1.not.1 z) (mulVec_ne_zero_of_det_unit r'.2.2.1 z) n.1 n.2 Q'.τ
    ((div_left_inj' (u_ne_zero Q')).1 ((k.2 z).symm.trans (r'.2.2.2 _ z)))

theorem det_reduce_sl_eq_one (N : ℕ) (g : SL(2, ℤ)) : (reduceMod N g.1).det = 1 :=
  ((Int.castRingHom (ZMod N)).map_det g.1).symm.trans (by rw [g.2, map_one])

theorem reduceMod_mul (N : ℕ) (X Y : EntrywiseBound) : reduceMod N (X * Y) = reduceMod N X * reduceMod N Y := Matrix.map_mul (f := Int.castRingHom _)

theorem fricke_zero_eq_frame_product (P : SixthRootPoint) (N : ℕ) (a : Fin 2 → ZMod N) : frickeFunction 0 N a P.τ = P.c₄ * P.c₆ * P.x N a := by
  have := u_ne_zero P
  simp only [frickeFunction, SixthRootPoint.c₄, SixthRootPoint.c₆, SixthRootPoint.x, ← P.u_pow_six]
  field_simp

theorem isPrimitiveRoot_rootOfUnity2 (N : ℕ) [NeZero N] : IsPrimitiveRoot (rootOfUnity N) N := by
  have h := ZMod.stdAddChar_coe (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [rootOfUnity, h]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem rel (n₄ : P.c₄ ≠ 0) (hSummable : P.c₆ ≠ 0) (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) (N : ℕ) [NeZero N]
    (hNPos4 : 1 < N) : ∃ M, GaloisTorsionMatrix σ P P' N M ∧ σ (rootOfUnity N) = rootOfUnity N ^ M.det.val := by
  have : Fact (1 < N) := ⟨hNPos4⟩
  obtain ⟨i, iN, co, hRootPow⟩ := ((isPrimitiveRoot_rootOfUnity2 N).isPrimitiveRoot_iff).1 ((isPrimitiveRoot_rootOfUnity2 N).map_of_injective σ.injective)
  obtain ⟨s, hsEq⟩ := (ZMod.isUnit_iff_coprime i N).2 co
  have hs : σ (rootOfUnity N) = rootOfUnity N ^ (s : ZMod N).val := by rw [hsEq, ZMod.val_cast_of_lt iN, hRootPow]
  let ι := {a : Fin 2 → ZMod N // a ≠ 0}
  let : MulAction SL(2, ℤ) ι :=
    { smul g a := ⟨reduceMod N g.1 *ᵥ a.1, mulVec_ne_zero_of_det_unit (by simp [det_reduce_sl_eq_one]) a.2⟩
      one_smul a := Subtype.ext (show reduceMod N (1 : SL(2, ℤ)).1 *ᵥ a.1 = a.1 by simp)
      mul_smul g h a := Subtype.ext (show reduceMod N (g.1 * h.1) *ᵥ a.1 = reduceMod N g.1 *ᵥ reduceMod N h.1 *ᵥ a.1 by
        rw [reduceMod_mul, mulVec_mulVec]) }
  let D : (ZMod N)ˣ → ι → ι := fun t a => ⟨!![t.1, 0; 0, 1] *ᵥ a.1, mulVec_ne_zero_of_det_unit (by simp) a.2⟩
  have hInvCancel : ∀ t a, D t⁻¹ (D t a) = a := fun t a => Subtype.ext (by
    simp only [D, mulVec_mulVec, mul_fin_two]; simp [← one_fin_two])
  let l : ι ≃ ι := ⟨D s, D s⁻¹, hInvCancel s, fun a => hInvCancel s⁻¹ a⟩
  choose β m ex using fun a : ι => Modular2.fricke_integral_expansion 0 N a.1 a.2
  let f : (⊤ : Subfield ℂ) →+* ℂ := (σ : ℂ →+* ℂ).comp (Subfield.subtype _)
  obtain ⟨σ', e'⟩ := Modular2.exists_cyclotomic_aut_of_embedding (p := N) ⊤ (fun _ _ => trivial) f
  obtain ⟨g, hg⟩ := Modular2.exists_sl2_matching_conjugate_values (orbit_polynomial_integral exists_polynomial_in_j)
    j_invariant_full_properties.2.2.2.2.1
    (fun (a : ι) τ => frickeScale 0 N * frickeFunction 0 N a.1 τ) (fun a k => ⟨β a k, m a k⟩) N ex
    (fun g a τ => congrArg _ (Modular2.fricke_invariance 0 N g a.1 τ)) σ' l
    (fun a k => Subtype.ext ((e' _ _).symm.trans (Modular2.fricke_galois_action 0 N a.1 s σ _ _ a.2 s.isUnit hs (ex a)
      (by convert ex (l a); ext j; fin_cases j <;> simp [l, D, dotProduct]) k)))
    ⊤ (fun _ _ => trivial) f e' P.τ P'.τ (fun _ => trivial) trivial
    (show modularJ P'.τ = σ (modularJ P.τ) by rw [eq_of_valuation_le, eq_of_valuation_le, map_pow, h₄])
  have d : (!![s.1, 0; 0, 1] * reduceMod N (g⁻¹).1).det = s := by rw [det_mul, det_reduce_sl_eq_one]; simp
  refine ⟨!![s.1, 0; 0, 1] * reduceMod N (g⁻¹).1, ⟨h₄, h₆, by rw [d]; exact s.isUnit, fun a a0 => ?_⟩, by rwa [d]⟩
  have k := hg (g⁻¹ • (⟨a, a0⟩ : ι))
  simp only [smul_inv_smul] at k
  change σ (_ * frickeFunction 0 N a P.τ) = _ * frickeFunction 0 N (_ *ᵥ reduceMod N (g⁻¹).1 *ᵥ a) P'.τ at k
  rw [fricke_zero_eq_frame_product, fricke_zero_eq_frame_product, mulVec_mulVec, ← h₄, ← h₆] at k
  simpa [frickeScale, n₄, hSummable, NeZero.ne N, map_ofNat] using k

theorem int_eq_of_all_reductions_eq {a b : ℤ} (h : ∀ N : ℕ, 1 < N → (a : ZMod N) = b) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h ((b - a).natAbs + 2) (by omega))
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)
  omega

theorem conj : GaloisConjugateTorsion := fun σ P => ⟨by
  obtain ⟨τ, h⟩ := j_invariant_full_properties.1.1 (σ (modularJ P.τ))
  obtain ⟨P', -, k⟩ := exists_frame_of_conjugate_j h.symm
  exact ⟨P', k⟩, fun P' c h₄ h₆ => ⟨fun X h => by
  have i₄ : σ.symm P'.c₄ = P.c₄ := by simp [← h₄]
  have i₆ : σ.symm P'.c₆ = P.c₆ := by simp [← h₆]
  obtain ⟨X', h', k⟩ := exists_conjugate_isogeny h i₄ i₆ i₄ i₆
  obtain ⟨n, rfl⟩ := c X' h'
  have s : ∀ N : ℕ, 1 < N → ∃ t : ZMod N, reduceMod N X = t • 1 := fun N hNPos4 => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, -⟩ := rel (by simp [← h₄, (invariants_ne_zero_of_noCM c).1]) (by simp [← h₆, (invariants_ne_zero_of_noCM c).2]) i₄ i₆ N hNPos4
    have u := (isUnit_iff_isUnit_det M).2 r.2.2.1
    have e : reduceMod N (n • 1) = (n : ZMod N) • 1 := by
      ext i j; simp only [map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    rcases k N M M hNPos4 r r with k | k <;> rw [e] at k
    · exact ⟨n, u.mul_left_cancel (by simpa using k.symm)⟩
    · exact ⟨-n, u.mul_left_cancel (by simpa using (neg_eq_iff_eq_neg.2 k).symm)⟩
  refine ⟨X 0 0, Matrix.ext fun i j => int_eq_of_all_reductions_eq fun N hNPos4 => ?_⟩
  obtain ⟨t, e⟩ := s N hNPos4
  have e := fun i j => congrFun (congrFun e i) j
  simp only [map_apply] at e
  fin_cases i <;> fin_cases j <;> simp [e], rel (invariants_ne_zero_of_noCM c).1 (invariants_ne_zero_of_noCM c).2 h₄ h₆⟩⟩

theorem affine_compatible_mul3 {Y : EntrywiseBound} {τ₁ τ₂ τ₃ : ℍ} (hX : IsMobiusTransform X τ₂ τ₃) (hY : IsMobiusTransform Y τ₁ τ₂) : IsMobiusTransform (X * Y) τ₁ τ₃ := by
  refine ⟨by rw [det_mul]; exact mul_pos hX.1 hY.1, ?_⟩
  simp only [mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((X 0 0 : ℂ) - X 1 0 * τ₃) * hY.2 + ((Y 1 0 : ℂ) * τ₁ + Y 1 1) * hX.2

theorem non_cm_of_affine_compatible2 {τ' : ℍ} (c : WithoutComplexMultiplication2 τ) (h : IsMobiusTransform X τ τ') : WithoutComplexMultiplication2 τ' := fun Y y => by
  have a : IsMobiusTransform X.adjugate τ' τ :=
    ⟨by simpa [det_adjugate] using h.1, by simp [adjugate_fin_two]; linear_combination -h.2⟩
  obtain ⟨k, e⟩ := c _ (affine_compatible_mul3 a (affine_compatible_mul3 y h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : EntrywiseBound) := by
    have := congrArg (X * · * X.adjugate) e
    simpa only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_comm k] using this
  rw [smul_right_inj h.1.ne'] at e2
  have hEntryEq := fun i j => congrFun (congrFun e2 i) j
  refine ⟨Y 0 0, (smul_right_inj h.1.ne').1 ?_⟩
  rw [e2, smul_smul]
  simpa using congrArg (· • (1 : EntrywiseBound)) (hEntryEq 0 0).symm

theorem conjugate_matrix_transport : GaloisTransportOfMatrices := fun σ P Q P' Q' X c h hPEq hQJMap => by
  obtain ⟨P₁, hPOneFrame, p₄, p₆⟩ := exists_frame_of_conjugate_j hPEq
  obtain ⟨Q₁, hQOneFrame, hQc4, hQOneSpec4⟩ := exists_frame_of_conjugate_j hQJMap
  obtain ⟨X', h', k⟩ := exists_conjugate_isogeny h p₄ p₆ hQc4 hQOneSpec4
  have hCNeZero := invariants_ne_zero_of_noCM c
  have hNonCmCNeZero := invariants_ne_zero_of_noCM (non_cm_of_affine_compatible2 c h)
  have s : ∀ N : ℕ, 1 < N → ∃ M M' : ModMatrix N, IsUnit M'.det ∧ M.det = M'.det ∧
      (reduceMod N X' * M = M' * reduceMod N X ∨ reduceMod N X' * M = -(M' * reduceMod N X)) := fun N hNPos4 => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, d⟩ := rel hCNeZero.1 hCNeZero.2 p₄ p₆ N hNPos4
    obtain ⟨M', r', d'⟩ := rel hNonCmCNeZero.1 hNonCmCNeZero.2 hQc4 hQOneSpec4 N hNPos4
    exact ⟨M, M', r'.2.2.1, ZMod.val_injective N ((isPrimitiveRoot_rootOfUnity2 N).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (d.symm.trans d')), k N M M' hNPos4 r r'⟩
  refine ⟨X', hPOneFrame ▸ hQOneFrame ▸ h', int_eq_of_all_reductions_eq fun N hNPos4 => ?_, fun pr n Y e => ?_, fun N M M' hNPos4 r r' => ?_⟩
  · obtain ⟨M, M', u, d, e⟩ := s N hNPos4
    have hMapDet : ∀ Z : EntrywiseBound, (reduceMod N Z).det = Z.det := fun Z => ((Int.castRingHom (ZMod N)).map_det Z).symm
    refine u.mul_left_cancel ?_
    rcases e with e | e <;> simpa [det_neg, hMapDet, d, mul_comm] using congrArg det e
  · by_contra nu
    have n0 : n ≠ 0 := by rintro rfl; simpa [e] using h'.1
    obtain ⟨M, M', u, -, r⟩ := s n.natAbs (by rw [Int.isUnit_iff] at nu; omega)
    have z : reduceMod n.natAbs X' = 0 := by
      ext i j; simp [e, -zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd n n.natAbs).2 (by simp)]
    have z' : reduceMod n.natAbs X = 0 := ((isUnit_iff_isUnit_det M').2 u).mul_left_cancel (by
      rcases r with r | r <;> simpa [z] using r.symm)
    choose Z hDataZ using fun i j => Int.natAbs_dvd.1
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) n.natAbs).1 (congrFun (congrFun z' i) j))
    exact nu (pr n (of Z) (Matrix.ext hDataZ))
  · obtain rfl := frame_eq_of_invariants (by simp [← p₄, hCNeZero.1]) (by simp [← p₆, hCNeZero.2]) hPOneFrame (p₄.symm.trans r.1) (p₆.symm.trans r.2.1)
    obtain rfl := frame_eq_of_invariants (by simp [← hQc4, hNonCmCNeZero.1]) (by simp [← hQOneSpec4, hNonCmCNeZero.2]) hQOneFrame (hQc4.symm.trans r'.1) (hQOneSpec4.symm.trans r'.2.1)
    exact k N M M' hNPos4 r r'

end LargeGaloisImages.C
