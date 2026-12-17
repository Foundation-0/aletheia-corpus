/- Reading edition
Proves that arithmetic uniformization data transports along ring maps, that the p-power
weight diagonal commutes with graded automorphisms, lower triangularity facts, and that p
lies in every maximal ideal.
-/

import P.PureShimura.F.FrobeniusEquivariantLatticeAutomorphismLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open FiniteGrowthAlgebra (G TaggedSlotIndex IsGoodRing)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : SquareMatrix n A}
variable {m : ℕ} {R : Type} [CommRing R] {φ : A →+* A} {u u' : SquareMatrix n A}

theorem uniformization_map3 {a : LocalAlgebraicChart n m R} {ψ : B →+* B} {x : R →+* A} (h : IsLiftCompatible p H a φ x g) (f : A →+* B) (e : f.comp φ = ψ.comp f) :
    IsLiftCompatible p H a ψ (f.comp x) (g.map f) := by
  obtain ⟨Y, ⟨h1, q, h2, h3⟩, rfl⟩ := h
  rw [IsLiftCompatible, ← RingHom.comp_assoc x f ψ, ← e]
  refine ⟨Y.map f, ⟨fun r => Set.mem_of_eq_of_mem (map_sub f _ _).symm (pm f (h1 r)), fun J => f (q J), fun J => by simpa using congrArg f (h2 J),
    fun k => (h3 k).mono fun N h i j => ?_⟩, Matrix.map_mul⟩
  simpa [Matrix.sum_apply] using AuxiliaryHypothesis.map_mem_pow_of_le_comap (pm f) (h i j)
theorem eq_of_mul_right_eq (d : IsUnit u.det) (e : g * u = g' * u) : g = g' := ((isUnit_iff_isUnit_det _).2 d).mul_right_cancel e
theorem map_ad3 (d : right2 A) (x : Vec2 n A) : (ad H.L A x).map d = ad H.L A (d ∘ x) := Matrix.ext fun i j => by
  simp [ad_apply_eq_sum, mul_comm]
theorem exists_logDerivative_ad (γ : IsGoodRing H A) (a : isAutomorphismMatrix H.L g) (d : right2 A) : ∃ y, g⁻¹ * g.map d = ad H.L A y := γ.toTaggedIndex.tripleUltrafilter fun i => by
  have v := bounded_det2 (supported_top_iff_automorph.2 a)
  have z : d ∘ (Pi.single i 1 : Vec2 n A) = 0 := funext fun j => by by_cases e : j = i <;> simp [e]
  have y : d ∘ (g *ᵥ Pi.single i 1) = g.map d *ᵥ Pi.single i 1 := funext fun j => by simp
  have := congrArg (·.map d) (a.2 (Pi.single i 1))
  simp only [derivation_map_mul, map_ad3, z, y, L.ad_zero, mul_zero, add_zero] at this
  rw [← mulVec_mulVec, L.harm.ad_mulVec_eq_conj (nonsing_inv (supported_top_iff_automorph.2 a)).1.2 (nonsing_inv_mul _ v), mul_assoc, mul_assoc, this,
    L.harm.ad_mulVec_eq_conj a.2 (mul_nonsing_inv _ v), mul_add, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ v, add_sub_cancel_right]
theorem exists_extension_chart (γ : IsGoodRing H A) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {b : LocalAlgebraicChart n m A} (o : b.withinBounds p H μ ⊤)
    (ch : ∀ (x : A →+* A) (d : right2 A) f, d (x f) = ∑ i, x (b.d i f) * d (x (b.t i))) (a : isAutomorphismMatrix H.L g) (f : isWeightTriangular H μ g)
    (wn : HasIndexFactorization p H μ ⊤ g') (e : Intertwining2 b.φ b.G g' g) : ∃ A', LocalAlgebraicChart.withinBounds p H μ ⊤ ⟨b.t, b.d, A', b.φ, g'⟩ ∧
      ∀ (x : A →+* A) d, isGaugeCompatible H b ⟨b.t, b.d, A', b.φ, g'⟩ d x x (g.map x) := by
  have v := bounded_det2 (supported_top_iff_automorph.2 a)
  choose y hy using fun i => exists_logDerivative_ad γ a (b.d i)
  have E : ∀ i, g.map (b.d i) + g * ad H.L A (b.A i) = ad H.L A (g *ᵥ (y i + b.A i)) * g := fun i => by
    rw [← a.2, L.ad_add, ← hy, mul_add, mul_nonsing_inv_cancel_left _ _ v]
  have hMappedGCondition : ∀ (x : A →+* A) d, isGaugeCompatible H b ⟨b.t, b.d, fun i => g *ᵥ (y i + b.A i), b.φ, g'⟩ d x x (g.map x) := fun x d => by
    have : (g.map x).map d = ∑ j, d (x (b.t j)) • (g.map (b.d j)).map x := Matrix.ext fun r s => by
      rw [Matrix.sum_apply]; exact (ch x d _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    rw [isGaugeCompatible, this, L.ad_sum, L.ad_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map x) (E j)
    simp only [Matrix.map_add _ (map_add x), Matrix.map_mul, ← ad_map_ringHom] at this
    rw [L.ad_smul, L.ad_smul, mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  refine ⟨fun i => g *ᵥ (y i + b.A i), ⟨o.pad, o.intervalProjection2, o.dt, fun _ _ _ => trivial, fun i j => congrFun (sub_eq_zero.1 (γ.toTaggedIndex.inj
    (y := b.d i ∘ (g *ᵥ (y j + b.A j)) - b.d j ∘ (g *ᵥ (y i + b.A i)) - _) ?_)), ?_, fun i => eq_of_mul_right_eq v ?_, wn⟩, hMappedGCondition⟩
  · rw [L.ad_sub, L.ad_sub, L.ad_bracket_eq_commutator, ← map_ad3, ← map_ad3, sub_eq_zero]
    refine eq_of_mul_right_eq v (integrability_commutator (fun x => sub_eq_zero.1 ((Derivation.commutator_apply x).symm.trans ((ch (.id A) _ x).trans
      (Finset.sum_eq_zero fun r _ => ?_)))) (E i) (E j) ?_)
    · simp [Derivation.commutator_apply, o.dt, apply_ite (b.d i), apply_ite (b.d j)]
    · rw [map_ad3, map_ad3, ← L.ad_bracket_eq_commutator, ← L.ad_sub]; exact congrArg _ (funext (o.hgIntegrable i j))
  · obtain ⟨ε, hε⟩ := o.hsCompat
    have hReindexedSum : ∀ (x : Vec2 n A) j, ∑ r, g (ε j) (ε r) * x (ε r) = ∑ s, g (ε j) s * x s := fun x j =>
      Fintype.sum_of_injective (fun r => (ε r).1) (Subtype.val_injective.comp ε.injective) _ _ (fun s z => by
        rw [f _ s ((ε j).2.1.trans_lt (lt_of_le_of_ne (abs_le.1 (w s)).1 fun t =>
          z ⟨ε.symm ⟨s, t.symm, trivial⟩, by simp⟩)), zero_mul]) fun _ => rfl
    have : (of fun i j => (g *ᵥ (y i + b.A i)) (ε j).1) = (of fun i j => b.A i (ε j).1) * (of fun i j => g (ε i) (ε j))ᵀ :=
      Matrix.ext fun i j => (hReindexedSum _ j).symm.trans (Finset.sum_congr rfl fun r _ => by
        have hAdMem : ad H.L A (y i) ∈ TaggedSlotIndex H A (nonnegDotSubmonoid μ) := by
          rw [← hy]
          exact mem_subfamily_iff.2 (isWeightTriangular_iff_subFamily.1 (isWeightTriangular_mul (inv10 f v) fun r s z => (congrArg (b.d i) (f r s z)).trans (map_zero _)))
        rw [Pi.add_apply, γ.toTaggedIndex.apply_eq_zero_of_ad_mem hAdMem (i := ε r) fun z => absurd (le_of_le_of_eq z (ε r).2.1 : (0 : ℤ) ≤ -1) (by omega), zero_add]
        exact mul_comm _ _)
    refine ⟨ε, (congrArg (fun M => IsUnit (det M)) this).mpr ?_⟩
    rw [det_mul, det_transpose]
    refine hε.mul (isUnit_det_of_right_inverse (B := of fun i j => g⁻¹ (ε i) (ε j))
      (Matrix.ext fun i j => (hReindexedSum (g⁻¹ · (ε j)) i).trans ((congrFun₂ (mul_nonsing_inv g v) _ _).trans ?_)))
    simp [one_apply, Subtype.val_inj]
  · show (g'.map (b.d i) + g' * ad H.L A (g *ᵥ (y i + b.A i))) * g = _ * g' * g
    rw [← mul_left_gauge (E i), mul_assoc _ g' g, show g' * g = _ from e, mul_left_gauge (o.flat i), ← mul_assoc]
    exact congrArg (· * b.G) (hMappedGCondition b.φ (b.d i))

theorem weight_diagonal_commute (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g) : hCofWeight p H μ A * g = g * hCofWeight p H μ A := Matrix.ext fun i j => by
  rw [hCofWeight, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : g i j = 0
  · rw [z, zero_mul, zero_mul]
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (mem_kernel_lattice_iff.1 (a.2 i j z)))]
theorem lowerTriangular_of_automorphism (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g) : isWeightTriangular H μ g := isWeightTriangular_iff_subFamily.2 fun i j z => (mem_kernel_lattice_iff.1 (a.2 i j z)).ge
theorem weight_diagonal_lowerTriangular : isWeightTriangular H μ (hCofWeight p H μ A) := isWeightTriangular_iff_subFamily.2 (diagonal_weightSupported (zero_mem _) _)
theorem subfamily_of_twisted_relation (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : TorsionApproximation p A) (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u) (a' : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u') (f : isWeightTriangular H μ g)
    (e : Intertwining2 φ (hCofWeight p H μ A * u) (hCofWeight p H μ A * u') g) : SubFamily H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g := by
  have e' : hCofWeight p H μ A * g = u'⁻¹ * (g.map φ * u) * hCofWeight p H μ A := by
    rw [mul_assoc, mul_assoc, ← weight_diagonal_commute a, ← e, weight_diagonal_commute a', mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det2 a')]
  have : ∀ N, g.map (mk (span {(p : A) ^ N})) ∈ TaggedSlotIndex H _ (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) := fun N => by
    induction N with
    | zero => exact fun _ _ _ => Ideal.Quotient.eq_zero_iff_mem.2 (by simp)
    | succ N ih =>
      have x : (u'⁻¹ * (g.map φ * u)).map (mk (span {(p : A) ^ N})) ∈ TaggedSlotIndex H _ (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        refine FiniteGrowthAlgebra.mul_mem_graded_of_add_mem (mem_subfamily_iff.2 (map_ringHom2 (nonsing_inv a') _).2) (FiniteGrowthAlgebra.mul_mem_graded_of_add_mem (S := FiniteGrowthAlgebra.hPrimeCase ⊤ μ) (fun i j z => ?_) (mem_subfamily_iff.2 (map_ringHom2 a _).2)
          fun _ x _ => add_mem x) fun _ x _ => add_mem x
        exact Ideal.Quotient.eq_zero_iff_dvd _ _ |>.2 (by simpa using map_dvd φ ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (ih i j z)))
      refine fun i j z => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ?_
      rcases lt_or_gt_of_ne fun t : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ => z (mem_kernel_lattice_iff.2 (by rw [sub_dotProduct, t, sub_self])) with t | t
      · rw [f i j t]; exact dvd_zero _
      obtain ⟨s, hs⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (x i j z)
      obtain ⟨r, hr⟩ : ∃ r, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + r + 1 :=
        Nat.exists_eq_add_of_lt (by have := (abs_le.1 (w i)).2; omega)
      have := congrFun₂ e' i j
      rw [hCofWeight, diagonal_mul, mul_diagonal, hs, hr] at this
      exact ⟨s * p ^ r, (P.1.pow _).left (this.trans (by ring))⟩
  exact mem_subfamily_iff.1 fun i j z => weightedProductSum P fun N => this N i j z
theorem natCast_mem_maximal (P : TorsionApproximation p A) {M : Ideal A} (h : M.IsMaximal) : (p : A) ∈ M := Ideal.mem_sInf.1 (base_scale_input P) ⟨bot_le, h⟩
theorem exists_frobenius_fixed_congr (hp : p.Prime) (hc : c < p) (κ : isDefinedAtLevel H c) (σ : B →+* B) (Q : TorsionApproximation p B) (m : (pIdeal p B).IsMaximal) (j : B →+* A) (P : TorsionApproximation p A)
    (q : (pIdeal p A).IsPrime) (a : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g) (o : isFiberwiseGroupValued H g) {z : SquareMatrix n ℤ} (e : tailComplementSum p (k + 1) g (z.map (Int.castRingHom A))) :
    ∃ g' ∈ frobeniusFixedGroup H μ σ, tailComplementSum p (k + 1) g (g'.map j) := by
  obtain ⟨P₀, s⟩ := fixed_subring_regular_complete σ Q.1 Q.2
  have γ := (κ.std_properties _ (factorial_isUnit_of_lt_prime hp hc (base_scale_input P₀))).1
  let τ := j.comp (σ.eqLocus (.id B)).subtype
  have hMapIntCast : (z.map (Int.castRingHom _)).map τ = z.map (Int.castRingHom A) := Matrix.ext fun _ _ => map_intCast τ _
  obtain ⟨x, b, e'⟩ := exists_automorphism_lift_of_mod (Λ := FiniteGrowthAlgebra.hPrimeCase ⊤ μ) (k := k) (g := z.map (Int.castRingHom _)) γ P₀ ((automorphism_equations_zero_iff (γ.map (mk _))).1 fun t => by
    have := (automorphism_equations_zero_iff ((γ.map τ).map (mk _))).2 (iff_map_mk_eq.1 e ▸ map_ringHom2 a _) t
    rw [automorphism_equations_map, ← hMapIntCast, automorphism_equations_map] at this
    rw [automorphism_equations_map]
    exact Matrix.ext fun r r' => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (s _ _ (pow_dvd_of_map_pow_dvd (f := j) m q.ne_top P.1 _ _
      ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrFun₂ this r r')))))
  have e2 : tailComplementSum p (k + 1) g (x.map τ) := trans10 e (hMapIntCast ▸ symm14 (map23 e' τ))
  have : IsLocalRing B := .of_unique_max_ideal ⟨_, m, fun M h =>
    (m.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_maximal Q h))).symm⟩
  have v := factorial_isUnit_of_lt_prime hp hc (base_scale_input Q)
  obtain ⟨F, _, _, f, hf⟩ := exists_algClosed_ker_eq _ q
  have b' := map_ringHom2 b (σ.eqLocus (.id B)).subtype
  refine ⟨_, ⟨level2 (κ.std_properties B v).1 (κ.std_properties B v).2 (κ.loc B v _ b'.1 F (f.comp j) ?_) b', Matrix.ext fun r r' => (x r r').2⟩, e2⟩
  have := o.2 F f
  rwa [map_eq_of_congr_succ_char_p e2 ((map_natCast f p).symm.trans (hf.ge (Ideal.mem_span_singleton_self _)))] at this
theorem exists_idempotent_detecting (hp : p.Prime) (hc : c < p) (κ : isDefinedAtLevel H c) (P : TorsionApproximation p A) (a : isAutomorphismMatrix H.L g) {ε : Fin m → A}
    (o : CompleteOrthogonalIdempotents ε) (q : ∀ i, (span {(p : A), 1 - ε i}).IsPrime) : ∃ η : A, η * η = η ∧
      ∀ (F : Type) [Field F] (f : A →+* F), (f η ≠ 0 → g.map f ∈ G H ⊤ ⊤) ∧ ((p : F) = 0 → g.map f ∈ G H ⊤ ⊤ → f η ≠ 0) := by
  classical
  have v := factorial_isUnit_of_lt_prime hp hc (base_scale_input P)
  let s := Finset.univ.filter fun i => ∃ (F : Type) (_ : Field F) (f : A →+* F), (p : F) = 0 ∧ f (ε i) ≠ 0 ∧ g.map f ∈ G H ⊤ ⊤
  have t : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f (ε i) ≠ 0 → f (1 - ε i) = 0 := fun f i z =>
    (mul_eq_zero.1 (by rw [← map_mul, (o.idem i).mul_one_sub_self, map_zero])).resolve_left z
  have t' : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f p = 0 → f (1 - ε i) = 0 → span {(p : A), 1 - ε i} ≤ RingHom.ker f :=
    fun f i x y => Ideal.span_le.2 (Set.pair_subset x y)
  refine ⟨∑ i ∈ s, ε i, o.isIdempotentElem_sum, fun F _ f => ⟨fun z => ?_, fun z h e => ?_⟩⟩
  · obtain ⟨i, hi, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum f ε s ▸ z)
    obtain ⟨F₀, _, f₀, x1, hFilterCondition, hFilterBound⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime f).ne_top
    obtain ⟨F₁, _, _, f₁, rfl⟩ := exists_algClosed_ker_eq M hM.isPrime
    exact κ.paired_common_condition_proof v a (RingHom.ker_isPrime f) le (fun _ => id)
      (κ.paired_common_condition_proof v a (q i) (t' f₀ ((map_natCast f₀ p).trans x1) (t f₀ hFilterCondition)) (t' f₁ (natCast_mem_maximal P hM) (le (t f z))) hFilterBound)
  · obtain ⟨i, -, x⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => f (ε i))
      (by rw [← map_sum, o.complete, map_one]; exact one_ne_zero)
    exact x (by rw [← o.mul_sum_of_mem (s := s) (Finset.mem_filter.2 ⟨Finset.mem_univ i, F, _, f, z, x, h⟩), map_mul, e, mul_zero])

end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
