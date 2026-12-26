/- Reading edition
Shows that ring homomorphisms out of valuation-integral subrings preserve polynomial
relations, then derives a uniform modulus N ≤ 2^(Y^c) such that values U at distinct
indices stay separated modulo every valuation ideal.
-/

import P.PureShimura.H.HeightBoundedAlgebraicElements
import P.PureShimura.G.GaloisThetaConjugation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.SpecializationSeparation
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 PureShimura2.H.HeightBoundedAlgebraics PureShimura2.H.ConjugateThetaCoordinates PureShimura2.Datum2
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness
open Siegel2.F (embed2)
variable {τ K F : Type} [Field K] [Field F] {A : Subring K}

theorem pow_const3 {f : ℕ → ℕ} (k : ℕ) (h : Height3.encodedChartWitness f) : Height3.encodedChartWitness fun X => f X ^ k := Siegel2.FrobeniusProjectiveFiltration.encodedChartWitness.pow k h
theorem val_eval2_eq_zero (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) {p : Polynomial (MvPolynomial τ ℤ)}
    (e : p.eval₂ (intPolyEval w) a = 0) : p.eval₂ (intPolyEval fun i => val φ (w i)) (val φ a) = 0 := by
  have m : ∀ k, intPolyEval w (p.coeff k) ∈ A := fun k => aeval_mem A hw _
  rw [← val_zero2 φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, val_sum12 φ _ fun k _ => mul_mem (m k) (pow_mem ha k)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [val_mul52 φ (m k) (pow_mem ha k), valuation_pow2 φ ha]; exact congrArg (· * _) (val_aeval6 φ hw _).symm
theorem val_mem_adjoin_of_mem (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) (h : a ∈ integralHull w) :
    val φ a ∈ integralHull fun i => val φ (w i) :=
  let ⟨p, m, e⟩ := mem_integral_hull_iff_integral.1 h
  mem_integral_hull_iff_integral.2 ⟨p, m, val_eval2_eq_zero φ hw ha e⟩
theorem val_comp {F' : Type} [Field F'] (φ : A →+* F) (s : F →+* F') (a : K) : val (s.comp φ) a = s (val φ a) := by
  unfold val; split_ifs <;> simp
theorem isUnit_of_dvd2 {O : ValuationSubring K} {a N : ℕ} (d : a ∣ N) (h : O.valuation (N : K) = 1) : O.valuation (a : K) = 1 := by
  obtain ⟨b, rfl⟩ := d
  have := fun n : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O n)
  rw [Nat.cast_mul, map_mul] at h
  exact (this a).antisymm (h.ge.trans (mul_le_of_le_one_right' (this b)))
theorem prod_le_two_pow_card_mul {ι : Type*} [Fintype ι] {N : ι → ℕ} {Y : ℕ} (h : ∀ i, N i ≤ 2 ^ Y) : ∏ i, N i ≤ 2 ^ (Fintype.card ι * Y) := by
  rw [pow_mul']; exact Finset.prod_le_pow_card _ _ _ fun i _ => h i
theorem trivial_of_quartic_vanish {ι : Type*} [Finite ι] {α : ℕ → Type} {P : ι → ∀ Y, α Y → ℕ → Prop}
    (h : ∀ i, ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ P i Y a N) :
    ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ i, ∃ N', N' ∣ N ∧ P i Y a N' := by
  have := Fintype.ofFinite ι
  choose c h using h
  obtain ⟨e, he⟩ := (Height3.encodedChartWitness.const (Fintype.card ι)).mul (pow_const3 (Finset.univ.sup c) Height3.encodedChartWitness.id2)
  refine ⟨e, fun Y a hY => ?_⟩
  choose N n0 n1 neg_one_zpow_mul_self3 using fun i => h i Y a hY
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => n0 i, le_two_pow_of_le_of_exponent_le (prod_le_two_pow_card_mul fun i => le_two_pow_of_le_of_exponent_le (n1 i) (Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (Finset.mem_univ i)))) (he Y hY), fun i => ⟨_, Finset.dvd_prod_of_mem N (Finset.mem_univ i), neg_one_zpow_mul_self3 i⟩⟩

variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m l Y : ℕ} {c₀ : Fin (C.r 3)} {p x : Vec2 D.n ℝ}
abbrev zetaThetaCoord (C : D.ThetaFamilyData) (ζ : ℂ) (c₀ : Fin (C.r 3)) (x : Vec2 D.n ℝ) (o : Option (Fin (C.r 3))) : ℂ := o.elim ζ (embed2 (C.θ 3) c₀ x)
theorem map_aeval8 (j : K →+* F) (w : τ → K) (f : MvPolynomial τ ℤ) : j (aeval w f) = aeval (fun i => j (w i)) f :=
  RingHom.congr_fun (ringHom_ext' (f := j.comp (intPolyEval w)) (g := intPolyEval fun i => j (w i)) (RingHom.ext_int _ _) fun i => by simp [intPolyEval]) f
theorem spec (hm : SlotPermutationRigidity) (hz : zFamily C ζ) (Λ : BoxOutputIndex C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0)
    (j : K →+* ℂ) {ξ : _ → K} {V : _ → K} (h1 : ∀ o, j (ξ o) = zetaThetaCoord C ζ c₀ p o) (h2 : ∀ a, j (V a) = Λ.U c₀ p a) (φ : A →+* ℂ) (m1 : ∀ o, ξ o ∈ A)
    (rho_inv_mul_rho : ∀ a, V a ∈ A) (h : ∀ o, val φ (ξ o) = zetaThetaCoord C ζ c₀ x o) : ∃ g, ∀ a, val φ (V a) = Λ.slotDegree g (Λ.U c₀ x) a := by
  refine (hm D C ζ hz m l Y Λ c₀ p hp x hx (fun a => val φ (V a)) p0 x0 fun f e => ?_).imp fun g => congrFun
  have z : aeval (Sum.elim ξ V) f = 0 := j.injective (by
    rw [map_aeval8, map_zero, ← e]; congr 2; funext i; cases i <;> simp [h1, h2])
  rw [← val_zero2 φ, ← z, val_aeval6 φ (Sum.forall.2 ⟨m1, rho_inv_mul_rho⟩)]
  congr 2; funext i; cases i <;> simp [h]
theorem exists_bounded_poly_lift [IsAlgClosed K] (Λ : BoxOutputIndex C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (j : K →+* ℂ) {u : _ → K}
    (h1 : ∀ c, j (u c) = embed2 (C.θ 3) c₀ p c) : ∃ (q : _) (V : _ → K), IsBoundedMonic q Y ∧ ∀ a, j (V a) = Λ.U c₀ p a ∧ q.eval₂ (intPolyEval u) (V a) = 0 := by
  obtain ⟨q, hqSmall, hqBound⟩ := Λ.small c₀
  have e : j.comp (intPolyEval u) = intPolyEval (embed2 (C.θ 3) c₀ p) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [intPolyEval, h1]
  choose V hV using fun a => (IsAlgClosed.splits (q.map (intPolyEval u))).mem_range_of_isRoot (hqSmall.1.map _).ne_zero (i := j)
    (x := Λ.U c₀ p a) (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, e]; exact hqBound p hp p0 a)
  exact ⟨q, V, hqSmall, fun a => ⟨hV a, j.injective (by rw [Polynomial.hom_eval₂, e, hV, map_zero]; exact hqBound p hp p0 a)⟩⟩
theorem eq_of_forall_U_eq (Λ : BoxOutputIndex C ζ m l Y) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0) {ω ω'} (h : ∀ a, Λ.U c₀ x (a, ω) = Λ.U c₀ x (a, ω')) : ω = ω' :=
  Λ.sep x hx _ _ fun a => (div_left_inj' (pow_ne_zero _ x0)).1 (h a)

theorem uniform_separation_modulus (hm : SlotPermutationRigidity) (bound_of_combined_polynomial_families : PolynomialGrowthBound2) (hz : zFamily C ζ) (m : ℕ) (G : ControlAssignment (Option (Option (Fin (C.r 3))))) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = zetaThetaCoord C ζ c₀ x o) : ∃ c : ℕ, ∀ Y (Λ : Σ l, BoxOutputIndex C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : integralClosureSubring G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = zetaThetaCoord C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← map_aeval8, e, map_zero]
  obtain ⟨q, c1, hq, eq⟩ := exists_poly_eval_eq_zero fun c => G.int (some (some c))
  obtain ⟨c2, bound_of_combined_polynomial_families⟩ := bound_of_combined_polynomial_families G.n
  have y := (Height3.encodedChartWitness.id2.add (Height3.encodedChartWitness.const c1)).add (Height3.encodedChartWitness.const G.M)
  obtain ⟨e, he⟩ := (Height3.encodedChartWitness.const G.M).add ((Height3.encodedChartWitness.id2.mul Height3.encodedChartWitness.id2).mul (pow_const3 c2 (((Height3.encodedChartWitness.const (m + 2)).add
    ((polyGrowth_combinedBound (polyGrowth_combinedBound y)).add (Height3.encodedChartWitness.const 1))).add (pow_const3 m (pow_const3 2 (Height3.encodedChartWitness.mul (pow_const3 (Fintype.card (Fin (C.r 3)))
      ((Height3.encodedChartWitness.const (G.n ^ G.n)).mul y)) y))))))
  refine ⟨e, fun Y ⟨l, Λ⟩ hY => ?_⟩
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := exists_bounded_poly_lift Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := exists_finset_bounding_root_diffs G.bas (Y := Y + c1 + G.M) (small_mono31 hq' (by omega)) (small_mono31 hq (by omega)) G.pos
    (le_two_pow_of_le_of_exponent_le Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(diagonalEqualizer.coord3 i).mono (by omega) (one_le_two_pow_real _), var_mem_adjoin _ i⟩) eq
  dsimp only at he
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ scaledRootBound Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have hVMem : ∀ a, V a ∈ integralClosureSubring G.x := fun a => mem_of_natCast_mul_mem2 (pow_pos G.pos (scaledRootBound Y')) (rational_hull_of_integral (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : integralClosureSubring G.x →+* ℂ) a b, val φ (G.M ^ scaledRootBound Y' * (V a - V b)) = G.M ^ scaledRootBound Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [val_mul52 φ (pow_mem (natCast_mem _ _) _) (sub_mem (hVMem a) (hVMem b)), valuation_pow2 φ (natCast_mem _ _), val_natCast2,
      val_sub19 φ (hVMem a) (hVMem b)]
  have sp := fun x a b => spec (x := x) (A := integralClosureSubring G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (scaledRootBound (scaledRootBound Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (integralHull G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ scaledRootBound Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : integralHull G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (bound_of_combined_polynomial_families G.K G.x (Fin m) (fun a => G.M ^ scaledRootBound Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => boundedAlgebraic_mono ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((finrank_adjoin_le_orbit_card_pow G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have hEvalZero : ∀ (φ : integralClosureSubring G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← val_aeval6 φ G.mem_adjoin, e, val_zero2]
    obtain ⟨s, hs⟩ := exists_ringEquiv_of_minpoly_root hz.1 (b := val φ (G.ξ (some none))) (by
      have := hEvalZero φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [map_aeval8, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((val_comp φ s.toRingHom _).trans hs) (hEvalZero _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.mem_adjoin _) hVMem c
    by_contra! z
    refine ne (g.1.injective (eq_of_forall_U_eq Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [val_comp, val_comp, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 neg_one_zpow_mul_self3 using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), le_two_pow_of_le_of_exponent_le (mul_le_of_factor_bounds2 Nat.lt_two_pow_self.le (prod_le_two_pow_card_mul n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.mem_adjoin _) hVMem c
  have hDvdUp := isUnit_of_dvd2 (dvd_mul_right _ _) u
  have hValMemO : ∀ y : integralHull G.x, val φ y ∈ O := fun y => mem_integral_hull_iff.1 (val_mem_adjoin_of_mem φ (var_mem_rational_hull _) (rational_hull_of_integral y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.right_base_of_compatible_forms i
    refine mem_of_unit_mul_mem4 hDvdUp ?_
    rw [← val_natCast2 φ, ← val_mul52 φ (natCast_mem _ _) (var_mem_rational_hull _ i), ← hf]
    exact (val_aeval6 φ G.mem_adjoin f).symm ▸ aeval_mem O d f
  let ψ : integralHull G.x →+* O := (φ.comp (Subring.inclusion fun _ => rational_hull_of_integral)).codRestrict O fun y => val_of_cleared_denominator φ (rational_hull_of_integral y.2) ▸ hValMemO y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [val_of_cleared_denominator φ (rational_hull_of_integral y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (neg_one_zpow_mul_self3 (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, hDvdUp, one_pow, one_mul, hg, hg]
    simpa [BoxOutputIndex.slotDegree] using h i))
  rw [SubringClass.coe_natCast, val_natCast2] at this
  exact this.ne (isUnit_of_dvd2 ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)

theorem linear_combination_not_torsion (noether_normalization2 : PrimeAvoidanceFiniteness) : residueSeparationFromInputs := by
  intro eqn hm bound_of_combined_polynomial_families D C ζ hz m
  choose ℒ l1 routing_lower_bound exists_singleton_norm_lower_bound using fun w : Fin (C.r 3) × C.𝒯 3 => finite_generic_specializations noether_normalization2 hz.1 (some none) {s | ∃ x ∈ D.X, C.θ 3 x w.1 ≠ 0 ∧
    (∀ o, s (some o) = zetaThetaCoord C ζ w.1 x o) ∧ s none * ∏ c ∈ w.2.1, s (some (some c)) = 1} (fun s ⟨_, _, _, h, _⟩ => h none) (fun _ => 1)
    fun _ => by simp
  have := fun w => (l1 w).to_subtype
  obtain ⟨c, h⟩ := trivial_of_quartic_vanish fun i : Σ w, ℒ w => uniform_separation_modulus (c₀ := i.1.1) hm bound_of_combined_polynomial_families hz m i.2.1 (routing_lower_bound _ _ i.2.2).1 fun s s1 s2 => by
    obtain ⟨𝓔, e⟩ := eqn D C ζ hz i.1.1
    have u : s none * ∏ c ∈ i.1.2.1, s (some (some c)) = 1 := by
      simpa [sub_eq_zero] using s2 (X none * ∏ c ∈ i.1.2.1, X (some (some c)) - 1) ((routing_lower_bound _ _ i.2.2).2 _ fun s ⟨_, _, _, _, h⟩ => by
        simpa [sub_eq_zero] using h)
    obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, i.1.2.2, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
      have := s2 (rename some f) ((routing_lower_bound _ _ i.2.2).2 _ fun s' ⟨x, a, b, d, u⟩ => by
        rw [aeval_rename, show s' ∘ some = zetaThetaCoord C ζ i.1.1 x from _root_.funext d]
        exact (e _ ⟨_, i.1.2.2, by simp only [d] at u; exact right_ne_zero_of_mul_eq_one u⟩).2 ⟨x, a, b, rfl⟩ f hf)
      rw [← this, aeval_rename]
      congr 2; funext o; cases o <;> simp [s1]
    exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩
  refine ⟨c, fun l Y Λ hY => (h Y ⟨l, Λ⟩ hY).imp fun N h => ⟨h.1, h.2.1, fun x a c₀ O b u d ⟨T, t1, t2⟩ => ?_⟩⟩
  have t0 : ∏ c ∈ T, embed2 (C.θ 3) c₀ x c ≠ 0 := fun e => by simp [e] at t2
  obtain ⟨G, g, -, φ, e⟩ := exists_singleton_norm_lower_bound (c₀, ⟨T, t1⟩) (fun o => o.elim (∏ c ∈ T, embed2 (C.θ 3) c₀ x c)⁻¹ (zetaThetaCoord C ζ c₀ x))
    ⟨x, a, b, fun _ => rfl, inv_mul_cancel₀ t0⟩
  obtain ⟨N', n1, neg_one_zpow_mul_self3⟩ := h.2.2 ⟨(c₀, ⟨T, t1⟩), G, g⟩
  refine neg_one_zpow_mul_self3 x a b O φ (fun o => e _) (fun i => e i ▸ ?_) (isUnit_of_dvd2 n1 u)
  rcases i with _ | _ | c
  · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
  · exact (mem_all_valuation_iff_integral (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
  · exact d c

end PureShimura2.H.SpecializationSeparation
