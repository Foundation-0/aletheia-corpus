/- Reading edition
Shows that nonvanishing span-product bounds and Galois ratio bounds pull back along maps,
that rational reindexing inverts correctly, that bounded algebraic numbers multiply with
added bounds, and that basis changes give shift invariance.
-/

import P.PureShimura.A.AuxiliaryChartAndHeightDecrease
import P.PureShimura.I.IntegerMatrixCastsAndCongruences
import P.PureShimura.D.DeterminantCastAndLogBoundLemmas
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.SpanProof
open Matrix W

section
variable {A A' κ κ' : Type} {X : Set A} {Y : Set A'} {π : A' → A}
theorem span_products_comap_mono [Fintype κ] {B B' : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {a' : A' → ℂ} (h : IntegralBoundedRelation X B k a b) (l : B ≤ B')
    (m : Set.MapsTo π Y X) (e : ∀ y ∈ Y, a' y = a (π y)) : IntegralBoundedRelation Y B' k a' fun y => b (π y) :=
  let ⟨P, p, q, r, s⟩ := h
  ⟨P, p, q, fun y u => e y u ▸ r _ (m u), fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem span_products_congr_mono [Fintype κ] {B B' : ℝ} {k : ℕ} {a a' : A → ℂ} {b : A → κ → ℂ} (h : IntegralBoundedRelation X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : IntegralBoundedRelation X B' k a' b := span_products_comap_mono (π := id) h l (Set.mapsTo_id _) e
theorem ratio_field_galois_bound_comap {a : A → κ → ℂ} {b : A → κ' → ℂ} {ν : ℕ} (h : LocalPowers X a b ν) (m : Set.MapsTo π Y X) (s : Set.SurjOn π Y X) :
    LocalPowers Y (fun y => a (π y)) (fun y => b (π y)) ν := by
  refine ⟨fun k P u v => Submodule.span_mono (fun Q w => ?_) (h.1 k P u fun x z => ?_), fun y u v => h.2 _ (m u) fun x z => ⟨z, ?_⟩⟩
  · exact ⟨w.1, w.2.1, fun y z => w.2.2 _ (m z)⟩
  · obtain ⟨y, u, rfl⟩ := s z
    exact v y u
  · obtain ⟨x, t, rfl⟩ := s z
    rintro _ ⟨k, P, c, d, rfl⟩
    exact (v t).2 _ ⟨k, P, c, d, rfl⟩
end
theorem reindex_rat_left_inverse {m n : ℕ} {α : Matrix (Fin m) (Fin n) ℚ} {α' : Matrix (Fin n) (Fin m) ℚ} (h : α * α' = 1) (y : Vec2 m ℝ) :
    reindexRat α (reindexRat α' y) = y := by
  rw [reindexRat, reindexRat, mulVec_mulVec, show α.map Rat.cast * α'.map Rat.cast = (α * α').map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm, h, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem exists_shift_invariant_of_basis_change (jac : existsUnitJacobianMinor) {D D' : Datum2} {α N β β'} (h : D'.EquivariantBasisChanges D α) (d : ∀ i k, (α i k).den ∣ N) (hPos13 : 0 < N) (b : ExpansionTermIndex D β) (b' : ExpansionTermIndex D' β') :
    ∃ J, shift_invariant_of_le D D' β β' (reindexRat α) J (N ^ 2 * (killingMatrix2 D'.L ℤ).det.natAbs) := by
  obtain ⟨s, e, J, hFirstCond, hSum, hCubic, hEstimate⟩ := jac D D' α N β β' h d hPos13 b b'
  refine ⟨fun y => (J y).det, ⟨h.2.2.2, s⟩, ⟨hFirstCond, hSum, fun f u => (hCubic f u).1⟩, ⟨e, fun s u y m => ?_⟩, fun M k f u => mul_assoc M _ _ ▸ hEstimate M k f u⟩
  refine .trans ?_ (det_cons_linear_map_cast e (s (reindexRat α y)) (fun j i => directionalDeriv D (β i) (s · j) (reindexRat α y)) (J y))
  simp only [directionalJetDet, fun j => (hCubic _ (u j)).2 y m]

theorem jacobian_mul_inverse_eq_one {D D' : Datum2} {β β' π π' J J' L L' r M w Δ} {z' : _ → Fin r → ℂ} (t : shift_invariant_of_le D D' β β' π J L) (t' : shift_invariant_of_le D' D β' β π' J' L')
    (i : ∀ y, π' (π y) = y) (e' : CoordinateRankEmbedding D' M w z' Δ) (b : ExpansionTermIndex D' β') : ∀ y ∈ D'.X, J y * J' (π y) = 1 := fun y u => by
  obtain ⟨I, n⟩ := e'.theta_tangent_eq_zero_of_proportional β' b y u
  obtain ⟨g, hTWr⟩ := t.wr
  obtain ⟨g', hTPrimeWr⟩ := t'.wr
  have := (hTWr _ (fun j => t'.holomorphic.2.2 _ (e'.coordForm (I (j.cast (congrArg (· + 1) g')))).1.1) y u).trans (congrArg (J y * ·)
    (hTPrimeWr (fun x => z' x ∘ I) (fun j => (e'.coordForm (I j)).1.1) _ (t.on.1 u)))
  simp only [i] at this
  exact mul_right_cancel₀ n (by rw [one_mul, mul_assoc]; exact this.symm)
theorem exists_inverse_bounded_denominators {D D' : Datum2} {α N} (i : D'.EquivariantBasisChanges D α) (d : ∀ i k, (α i k).den ∣ N) (p : 0 < N ^ 2 * (killingMatrix2 D'.L ℤ).det.natAbs) :
    ∃ α', D.EquivariantBasisChanges D' α' ∧ (∀ i k, (α' i k).den ∣ N ^ 2 * (killingMatrix2 D'.L ℤ).det.natAbs) ∧ α * α' = 1 ∧ α' * α = 1 := by
  obtain ⟨α', ⟨-, hm⟩, ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two⟩, x, x', _, A', -, u, v⟩ := firstRadius.exists_inverse_bi_invariant i d
  refine ⟨α', ⟨le_antisymm (rank_le_width _) (by simpa [one_le_I_two] using rank_mul_le_right α α'), i.2.1.symm, hm⟩,
    fun i k => den_dvd_of_mul_eq_int (congrFun (congrFun u i) k) p ?_, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩
  rw [v]
  exact dvd_mul_left _ _
theorem spanProducts_combine {A κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : Set A} {B B₁ B₂ : ℝ} {w w' : ℕ} {d d' l l' ρ : ℂ} {J J' : A → ℂ}
    {a : A → κ → ℂ} {b : A → κ' → ℂ} (h : ∀ j, IntegralBoundedRelation Y B₁ w (fun y => d * (l' ^ w / l ^ w' * (J y ^ w * a y j) ^ w')) b)
    (h' : ∀ j, IntegralBoundedRelation Y B₂ w' (fun y => d' * (l ^ w' / l' ^ w * (J' y ^ w' * b y j) ^ w)) a) (hd : IsBoundedAlgebraic B₁ d) (hd' : IsBoundedAlgebraic B₂ d')
    (le : B₁ + B₂ ≤ B) (relativeMass : l ≠ 0) (hA0Lt : l' ≠ 0) (hρ : ρ ^ w' = l' ^ w / l ^ w') (one : ∀ y ∈ Y, J y * J' y = 1) :
    ExplicitAbc Y B (d * d') w' w (fun y => (ρ * J y ^ w) • a y) b := by
  refine ⟨fun j => span_products_congr_mono (K.span_products_mul_bounded2 (h j) hd') le fun y _ => ?_,
    fun j => span_products_congr_mono ((BoundedIntegralClosure.bounded_integrality_closure _ _ _ Y _ 0 w' 1 _ a b one_pos (K.span_products_mul_bounded2 (h' j) hd)).2.2.2.2 fun y => ρ * J y ^ w)
      ((add_comm B₂ B₁).trans_le le) fun y u => ?_⟩
  · simp only [← hρ, Pi.smul_apply, smul_eq_mul]
    ring
  · have := left_ne_zero_of_mul_eq_one (one y u)
    simp only [mul_pow, hρ, eq_inv_of_mul_eq_one_right (one y u), ← pow_mul, mul_comm w w', inv_pow]
    field_simp
theorem isBoundedAlgebraic_mul2 {B B₁ B₂ : ℝ} {d d' : ℂ} (hd : IsBoundedAlgebraic B₁ d) (hd' : IsBoundedAlgebraic B₂ d') (le : B₁ + B₂ ≤ B) : IsBoundedAlgebraic B (d * d') := ⟨hd.1.mul hd'.1, fun σ => by
  rw [map_mul, norm_mul]
  exact (mul_le_mul (hd.2 σ) (hd'.2 σ) (norm_nonneg _) (Real.exp_nonneg _)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 le))⟩
theorem sum_pow_log_le_pow {Δ N ν k k' : ℕ} (c : ℕ) {B : ℝ} (b : 0 ≤ B) (hPos13 : 0 < N) (hNuPos7 : 0 < ν) (hK6 : 0 < k) (hKPrimePos : 0 < k') (q : k ≤ Δ) (q' : k' ≤ Δ) :
    (Δ + B + Real.log ((N ^ 2 * k' : ℕ) * ν) + 2) ^ c + (Δ + B + Real.log (((N ^ 2 * k') ^ 2 * k : ℕ) * ν) + 2) ^ c ≤
      (Δ + B + Real.log (N * ν) + 2) ^ (3 * c + 1) := by
  have n1 := two_mul_add_log_pow_le_pow (c := c) b hPos13 hNuPos7 (mul_pos (pow_pos hPos13 2) hKPrimePos) (Nat.mul_le_mul (Nat.pow_le_pow_right hPos13 (by norm_num))
    (q'.trans (Nat.le_self_pow three_ne_zero _)))
  have hBound := two_mul_add_log_pow_le_pow (c := c) (Δ := Δ) b hPos13 hNuPos7 (mul_pos (pow_pos (mul_pos (pow_pos hPos13 2) hKPrimePos) 2) hK6)
    ((Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ q') 2) q).trans_eq (by ring))
  linarith

theorem transfer_theorem : HeightDecreaseFromInputs := by
  intro _ jac hExistsConst n
  obtain ⟨c, H⟩ := hExistsConst n
  refine ⟨3 * c + 1, fun D D' r r' M M' w w' z z' Δ β β' lam hLam B N ν l m m' k k' b hPos13 hNuPos7 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have hK6 : ∀ D : Datum2, 0 < (killingMatrix2 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.killing_det_ne_zero (R := ℚ) D.mem)))
  have hStep : ∀ {D : Datum2} {r M w} {z : _ → Fin r → ℂ} {β lam}, logBalancedWordCount D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      logBalancedWordCount D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos hPos13 2) (hK6 D')
  have le := sum_pow_log_le_pow c b hPos13 hNuPos7 (hK6 D) (hK6 D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam hLam B _ ν l l' m m' b L1 hNuPos7 e e' (hStep a) (hStep a')
  obtain ⟨d', hdPrimeNe, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β hLam lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (hK6 D)) hNuPos7 e' e
    (hStep a') (hStep a)
  refine ⟨d * d', mul_ne_zero d0 hdPrimeNe, isBoundedAlgebraic_mul2 hd hd' le, fun α i hAlpha c1 c2 => ?_⟩
  obtain ⟨α', i', hAlphaPrime, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := exists_inverse_bounded_denominators i hAlpha L1
  obtain ⟨J, t⟩ := exists_shift_invariant_of_basis_change jac i hAlpha hPos13 a.1 a'.1
  obtain ⟨J', t'⟩ := exists_shift_invariant_of_basis_change jac i' hAlphaPrime L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (hLam ^ w / lam ^ w') e'.pos.2.2.2.1
  have hAux := ratio_field_galois_bound_comap c2 t'.on.1 t'.on.2
  simp only [reindex_rat_left_inverse one_le_I_two] at hAux
  obtain ⟨φ, f, g⟩ := t.holomorphic.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    spanProducts_combine (J' := fun y => J' (reindexRat α y)) (h _ J t c1) (fun j => span_products_comap_mono (h' _ J' t' hAux j) le_rfl t.on.1 fun y _ => by rw [reindex_rat_left_inverse alpha_add_three_le_two_pow_I_two])
      hd hd' le a.2.1 a'.2.1 hρ (jacobian_mul_inverse_eq_one t t' (reindex_rat_left_inverse alpha_add_three_le_two_pow_I_two) e' a'.1)⟩

end PureShimura2.ModelValuationsAndHeights.H.SpanProof
