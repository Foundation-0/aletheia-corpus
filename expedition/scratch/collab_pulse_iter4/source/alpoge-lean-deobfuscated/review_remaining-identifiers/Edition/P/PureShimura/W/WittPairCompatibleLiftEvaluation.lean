/- Reading edition
Builds an evaluation homomorphism from a polynomial coordinate ring and shows that points
not separated by vanishing polynomials extend to compatible lifts of period data over
algebraically closed fields.
-/

import P.PureShimura.R.ReductionDataForFrobeniusAdmissibleGauges
import P.PureShimura.C.CoherentCongruenceAndChartCloseness
import P.PureShimura.A.AlgebraicPeriodicityAndDualNumberLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
open Matrix LatticeModel LatticeModel.K LatticeModel.A Datum2 MvPolynomial
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex PreservesIntegralityOnKernel BoxTagIndex SchemeClass)

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L M N d k : ℕ} {a a' : LevelStructure2 e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (SquareMatrix D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : SquareMatrix e.s.N B}
  {α : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {E E' : EnvironmentMatrix e} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
theorem projection_zero_of_neg_eigenvector {K : Type} [Field K] [CharZero K] (k : ℕ) : (p : K) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 fact_prime.ne_zero)
theorem three_mul_pos_of_coprime (h : M.Coprime p) : 0 < 3 * M := Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => (fact_prime (p := p)).ne_one (by simpa [z] using h))
theorem det_unit_and_eq_inv_mul_vec {ξ} {Γ : SquareMatrix e.s.N ℂ} (o : a'.On2 ξ y E') (h : IsBoundedIsogeny D D d α) (u : (p : ℂ) ^ k • (E' * ratMatrixToComplex α) = Γ * E) : IsUnit Γ.det := by
  refine (isUnit_iff_isUnit_det _).1 (vecMul_injective_iff_isUnit.1 fun v w r => ?_)
  by_cases n : Nonempty (Fin e.s.N)
  · have t : ∀ v : Vec2 e.s.N ℂ, (of (fun _ => (p : ℂ) ^ k • v) : SquareMatrix e.s.N ℂ) * E' = of (fun _ => v ᵥ* Γ) * E * ratMatrixToComplex α⁻¹ := fun v => by
      show ((p : ℂ) ^ k • (of (fun _ => v) : SquareMatrix e.s.N ℂ)) * E' = _
      rw [show (of fun _ => v ᵥ* Γ : SquareMatrix e.s.N ℂ) = of (fun _ => v) * Γ from rfl, Matrix.mul_assoc _ Γ, ← u, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny h, Matrix.mul_one]
    have := t v
    rw [show v ᵥ* Γ = w ᵥ* Γ from r, ← t w] at this
    exact smul_right_injective _ (projection_zero_of_neg_eigenvector (K := ℂ) (p := p) k) (congrFun (left_cancel_of_onChart o this) n.some)
  · exact funext fun i => (n ⟨i⟩).elim
variable (𝓗 k) in
def HasCompatibleGaloisLift (j : e.W →+* P) (u : a.R → P) (u' : a'.R → P) (G Γ : SquareMatrix e.s.N P) (χ : P →+* e.w.V) : Prop := χ.comp j = e.ι ∧
  ∃ α ∈ 𝓗, ∃ (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V), ∃ y E E' c', ⇑x = χ ∘ u ∧ ⇑x' = χ ∘ u' ∧ a.On2 x y E ∧ a'.On2 x' (translateWitt α y) E' ∧ (p : ℂ) ^ k • (E' * ratMatrixToComplex α) = c' * E ∧
    c' * (G.map χ).map e.w.V.subtype = (Γ.map χ).map e.w.V.subtype
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : SquareMatrix e.s.N P} (T : BoxTagIndex a a' 𝓗 B ι ι' ω ζ k c)
include T
theorem exists_lift_of_vanishing_condition [Field K] [IsAlgClosed K] (χ : P →+* K) (h : ∀ f, (∀ ev, HasCompatibleGaloisLift k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    ∃ w, ∃ z : B →+* K, e.ι w = ζ ∧ z ω = χ (j w) ∧ (∀ r, z (ι r) = χ (u r)) ∧ (∀ r, z (ι' r) = χ (u' r)) ∧ c.map z * G.map χ = Γ.map χ := by
  obtain ⟨fin, q, hqMem, -, hq⟩ := T.fin
  let w : e.W := ⟨⟨ζ.1, (e.hK.2 _).2 fun ε l => ⟨_, Subfield.subset_closure ⟨q, hqMem, congrArg Subtype.val hq⟩, by simpa using l⟩⟩, ζ.2⟩
  have : ∀ t : {ev // HasCompatibleGaloisLift k 𝓗 j u u' G Γ ev}, ∃ z : B →+* e.w.V, z ω = t.1 (j w) ∧ (∀ r, z (ι r) = t.1 (u r)) ∧
      (∀ r, z (ι' r) = t.1 (u' r)) ∧ c.map z * G.map t.1 = Γ.map t.1 := by
    rintro ⟨t, h0, α, m, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩
    obtain ⟨z, z0, rfl, rfl, rfl⟩ := (T.periodPoints2 x x' c').2 ⟨α, m, y, E, E', o, o', h3⟩
    exact ⟨z, z0.trans (RingHom.congr_fun h0 w).symm, congrFun h1, congrFun h2,
      Matrix.map_injective e.w.V.subtype_injective ((Matrix.map_mul (f := e.w.V.subtype)).trans h4)⟩
  choose z h0 h1 h2 h3 using this
  obtain ⟨Z, hZ⟩ := lo fin Subtype.val z χ (fun f k => h f fun t m => k ⟨t, m⟩) (sup_le
    (fun _ ⟨r, k⟩ => ⟨u r, k ▸ funext fun t => (h1 t r).symm⟩) fun _ ⟨r, k⟩ => ⟨u' r, k ▸ funext fun t => (h2 t r).symm⟩)
  have o : ∀ b f, (∀ t, z t b = t.1 f) → Z b = χ f := fun b f k => by simpa using hZ Unit (fun _ => b) 1 f (by simpa using k)
  exact ⟨w, Z, rfl, o _ _ h0, fun r => o _ _ (h1 · r), fun r => o _ _ (h2 · r),
    Matrix.ext fun i l => hZ _ (c i) (G · l) (Γ i l) fun t => congrFun₂ (h3 t) i l⟩
theorem compatible_lift_of_vanishing_condition (χ : P →+* e.w.V) (hj : χ.comp j = e.ι) (h : ∀ f, (∀ ev, HasCompatibleGaloisLift k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    HasCompatibleGaloisLift k 𝓗 j u u' G Γ χ := by
  obtain ⟨w, z, rfl, h0, h1, h2, h3⟩ := exists_lift_of_vanishing_condition T (e.w.V.subtype.comp χ) fun f k => congrArg Subtype.val (h f k)
  have l : ι.range ⊔ ι'.range ≤ e.w.V.toSubring.comap z := sup_le (fun _ ⟨r, k⟩ => k ▸ show z (ι r) ∈ e.w.V from h1 r ▸ (χ _).2)
    fun _ ⟨r, k⟩ => k ▸ show z (ι' r) ∈ e.w.V from h2 r ▸ (χ _).2
  have i : ∀ b, z b ∈ e.w.V := fun b => mem_of_isIntegral9 _ (isIntegral_of_finite_subring T.fin.1 z _ (fun _ h => l h) b)
  obtain ⟨α, m, y, E, E', o, o', k⟩ := (T.periodPoints2 _ _ _).1 ⟨z.codRestrict _ i,
    Subtype.ext (h0.trans (congrArg Subtype.val (RingHom.congr_fun hj w))), rfl, rfl, rfl⟩
  exact ⟨hj, α, m, _, _, y, E, E', _, funext fun r => Subtype.ext (h1 r), funext fun r => Subtype.ext (h2 r), o, o', k, h3⟩
end
def coordinateEval (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : SquareMatrix e.s.N P) : LatticeModel.IsTranslationBound e a a' →+* P :=
  eval₂Hom j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2))
variable (a a') in
def genericMatrix2 : SquareMatrix e.s.N (LatticeModel.IsTranslationBound e a a') := of fun i l => .X (.inr (.inr (i, l)))
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : SquareMatrix e.s.N P)
theorem coordinateEval_comp_C : (coordinateEval j x x' Γ).comp C = j := RingHom.ext fun _ => eval₂Hom_C _ _ _
theorem coordinateEval_X_inl (r) : coordinateEval j x x' Γ (.X (.inl r)) = x r := eval₂Hom_X' _ _ _
theorem coordinateEval_X_inr_inl (r) : coordinateEval j x x' Γ (.X (.inr (.inl r))) = x' r := eval₂Hom_X' _ _ _
theorem genericMatrix_map_coordinateEval : (genericMatrix2 a a').map (coordinateEval j x x' Γ) = Γ := Matrix.ext fun _ _ => eval₂Hom_X' _ _ _
end
theorem map_pow_smul {n m : Type} (f : P →+* B) (g : Matrix n m P) : ((p : P) ^ k • g).map f = (p : B) ^ k • g.map f := Matrix.ext fun _ _ => by simp
theorem map_one4 {n : ℕ} (f : P →+* B) : (1 : SquareMatrix n P).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem exists_factor_of_pow_smul_eq {Γ : SquareMatrix e.s.N ℂ} (u : (p : ℂ) ^ N • E' = Γ * E) : ∃ c', (p : ℂ) ^ k • E' = c' * E ∧ (p : ℂ) ^ N • c' = (p : ℂ) ^ k • Γ :=
  ⟨((p : ℂ) ^ k / p ^ N) • Γ, by rw [Matrix.smul_mul, ← u, smul_smul, div_mul_cancel₀ _ (projection_zero_of_neg_eigenvector N)], by
    rw [smul_smul, mul_div_cancel₀ _ (projection_zero_of_neg_eigenvector N)]⟩
theorem weightLevelSet {α₀ o} (l : 0 < L) (h : congruentModAwayFromP L (auxWidth p α₀) κ) : α ∈ SchemeClass e.w D L N o α₀ ↔ IsBoundedIsogeny D D (p ^ N) α ∧ congruentModAwayFromP L (auxWidth p α) κ ∧ (o → PreservesIntegralityOnKernel e.w D α) :=
  and_congr_right' (and_congr_left' ⟨fun u => sameValueAt_trans (congruentMod_of_eqv fact_prime u) h, fun u => eqv_of_congr l (sameValueAt_trans u (sameValueAt_symm h))⟩)
variable {a a' : LevelStructure2 e (3 * M)} (hCoprime24 : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include hCoprime24 m m'
theorem exists_boxTagIndex_of_splitGadget_vanishing (o : Prop) [CommRing K] [Nontrivial K] (χ : LatticeModel.IsTranslationBound e a a' →+* K) (h : ∀ f, (∀ α y ζ ζ' Γ', (o → PreservesIntegralityOnKernel e.w D α) →
    IsSplitGadget e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → χ f = 0) : ∃ α₀, congruentModAwayFromP (3 * M) (auxWidth p α₀) κ ∧ ∃ (B : Type) (_ : CommRing B),
    ∃ ι ι' ω ζ k c, BoxTagIndex a a' (SchemeClass e.w D (3 * M) (2 * N) o α₀) B ι ι' ω ζ k c ∧ ∀ f, (∀ ev, HasCompatibleGaloisLift k (SchemeClass e.w D (3 * M) (2 * N) o α₀) C
      (fun r => .X (.inl r)) (fun r => .X (.inr (.inl r))) ((p : LatticeModel.IsTranslationBound e a a') ^ (2 * N) • 1) ((p : LatticeModel.IsTranslationBound e a a') ^ k • genericMatrix2 a a') ev →
        ev f = 0) → χ f = 0 := by
  obtain ⟨α₀, g⟩ : ∃ α₀, congruentModAwayFromP (3 * M) (auxWidth p α₀) κ := by_contra fun n =>
    one_ne_zero (χ.map_one.symm.trans (h 1 fun α _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim))
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.approxData.tg M hCoprime24 a m a' m' (2 * N) o α₀
  refine ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, fun f u => h f fun α y x x' Γ v ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := exists_factor_of_pow_smul_eq (k := k) t
  refine u (coordinateEval e.ι x x' Γ) ⟨coordinateEval_comp_C .., α, (weightLevelSet (three_mul_pos_of_coprime hCoprime24) g).2 ⟨t1, t2, v⟩, x, x', y, E, E', c', funext fun r => (coordinateEval_X_inl ..).symm,
    funext fun r => (coordinateEval_X_inr_inl ..).symm, o, o', c1, ?_⟩
  rw [map_pow_smul, map_pow_smul, map_pow_smul, map_pow_smul, map_one4, map_one4, genericMatrix_map_coordinateEval, Matrix.mul_smul, Matrix.mul_one, c2]
theorem extended_group_law_consequences (o : Prop) {ξ baseHom2 Γ} (h : ∀ f, (∀ α y ζ ζ' Γ', (o → PreservesIntegralityOnKernel e.w D α) → IsSplitGadget e N a a' κ α y ζ ζ' Γ' →
    val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ baseHom2 Γ f = 0) : ∃ α y, (o → PreservesIntegralityOnKernel e.w D α) ∧ IsSplitGadget e N a a' κ α y ξ baseHom2 Γ := by
  obtain ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := exists_boxTagIndex_of_splitGadget_vanishing hCoprime24 m m' o (coordinateEval e.ι ξ baseHom2 Γ) h
  obtain ⟨-, α, u, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩ := compatible_lift_of_vanishing_condition T _ (coordinateEval_comp_C ..) h
  obtain rfl : x = ξ := RingHom.ext fun r => (congrFun h1 r).trans (coordinateEval_X_inl ..)
  obtain rfl : x' = baseHom2 := RingHom.ext fun r => (congrFun h2 r).trans (coordinateEval_X_inr_inl ..)
  obtain ⟨t1, t2, v⟩ := (weightLevelSet (three_mul_pos_of_coprime hCoprime24) g).1 u
  rw [map_pow_smul, map_pow_smul, map_pow_smul, map_pow_smul, map_one4, map_one4, genericMatrix_map_coordinateEval, Matrix.mul_smul, Matrix.mul_one] at h4
  refine ⟨α, y, v, t1, t2, E, E', o, o', smul_right_injective _ (projection_zero_of_neg_eigenvector (K := ℂ) (p := p) k) ?_⟩
  beta_reduce
  rw [smul_comm, h3, ← Matrix.smul_mul, h4, Matrix.smul_mul]
theorem curve_valuation_ratio_cases (K : Type) [Field K] [CharZero K] (j : e.W →+* K) (x x' Γ) (h : upperHalf e N a a' κ j x x' Γ) :
    (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧ (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), normProduct.ThetaRatioCoordinates a' i f →
      (∀ r, x r ∈ O) → ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨α₀, -, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := exists_boxTagIndex_of_splitGadget_vanishing hCoprime24 m m' False (coordinateEval j x x' Γ)
    fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim
  obtain ⟨-, z, -, -, h1, h2, h3⟩ := exists_lift_of_vanishing_condition T (i.comp (coordinateEval j x x' Γ)) fun f u => (congrArg i (h f u)).trans i.map_zero
  have h1 : z.comp ι = i.comp x := RingHom.ext fun r => (h1 r).trans (congrArg i (coordinateEval_X_inl ..))
  have h2 : ∀ r, z (ι' r) = i (x' r) := fun r => (h2 r).trans (congrArg i (coordinateEval_X_inr_inl ..))
  rw [map_pow_smul, map_pow_smul, map_one4, RingHom.coe_comp, ← Matrix.map_map, genericMatrix_map_coordinateEval, Matrix.mul_smul, Matrix.mul_one] at h3
  refine ⟨fun l => isAlgebraic_of_scaled_image_algebraic i x (a := 1) (b := 1) (h1 ▸ (T.alg _ (.inl ⟨l, rfl⟩)).2 _ z) (by simp) (by simp [h2]), fun l l' =>
    isAlgebraic_of_scaled_image_algebraic i x (a := p ^ k) (b := p ^ (2 * N)) (h1 ▸ (T.alg _ (.inr ⟨l, l', rfl⟩)).2 _ z) (by simpa using fun h => (fact_prime.ne_zero h).elim)
      (by simpa using (congrFun₂ h3 l l').symm), fun l f O co u => ?_⟩
  obtain ⟨O', hO⟩ := exists_valuationSubring_extension3 i O
  obtain ⟨S, s, t⟩ := T.rowSchedule l f co _ O' z fun r => (RingHom.congr_fun h1 r).symm ▸ (hO _).2 (u r)
  exact ⟨S, s, fun r v => ⟨fun n => (t r v).1 (by rw [h2, n, map_zero]), fun r' => (hO _).1 (by simpa [h2] using (t r v).2 r')⟩⟩
omit hCoprime24 m m' in
theorem hClosed4 : CongruencePairAlgebraicity := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ hCoprime24 _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := extended_group_law_consequences hCoprime24 m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := extended_group_law_consequences hCoprime24 m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    curve_valuation_ratio_cases hCoprime24 m m'⟩⟩

end PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
