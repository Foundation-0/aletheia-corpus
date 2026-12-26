/- Reading edition
Combines dual determinant, scheme class and rank transfer hypotheses to bound heights of
rescaled pulled-back coordinates. It uses Wronskian determinants computed through
derivations and holomorphy of extended coordinate tuples.
-/

import P.PureShimura.A.AlgebraicClosureFieldsAndGenericity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.X
open MvPolynomial W V K
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)

abbrev Db {e : ℕ} (B : ℝ) (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  IntegralBoundedRelation (Set.univ : Set Unit) B k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
abbrev PortIndex {e : ℕ} (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  Int (Set.univ : Set Unit) AlgNumbers k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def SchemeClass (e : ℕ) (c : ℝ) : Prop := ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t → PortIndex k a t →
  (∀ O, SubdataAndModularForms.isGaussValued t O → a ∈ O) → IsMaximalFiber t 2 (Real.exp B) a → Db (B + c * k) k a t
def TaggedMatrixRank (c : ℕ) : Prop := ∀ (κ : Type) (t : κ → ℂ) (x : Fin 2 → ℂ) Q f, (∀ i, firstRadius Q t (x i)) → firstRadius Q x f → firstRadius ((Q + 2) ^ c) t f
variable {c₃ extraCoeff r r' Q Q' Q₂ w w' ν μ : ℕ} {B a₁ a₂ c₄ : ℝ} {d d' : ℂ}
theorem db_of_jacobian_det_product {e e' m m' : ℕ} (h : e' = e) (pt : PeriodTranscendenceBound e c₃) (cl : SchemeClass e c₄) (rk : TaggedMatrixRank extraCoeff) {t : Fin e' → ℂ} {x : Fin e → ℂ} {δ} {b : Fin r → ℂ}
    {F : Subfield ℂ} {E : IntermediateField F ℂ} {q} {u G G' K A : ℂ} (du : Dual t δ) (hF : F = codeBit_closed t ⊔ .closure (.range b))
    (hb : ∀ i, firstRadius Q t (b i)) (fd : FiniteDimensional F E) (ga : IsGalois F E) (coordWeight : Module.finrank F E ∣ ν)
    (hx : ∀ j, x j ∈ E ∧ evalAlgebraic x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) (hu : u ∈ E)
    (size2 : HeightBoundedAtRoots q x B w (d * (u / G))) (d0 : d ≠ 0 ∧ IsBoundedAlgebraic B d) (hdPrime2 : d' ≠ 0 ∧ IsBoundedAlgebraic B d') (hDominated3 : Db B m (d * G) x) (hDistOne : Db B m' (d' * G') t)
    (K0 : K ≠ 0) (hK : K = ((Matrix.of fun i j => δ i (x (Fin.cast h j))).det ^ w / G) ^ w' * G' ^ w) (hQTwoPos4 : 0 < Q₂)
    (r1 : ∀ j y, y = K * (Fin.cons 1 x : Fin (e + 1) → ℂ) j → IsIntegral (codeBit_closed t) y → firstRadius Q₂ t y)
    (hμ : μ = (ν * Q.factorial ^ (r + 1)) ^ (e * w)) (x1 : LogBound2 a₁ μ) (hExpBound27 : LogBound2 a₂ ((Q + (Q₂ + 2) ^ extraCoeff + 2) ^ (c₃ * w)))
    (hA : A = (μ * d) ^ w' * d' ^ w * (K * u ^ w')) (r2 : IsIntegral (codeBit_closed t) A → PortIndex w A t) :
    Db (w' * (a₁ + (B + a₂)) + w * B + c₄ * w) w A t := by
  subst h
  replace hK : K = ((Matrix.of fun i j => δ i (x j)).det ^ w / G) ^ w' * G' ^ w := hK
  have hGeneratorMem := fun j => baseField_le_squareSite (coord_mem_baseField (t := t) j)
  have FS : F ≤ algebraicClosureField t := hF ▸ sup_le baseField_le_squareSite (Subfield.closure_le.2 (Set.range_subset_iff.2 fun i =>
    let ⟨_, a, _, c, z⟩ := hb i; mem_squareSite_of_poly_root a (fun m => (c m).2) hGeneratorMem z))
  have hEMemSite : ∀ y ∈ E, y ∈ algebraicClosureField t := fun y k => mem_squareSite_of_integral FS ((IsIntegral.of_finite F (⟨y, k⟩ : E)).map E.val)
  have hXMemSite := fun j => hEMemSite _ (hx j).1
  have hDetMemSite : (Matrix.of fun i j => δ i (x j)).det ∈ algebraicClosureField t := by
    rw [Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ =>
      ValuationDerivations.diagonal_equalizer_stable _ (fun a k => ⟨baseField_le_squareSite k, baseField_le_squareSite (ValuationDerivations.deriv_mem_coordField du _ a k)⟩) (hXMemSite j) (mem_squareSite_iff.1 (hXMemSite j)))
  have hKMemSite : K ∈ algebraicClosureField t := hK ▸ mul_mem (pow_mem (div_mem (pow_mem hDetMemSite _)
    (mem_squareSite_of_bounded hDominated3 (Set.mem_univ ()) d0 (Fin.cases (one_mem _) hXMemSite))) _) (pow_mem (mem_squareSite_of_bounded hDistOne (Set.mem_univ ()) hdPrime2 (Fin.cases (one_mem _) hGeneratorMem)) _)
  obtain ⟨p1, p2⟩ := pt r Q _ w ν B t x δ b F E q _ du hF hb fd ga coordWeight (fun j => ⟨(hx j).1, rk _ t ![K * x j, K] Q₂ _ (Fin.forall_fin_two.2
    ⟨r1 j.succ _ rfl (mem_squareSite_iff.1 (mul_mem hKMemSite (hXMemSite j))), r1 0 _ (mul_one K).symm (mem_squareSite_iff.1 hKMemSite)⟩) (isAlgebraicOverCoords_of_ratio 0 1 K0 (by simp) hQTwoPos4), (hx j).2⟩) size2
  have i := r2 (mem_squareSite_iff.1 (hA ▸ mul_mem (mul_mem (pow_mem (mul_mem (natCast_mem _ _) (algebraic_mem_squareSite (queryKey d0.2.1))) _) (pow_mem (algebraic_mem_squareSite (queryKey hdPrime2.2.1)) _))
    (mul_mem hKMemSite (pow_mem (hEMemSite _ hu) _))))
  rw [← hμ] at p1
  have eA : A = (μ * (d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w)) ^ w' * (d' * G') ^ w := by rw [hA, hK]; ring
  obtain ⟨l1, hUnitCondition⟩ := le_of_mem hDistOne (Set.mem_univ ())
  have hOneMulTMem : ∀ O, SubdataAndModularForms.isGaussValued t O → ∀ j, 1 * t j ∈ O := fun O o j => by
    simpa using (ValuationDerivations.smul_aeval_mem_iff o (X j) 1).2 fun μ => by rw [coeff_X]; split_ifs <;> simp
  generalize d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w = g at *
  refine cl t w _ A ((LogDerivativeHeights.indicator2 du).restrictScalars (algebraMap ℚ AlgNumbers).injective) i (fun O o => eA ▸ mul_mem (pow_mem (p1 O o) _)
    (pow_mem (by simpa using l1 O 1 (Fin.cases (by simp) (hOneMulTMem O o))) _)) fun σ => (p2 σ).imp fun S => And.imp_right fun k φ a b c => ?_
  have hNormPhiGLeExp : ‖φ g‖ ≤ Real.exp (B + a₂) := (k φ a b c).trans (by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hExpBound27.2) (Real.exp_pos _).le)
  have hNormPhiProductLeExp : ‖φ (d' * G')‖ ≤ Real.exp B := (hUnitCondition φ).trans (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 (Fin.cases (by simp) fun j => (norm_le_pi_norm (φ ∘ t) j).trans b))))
  have hXOne := x1.2
  rw [eA, map_mul, map_pow, map_pow, map_mul φ (μ : ℂ), map_natCast, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add]
  gcongr

theorem heightDominated_of_spanProducts {A : Type} {Y : Set A} {e k : ℕ} {G : A → ℂ} {s : A → Fin (e + 1) → ℂ} {y} (h : IntegralBoundedRelation Y B k (fun y => d * G y) s) (m : y ∈ Y)
    (n : s y 0 ≠ 0) : Db B k (d * (G y / s y 0 ^ k)) (extendProfiles (s y)) :=
  spanProducts_specialize h m (s y 0)⁻¹ (by ring) fun j => (cons_ratio_eq_div n j).trans (div_eq_inv_mul _ _)
theorem spanProductsNonzero_of_period_bound {e e' k : ℕ} (h : e' = e) (pt : PeriodTranscendenceBound e c₃) (cl : SchemeClass e c₄) (rk : TaggedMatrixRank extraCoeff) {z : Fin r → ℂ} {z' : Fin r' → ℂ}
    {A : Fin (e + 1) → Fin r → ℂ} {A' : Fin (e' + 1) → Fin r' → ℂ} {s s'} (a : ∀ j i, A j i ∈ AlgNumbers) (a' : ∀ j i, A' j i ∈ AlgNumbers)
    (u : ∀ j, s j = ∑ i, A j i * z i) (u' : ∀ j, s' j = ∑ i, A' j i * z' i) (s0 : s 0 ≠ 0) (hsNe3 : s' 0 ≠ 0) {J W W' l l' : ℂ}
    (ξ : Fin e' → Derivation ℚ ℂ ℂ) (hJNe5 : J ≠ 0) (hDenomNe8 : l * W ^ w ≠ 0) (hDenomNe9 : l' * W' ^ (k + 1) ≠ 0)
    (v : dyadicScale (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => ξ a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (v' : dyadicScale s' (fun j a => ξ a (s' j)) = W') (co : ∃ E : IntermediateField (survives z') ℂ, FiniteDimensional (survives z') E ∧ IsGalois (survives z') E ∧
      Module.finrank (survives z') E ∣ ν ∧ survives z ≤ E.toSubfield) (hb : ∀ i, firstRadius Q' (extendProfiles s') (z' i / s' 0)) {q} (q0 : ∀ j, evalAlgebraic (extendProfiles s) (q j) ≠ 0)
    (degree_blockSum_ge : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) {i}
    (size2 : HeightBoundedAtRoots q (extendProfiles s) B w (d * (z i * s 0 ^ (w * (e + 1)) / (l * W ^ w)))) (d0 : d ≠ 0 ∧ IsBoundedAlgebraic B d) (hdPrime2 : d' ≠ 0 ∧ IsBoundedAlgebraic B d')
    (hDominated3 : Db B (w * (e + 1) + 1) (d * (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) (extendProfiles s))
    (hDistOne : Db B ((k + 1) * (e' + 1) + 1) (d' * (l' * W' ^ (k + 1) / s' 0 ^ ((k + 1) * (e' + 1) + 1))) (extendProfiles s')) (hQTwoPos4 : 0 < Q₂)
    (r1 : ∀ j f, f = l' ^ w / l ^ (k + 1) * ((J ^ w * s 0) ^ k * (J ^ w * s j)) / s' 0 ^ w → IsIntegral (codeBit_closed (extendProfiles s')) f → firstRadius Q₂ (extendProfiles s') f)
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (e * w)) (x1 : LogBound2 a₁ μ) (hExpBound27 : LogBound2 a₂ ((Q + Q' + (Q₂ + 2) ^ extraCoeff + 2) ^ (c₃ * w))) {f : ℂ}
    (hf : f = (μ * d) ^ (k + 1) * d' ^ w * (l' ^ w / l ^ (k + 1) * (J ^ w * z i) ^ (k + 1)))
    (r2 : IsIntegral (codeBit_closed (extendProfiles s')) (f / s' 0 ^ w) → PortIndex w (f / s' 0 ^ w) (extendProfiles s')) :
    IntegralBoundedRelation (Set.univ : Set Unit) ((k + 1 : ℕ) * (a₁ + (B + a₂)) + w * B + c₄ * w) w (fun _ => f) fun _ => s' := by
  obtain ⟨F, fd, ga, nu, le⟩ := co
  obtain ⟨δ, du, hK⟩ := wronskian_ratio_cast (l' := l') (w' := k + 1) h ξ s0 hsNe3 v v' hDenomNe8 (ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul hDenomNe9))
  obtain ⟨a1, a2, -⟩ := survives_field_eq a z u s0
  have hLeftFactorNeZero := left_ne_zero_of_mul hDenomNe8
  have hDenFactorNeZero := left_ne_zero_of_mul hDenomNe9
  rw [show z i * s 0 ^ (w * (e + 1)) / (l * W ^ w) = z i / s 0 / (l * W ^ w / s 0 ^ (w * (e + 1) + 1)) by
    rw [div_div_div_eq, pow_succ', mul_left_comm, mul_div_mul_left _ _ s0]] at size2
  exact spanProducts_specialize (db_of_jacobian_det_product h pt cl rk du (survives_field_eq a' z' u' hsNe3).2.2 (fun i => isAlgebraicOverCoords_mono6 (hb i) (Nat.le_add_left Q' Q)) fd ga nu
    (fun j => ⟨le (a2 j), q0 j, (degree_blockSum_ge j).1.trans (Nat.le_add_right Q Q'), (degree_blockSum_ge j).2⟩) (le (a1 i)) size2 d0 hdPrime2 hDominated3 hDistOne (by
      simp [hJNe5, hLeftFactorNeZero, hDenFactorNeZero, s0, hsNe3]) hK hQTwoPos4 (fun j f u => r1 j f (by rw [u, cons_ratio_eq_div s0]; field_simp; ring)) hμ x1 hExpBound27 (by
      rw [hf, mul_div_assoc, div_mul_eq_mul_div (_ * _), mul_assoc (_ / _), ← mul_pow, mul_assoc (J ^ w), mul_div_cancel₀ _ s0]) r2)
    (Set.mem_univ ()) (s' 0) (mul_div_cancel₀ _ (pow_ne_zero _ hsNe3)).symm fun j => by rw [cons_ratio_eq_div hsNe3, mul_div_cancel₀ _ hsNe3]
variable {D D' : Datum2} {M M' M'' L Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {z' : Vec2 D'.n ℝ → Fin r' → ℂ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ}
  {β' : Fin (domainComplexDimension D') → Vec2 D'.n ℂ} {lam scaleFactor19 : ℂ}
theorem option_elim_holomorphic {κ : Type} {a} {s : _ → κ → ℂ} (h : D.IsHolomorphicAtIdentity a) (h' : ∀ j, D.IsHolomorphicAtIdentity (s · j)) (o : Option κ) : D.IsHolomorphicAtIdentity fun x => o.elim (a x) (s x) := by
  cases o
  exacts [h, h' _]
theorem holomorphic_sum {κ κ' : Type} {s : _ → κ → ℂ} {s' : _ → κ' → ℂ} (h : ∀ j, D.IsHolomorphicAtIdentity (s · j)) (h' : ∀ j, D.IsHolomorphicAtIdentity (s' · j)) (o) :
    D.IsHolomorphicAtIdentity fun x => Sum.elim (s x) (s' x) o := by
  cases o
  exacts [h _, h' _]
theorem option_elim_wronskian_holomorphic {cd} (lam : ℂ) (A) (c : complementDigitSum D β cd) (E : CoordinateRankEmbedding D M w z Δ) (o : Option (Fin r)) :
    D.IsHolomorphicAtIdentity fun x => o.elim (lam * directionalJetDet D β (linearCoordinates z A) x ^ w) (z x) :=
  option_elim_holomorphic ((holomorphicAtIdentitySubalgebra D).mul_mem ((holomorphicAtIdentitySubalgebra D).algebraMap_mem lam) ((holomorphicAtIdentitySubalgebra D).pow_mem (c.wronskian_holomorphic fun j => (combination_homogeneous E A j).1.1) w)) (fun i => (E.coordForm i).1.1) o
theorem wronskian_det_eq_derivation {s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ} {y} {ξ : Fin (domainComplexDimension D) → Derivation ℚ ℂ ℂ} (h : ∀ a j, ξ a (s y j) = directionalDeriv D (β a) (s · j) y) :
    dyadicScale (s y) (fun j a => ξ a (s y j)) = directionalJetDet D β s y := congrArg (dyadicScale _) (funext₂ fun j a => h a j)
theorem spanProductsNonzero_transfer {cd digitSum2 A A' q q' π J} (hxBound3 : derivationExtends) (c : complementDigitSum D β cd) (c' : complementDigitSum D' β' digitSum2) (E : CoordinateRankEmbedding D M w z Δ) (E' : CoordinateRankEmbedding D' M' w' z' Δ)
    (pt : PeriodTranscendenceBound (domainComplexDimension D) c₃) (cl : SchemeClass (domainComplexDimension D) c₄) (rk : TaggedMatrixRank extraCoeff) (l : AuxiliaryChartPackage D w z (fun y => lam * directionalJetDet D β (linearCoordinates z A) y ^ w) Q B A q d)
    (l' : AuxiliaryChartPackage D' w' z' (fun y => scaleFactor19 * directionalJetDet D' β' (linearCoordinates z' A') y ^ w') Q' B A' q' d') (coordWeight : M * L ∣ M'') (hQTwoPos4 : 0 < Q₂)
    (exists_root2 : ∀ a y, D'.IsAutomorphicForm M'' (w' * w) a → zeroLocus4 D'.X (fun x (o : Option _) => o.elim (a x) (linearCoordinates z' A' x)) y → ∀ f, f = a y / linearCoordinates z' A' y 0 ^ w →
      IsIntegral (codeBit_closed (extendProfiles (linearCoordinates z' A' y))) f → firstRadius Q₂ (extendProfiles (linearCoordinates z' A' y)) f ∧ PortIndex w f (extendProfiles (linearCoordinates z' A' y)))
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (domainComplexDimension D * w)) (x1 : LogBound2 a₁ μ) (hExpBound27 : LogBound2 a₂ ((Q + Q' + (Q₂ + 2) ^ extraCoeff + 2) ^ (c₃ * w)))
    (T : shift_invariant_of_le D D' β β' π J L) (co : LocalPowers D'.X (fun y => z (π y)) z' ν) (i : Fin r) :
    IntegralBoundedRelation D'.X (w' * (a₁ + (B + a₂)) + w * B + c₄ * w + w * B) w
      (fun y => (μ * d) ^ w' * d' ^ w * (scaleFactor19 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z' := by
  obtain ⟨h, hw⟩ := T.wr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero E'.pos.2.2.2.1.ne'
  have fs := combination_homogeneous E A
  have hs' := fun j => (combination_homogeneous E' A' j).1.1
  have hG := option_elim_wronskian_holomorphic lam A c E
  have hG' := option_elim_wronskian_holomorphic scaleFactor19 A' c' E'
  obtain ⟨d0, ⟨-, a, -⟩, hWitness, degree_blockSum_ge, size2⟩ := l
  obtain ⟨hdPrime2, ⟨-, a', hAuxCondition⟩, hWitnessAux, -, hHeight15⟩ := l'
  have u : ∀ x j, linearCoordinates z A x j = ∑ i, A j i * z x i := fun _ _ => rfl
  have u' : ∀ x j, linearCoordinates z' A' x j = ∑ i, A' j i * z' x i := fun _ _ => rfl
  generalize linearCoordinates z A = s at *
  generalize linearCoordinates z' A' = s' at *
  have hs := holomorphic_sum (s := fun x => s (π x)) (fun j => T.holomorphic.2.2 _ (fs j).1.1) hs'
  have hScaledPower := homogeneous_const_mul ((μ * d) ^ (k + 1) * d' ^ w) (homogeneous_const_mul (scaleFactor19 ^ w / lam ^ (k + 1)) (homogeneous_pow3 (homogeneous_of_dvd_level (T.coordForm _ _ _ (E.coordForm i)) coordWeight) (k + 1)))
  have f1 := fun j => homogeneous_of_dvd_level (homogeneous_const_mul (scaleFactor19 ^ w / lam ^ (k + 1)) (homogeneous_mul (homogeneous_pow3 (T.coordForm _ _ _ (fs 0)) k) (T.coordForm _ _ _ (fs j)))) coordWeight
  rw [← add_one_mul] at f1
  have hp : ∀ p : Fin r × Fin r', D'.IsHolomorphicAtIdentity fun x => z (π x) p.1 * z' x p.2 := fun p =>
    (holomorphicAtIdentitySubalgebra D').mul_mem (T.holomorphic.2.2 _ (E.coordForm _).1.1) (E'.coordForm _).1.1
  obtain ⟨y, ⟨v1, v2⟩, ⟨v3, hInitialBound⟩, hPointCondition, v6⟩ := (((dominatesIterates_subalgebra fun o => T.holomorphic.2.2 _ (hG o)).conj2 (dominatesIterates_subalgebra hG')).conj2
    (((dominatesIterates_subalgebra (option_elim_holomorphic hScaledPower.1.1 hs')).conj2 (dominatesIterates_forall fun j => option_elim_holomorphic (f1 j).1.1 hs')).conj2 ((dominatesIterates_subalgebra hs).conj2 (dominatesIterates_subalgebra hp)))).ex c'
  have m := v2.1
  obtain ⟨hDenomNe8, s0, q0, size2⟩ := size2 _ (subalgebra_member_of_surj T.on v1)
  obtain ⟨hDenomNe9, hsNe3, -, hHeight15⟩ := hHeight15 _ v2
  choose ξ hξ using exists_derivation_apply_eq hxBound3 c' hs hPointCondition
  have b1 := (wronskian_det_eq_derivation (s := fun x j => s (π x) (j.cast (congrArg (· + 1) h))) fun a j => hξ a (.inl _)).trans
    (hw s (fun j => (fs j).1.1) y m)
  have b2 := wronskian_det_eq_derivation (s := s') fun a j => hξ a (.inr j)
  have boundPolynomial := heightDominated_of_spanProducts hWitness (T.on.1 m) s0
  have hWitnessAtM := heightDominated_of_spanProducts hWitnessAux m hsNe3
  have hEvalFirst := fun j f u v => (exists_root2 _ y (f1 j) (hInitialBound j) f u v).1
  have hEvalSecond := fun v => (exists_root2 _ y hScaledPower v3 _ rfl v).2
  have := spanProductsNonzero_of_period_bound h pt cl rk a a' (u (π y)) (u' y) s0 hsNe3 ξ (T.holomorphic.1 y m) hDenomNe8 hDenomNe9 b1 b2 (co.2 y m (subset_conjugate_locus v6)) (fun i => (hHeight15 i).1) q0 degree_blockSum_ge
    (size2 i).2 ⟨d0.1, d0.2.1⟩ ⟨hdPrime2.1, hdPrime2.2.1⟩ boundPolynomial hWitnessAtM hQTwoPos4 hEvalFirst hμ x1 hExpBound27 rfl hEvalSecond
  simpa only [mul_one] using (BoundedIntegralClosure.bounded_integrality_closure _ _ _ _ _ B _ 1 _ _ z' one_pos (spanProducts_of_point v3 this)).1 hAuxCondition
def b1 (e : ℕ) (Y : ℝ) : ℝ := e * Y * (Y + (Y + 1) * ((Y + Y) * (Y + Y)))
def b2 (c₂ c₃ extraCoeff : ℕ) (Y : ℝ) : ℝ := c₃ * Y * (Y + Y + extraCoeff * (c₂ * (Y + (Y + (Y + Y)) + 1 + Y + 1 + 2 + 1) + 2 + 1) + 1 + 2 + 1)
def boundPolynomial (a₁ a₂ c Y : ℝ) : ℝ := Y * (a₁ + (Y + a₂)) + Y * Y + c * Y + Y * Y
theorem logBalancedWordCount_anti (h : logBalancedWordCount D M w z β lam Q B) (l : Q' ≤ Q) : logBalancedWordCount D M w z β lam Q' B :=
  let ⟨a, b, S, c, d⟩ := h; ⟨a, b, S, ⟨c.1, fun k u => c.2 k (u.trans l)⟩, d⟩
theorem spanProductsTransfer_holds (model_chart_reduction_bridge_holds : ModelChartReductionBridge) (hxBound3 : derivationExtends) (cl : SubdataAndModularForms.boundedIntegralFromGaloisBound) (chart_integrality_from_bridge_holds : ChartIntegralityStatement) (pt : ∀ e, ∃ c, PeriodTranscendenceBound e c) (ignoreExtra : EstimateStatement) : SpanProductsTransfer := fun n => by
  choose c₃ pt using pt
  choose c₄ cl using cl
  obtain ⟨extraCoeff, rk⟩ := AlgebraicTransitivity.algebraic_transitivity 2
  obtain ⟨c₁, ignoreExtra⟩ := ignoreExtra n
  obtain ⟨c₂, exists_root2⟩ := chart_integrality_from_bridge_holds n
  obtain ⟨c, hc⟩ := exists_uniform_of_eventually_forall_le (P := fun e c => c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |boundPolynomial (b1 e ((x + 2) ^ c₁ + x)) (b2 c₂ (c₃ e) extraCoeff ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c) (fun e => (Filter.eventually_ge_atTop c₁).and (show Place2 _ by
    simp only [b1, b2, boundPolynomial]
    with_reducible_and_instances repeat' first | exact Place2.identity5 | exact Place2.const _ | apply Place2.add | apply Place2.mul | apply Place2.pow)) n
  refine ⟨c, fun D D' r r' M M' w w' z z' Δ β β' lam scaleFactor19 B L ν hn hn' hM hM' hZero hNonneg hNeTwo E E' la la' => ?_⟩
  obtain ⟨h1, h2⟩ := hc (domainComplexDimension D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := ignoreExtra D r M w z Δ hn hM E β lam B hZero (logBalancedWordCount_anti la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := ignoreExtra D' r' M' w' z' Δ hn' hM' E' β' scaleFactor19 B hZero (logBalancedWordCount_anti la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex model_chart_reduction_bridge_holds la.1
  obtain ⟨digitSum2, k'⟩ := ex model_chart_reduction_bridge_holds la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have hDeltaNonneg : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hPowNonneg : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨hBOneLeY, y2, hLogLeY⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have hCastLeY : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have hLogBound : LogBound2 Y (L * ν) := ⟨p0.trans hLogLeY, p1.trans_le (Real.exp_le_exp.2 hLogLeY)⟩
  have hSumQLeDoubleY : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans hBOneLeY) (l'.d0.2.2.trans hBOneLeY))
  have hWLeY := hCastLeY (le_self_add.trans E.pos.2.2.2.2)
  have hWPrimeLeY := hCastLeY (le_self_add.trans E'.pos.2.2.2.2)
  have hMulWLeMulY : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left hWLeY a.cast_nonneg)
  have x1 : LogBound2 (b1 (domainComplexDimension D) Y) _ := ((hLogBound.le (Nat.le_mul_of_pos_left ν hNonneg)).mul ((LogBound2.branchSelector hSumQLeDoubleY).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (hCastLeY (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (hMulWLeMulY _)
  have hExpBound27 : LogBound2 (b2 c₂ (c₃ (domainComplexDimension D)) extraCoeff Y) _ := ((LogBound2.of_dist_le2 hSumQLeDoubleY).add (((((LogBound2.of_dist_le2 y2).add ((LogBound2.of_dist_le2 (hCastLeY hM')).mul ((LogBound2.of_dist_le2 (hCastLeY hM)).mul
    (hLogBound.le (Nat.le_mul_of_pos_right L hNeTwo))))).add (.of_dist_le2 hWLeY)).eq_zero_of_zsmul_eq_zero.pow le_rfl).eq_zero_of_zsmul_eq_zero.pow le_rfl)).eq_zero_of_zsmul_eq_zero.pow (hMulWLeMulY _)
  have hXNonneg := x1.1
  have hLeftNonneg := hExpBound27.1
  have hRightNonneg := hLogBound.1
  have hAbsConstNonneg := abs_nonneg (c₄ (domainComplexDimension D))
  refine ⟨_, ?_, CramerKernelSpan.mono (CramerKernelSpan.mul (CramerKernelSpan.pow (CramerKernelSpan.mul x1.gradingPoly l.d0.2.1) w') (CramerKernelSpan.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    spanProductsNonzero_mono (spanProductsNonzero_transfer hxBound3 k k' E E' (pt _) (cl _) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (exists_root2 D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 hNonneg)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 hExpBound27 T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos hNeTwo (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul hWPrimeLeY (by linarith) (by linarith) hRightNonneg) (mul_le_mul hWLeY hBOneLeY hPowNonneg hRightNonneg)).trans
      ((le_add_of_nonneg_right (mul_nonneg hAbsConstNonneg hRightNonneg)).trans (le_add_of_nonneg_right (mul_nonneg hRightNonneg hRightNonneg)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul hWPrimeLeY (by linarith) (by linarith) hRightNonneg) (mul_le_mul hWLeY hBOneLeY hPowNonneg hRightNonneg))
      (mul_le_mul (le_abs_self _) hWLeY w.cast_nonneg hAbsConstNonneg)) (mul_le_mul hWLeY hBOneLeY hPowNonneg hRightNonneg)

end PureShimura2.ModelValuationsAndHeights.H.X
