/- Reading edition
Shows integers prime to p are units in p-adically complete rings, builds universal étale
charts over integer evaluation maps, and assembles congruence transfer and Frobenius chart
lifting statements from structural inputs.
-/

import P.PureShimura.Q.QuasiperiodicLiftTransportLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits MvPolynomial
open Lie (isAutomorphismMatrix)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]

theorem exists_scaled_trace_projection (h : TorsionApproximation p O) (k : (pIdeal p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ i u, IsUnit u ∧ a = p ^ i * u := by
  classical
  have e : ∃ i, ¬ (p : O) ^ (i + 1) ∣ a := not_forall.1 fun u => n (eq_zero_of_dvd_all_pow h fun i => (pow_dvd_pow _ i.le_succ).trans (u i))
  obtain ⟨u, r⟩ : (p : O) ^ Nat.find e ∣ a := by
    cases z : Nat.find e with
    | zero => simp
    | succ i => exact not_not.1 (Nat.find_min e (z ▸ i.lt_succ_self))
  exact ⟨_, u, isUnit_of_not_p_dvd h k fun ⟨c, q⟩ => Nat.find_spec e ⟨c, r.trans (by rw [q]; ring)⟩, r⟩
theorem hermitianDomain2 (h : TorsionApproximation p O) (k : (pIdeal p O).IsMaximal) : IsDomain O :=
  have : Nontrivial O := ⟨0, 1, fun u => k.ne_top ((Ideal.eq_top_iff_one _).2 (u ▸ zero_mem _))⟩
  have : NoZeroDivisors O := ⟨fun {a b} u => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, c, v, rfl⟩ := exists_scaled_trace_projection h k n
    exact ((h.1.pow i).mul v.isRegular).1 (u.trans (mul_zero _).symm)⟩
  NoZeroDivisors.to_isDomain O
theorem isUnit_natCast_of_coprime2 (h : IsAdicComplete (pIdeal p A) A) {n : ℕ} (c : n.Coprime p) : IsUnit (n : A) := by
  obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom A)
  exact isUnit_of_mul_isUnit_right (isUnit_of_p_dvd_sub_unit h isUnit_one (b := r * n) ⟨-s, by simp only [eq_intCast, Int.cast_natCast] at t; linear_combination t⟩)
abbrev seq2 (t : Fin m → R) : MvPolynomial (Fin m) ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem comp_intEvalHom_eq_of_forall {t : Fin m → R} {t' : Fin m → B} {x : R →+* A} {y : B →+* A} (h : ∀ i, x (t i) = y (t' i)) : x.comp (seq2 t) = y.comp (seq2 t') :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simpa using h i
theorem exists_universal_chart (quarterMin : AdmissibleExtension) (w : IsPadicHenselRing p W) (h : TorsionApproximation p R) {t : Fin m → R} (intervalProjection2 : isEtaleModP p (seq2 t)) : ∃ (U : degreeFactor2 p W m) (x : R →+* U.S),
    (∀ i, x (t i) = U.t i) ∧ ∀ (A : Type) [CommRing A] (j : W →+* A) (ξ : R →+* A), IsAdicComplete (pIdeal p A) A →
      ∃ y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j := by
  have := hermitianDomain2 w.2.1 w.2.2.1
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := quarterMin p _ R (MvPolynomial (Fin m) W) _ w.1 h intervalProjection2 (seq2 X) (IsRegular.of_ne_zero (by
    rw [← map_natCast C, Ne, C_eq_zero]; exact w.2.1.1.ne_zero))
  refine ⟨⟨B, i.comp C, fun l => i (X l), h1, (show i = eval₂Hom (i.comp C) fun l => i (X l) from
    ringHom_ext (by simp) (by simp)) ▸ h2⟩, y,
    fun l => by simpa using DFunLike.congr_fun h3 (X l), fun A _ j ξ c => ?_⟩
  obtain ⟨z, ⟨a, b⟩, -⟩ := h4 A (eval₂Hom j (ξ ∘ t)) ξ c (comp_intEvalHom_eq_of_forall (by simp))
  exact ⟨z, b, RingHom.ext fun r => (DFunLike.congr_fun a _).trans (eval₂Hom_C _ _ r)⟩
theorem pow_dvd_eval_of_forall (el : liftingProperty) (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) (w : IsPadicHenselRing p W) (h : TorsionApproximation p R) {t : Fin m → R} (intervalProjection2 : isEtaleModP p (seq2 t)) {U : degreeFactor2 p W m} {x : R →+* U.S}
    (guardedPhi : ∀ i, x (t i) = U.t i) (o : TorsionApproximation p O) (k : (pIdeal p O).IsMaximal) (y : U.S →+* O) (v : κ' → O) (𝒪 : Set ((R →+* W) × (κ' → W))) (i : ℕ)
    (H : ∀ f : MvPolynomial (R ⊕ κ') W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ f.eval₂ (.id W) (Sum.elim o.1 o.2)) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ' U.S)
    (hF : ∀ o ∈ 𝒪, ∀ z ∈ U.coefficientSpace, z.comp x = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := id intervalProjection2
  obtain ⟨n, a, b, e1, e2⟩ := hEtaleIdempotent _ _ f f1
  choose s hs using mk_surjective (I := pIdeal p R)
  have ev : ∀ (T : Type) [CommRing T] (z : U.S →+* T) (ξ : R → T) (u : κ' → T),
      ((∑ l, C (x (s (a l))) * X (.inl (s (b l)))) ^ i * rename Sum.inr F).eval₂ z (Sum.elim ξ u) =
        (∑ l, z (x (s (a l))) * ξ (s (b l))) ^ i * F.eval₂ z u := fun T _ z ξ u => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ') O y (Sum.elim (y.comp x) v) ((fun o => (o.1 ∘ t, Sum.elim o.1 o.2)) '' 𝒪) i k (fun g u => by
    have := H (rename (Sum.elim (Sum.inl ∘ t) id) g) fun o q => (u _ ⟨o, q, rfl⟩).trans (dvd_of_eq (by
      rw [eval₂_rename]; exact congrArg (g.eval₂ _) (funext (by rintro (_ | _) <;> rfl))))
    rw [eval₂_rename] at this
    exact this.trans (dvd_of_eq (congrArg (g.eval₂ _) (funext (by rintro (l | _); exacts [congrArg y (guardedPhi l), rfl]))))) _ (by
    rintro _ ⟨⟨ξ, u⟩, q, rfl⟩ z r c
    refine Dvd.dvd.trans ?_ (ev W z ξ u).symm.dvd
    by_cases d : (p : W) ∣ ∑ l, z (x (s (a l))) * ξ (s (b l))
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    have c' : (z.comp x).comp (seq2 t) = ξ.comp (seq2 t) := comp_intEvalHom_eq_of_forall fun l => (congrArg z (guardedPhi l)).trans (congrFun c l)
    have g : ∀ (ξ : R →+* W) r, Ideal.quotientMap _ ξ (PureShimura2.IsPrimrecBoundedIndex.span_le_comap ξ) r = mk (pIdeal p W) (ξ (s r)) := fun ξ r => by
      rw [← Ideal.quotientMap_mk (H := PureShimura2.IsPrimrecBoundedIndex.span_le_comap ξ), hs]
    refine (hF _ q z r ((el p _ R W _ w.1 h intervalProjection2 _ w.2.1.2 (Ideal.mem_span_singleton_self _) _ ((mk _).comp ξ) rfl).unique
      ⟨RingHom.ext fun r => ?_, c'⟩ ⟨rfl, rfl⟩)).mul_left _
    have := e2 _ (Ideal.quotientMap _ _ (PureShimura2.IsPrimrecBoundedIndex.span_le_comap (z.comp x))) (Ideal.quotientMap _ ξ (PureShimura2.IsPrimrecBoundedIndex.span_le_comap ξ))
      (Ideal.Quotient.ringHom_ext (by
        rw [RingHom.comp_assoc, RingHom.comp_assoc _ f, f2]
        exact congrArg (mk _).comp c')) (mk _ r)
    simp only [g _ (a _), g _ (b _), ← map_mul, ← map_sum] at this
    exact sub_eq_zero.1 (((isUnit_of_not_p_dvd w.2.1 w.2.2.1 d).map (mk _)).mul_right_eq_zero.1 this))
  rw [ev] at this
  refine (IsUnit.pow i (isUnit_of_p_dvd_sub_unit o.2 isUnit_one ?_)).dvd_mul_left.1 this
  simpa using p_dvd_map_of_p_dvd (y.comp x) (a := ∑ l, s (a l) * s (b l) - 1) (mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa [hs] using e1)))

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {L N M : ℕ} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
theorem etale_of_level (a : LevelStructure2 e L) : isEtaleModP p (seq2 a.t) := by
  obtain ⟨f, f1, f2⟩ := a.intervalProjection2
  have k : RingHom.ker (map (σ := Fin e.s.m) (Int.castRingHom (ZMod p))) = pIdeal p _ := by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨f.comp (Ideal.Quotient.lift _ _ fun _ h => k.ge h), RingHom.Etale.stableUnderComposition _ f (.of_bijective
    ⟨RingHom.lift_injective_of_ker_le_ideal _ _ k.le, Ideal.Quotient.lift_surjective_of_surjective _ _
      (map_surjective _ (ZMod.ringHom_surjective _))⟩) f1, ringHom_ext' (RingHom.ext_int _ _) fun i =>
        (congrArg f (map_X _ i)).trans ((f2 i).trans (congrArg _ (eval₂Hom_X' _ _ i).symm))⟩
theorem pow_dvd_val_of_witnesses {E₀} {a a' : LevelStructure2 e (3 * M)} (r : firstRadius e E₀) (c : M.Coprime p) (h : a ∈ e.𝒜 _) (h' : a' ∈ e.𝒜 _) {j : e.W →+* A} {x x' Γ}
    (P : exponentialTransportMatrix e N a a' κ j x x' Γ) (i : ℕ) (f) (k : ∀ α y ξ baseHom2 Γ', IsInvariantFamily e N α y → IsSplitGadget e N a a' κ α y (e.ι.comp ξ) (e.ι.comp baseHom2) (Γ'.map e.ι) →
      (p : e.W) ^ i ∣ val e a a' (.id _) ξ baseHom2 Γ' f) : (p : A) ^ i ∣ val e a a' j x x' Γ f := P i f fun α y _ _ _ o t => by
  obtain ⟨-, ξ, baseHom2, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := properties_of_split_gadget r c h h' o t
  exact (pow_dvd_map e.ι (k α y _ _ _ o t)).trans (map_val9 _ _ _ _ _ f).dvd
theorem congruence_transfer_of_inputs (w : boundedFiberWitnesses) (el : liftingProperty) (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) (quarterMin : AdmissibleExtension) (mem_roots_map_of_eval_eq_zero : ExistsRigidFrame) (intervalProjection2 : OverMapsModPEtale) (up : UniformizationStatement3) : congruenceTransferAlongCovers :=
  forAllLargePrime_bind mem_roots_map_of_eval_eq_zero <| forAllLargePrime_bind intervalProjection2 <| forAllLargePrime_bind up <| of_forall_large_prime fun D 𝒞 p _ e _ h3 _ up _ intervalProjection2 _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ M hMPos11 a m O _ j φ ⟨o, _, _, k⟩ N a' m' c hc η g κ x _ x' Γ valuation_condition_algebraic_iff _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := exists_universal_chart quarterMin (exists_rat_point_near w e.toLoc) ⟨a'.eq_one_of_pow_eq_one_of_reduction, a'.torsion_bound_of_projection_inputs⟩ (etale_of_level a')
  obtain ⟨y₀, hy0, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := quarterMin p _ _ U.S η fact_prime ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ (intervalProjection2 M hMPos11 c hc M hMPos11 a' m' η g 1 primeToP_translate_one valuation_condition_algebraic_iff) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 hy0.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : SquareMatrix e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        SquareMatrix e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have hInvCancel : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : SquareMatrix e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := pow_dvd_eval_of_forall el hEtaleIdempotent cl (exists_rat_point_near w e.toLoc) ⟨a'.eq_one_of_pow_eq_one_of_reduction, a'.torsion_bound_of_projection_inputs⟩ (etale_of_level a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : SquareMatrix e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ IsInvariantFamily e N α r ∧
      IsSplitGadget e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := pow_dvd_val_of_witnesses mem_roots_map_of_eval_eq_zero hMPos11 m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ baseHom2 Δ s t =>
        (q (baseHom2, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨baseHom2, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = baseHom2)
      refine Dvd.dvd.trans (dvd_of_iota_dvd e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c hc η g (e.ι.comp (z.comp ζ)) _ _ valuation_condition_algebraic_iff t.2.1
      rw [map_pow, map_natCast, map_val9, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (splitGadget_of_over h3 (dvd_mul_right _ _) valuation_condition_algebraic_iff n ?_)
      rwa [← hInvCancel _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, hInvCancel] at this

def AdjustedImpliesPairConsistency2 : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  TorsionApproximation p O → (pIdeal p O).IsMaximal → exponentialTransportMatrix e N a a' κ j x x' Γ → pairConsistencyIndicator e a j x
theorem adjusted_implies_pair_consistency (w : boundedFiberWitnesses) (el : liftingProperty) (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) (quarterMin : AdmissibleExtension) (auxInput5 : ThetaTruncationEstimates) (mem_roots_map_of_eval_eq_zero : ExistsRigidFrame) (nb : RepSubgroupConjAndIndex) : AdjustedImpliesPairConsistency2 :=
  forAllLargePrime_bind mem_roots_map_of_eval_eq_zero <| forAllLargePrime_bind nb <| of_forall_large_prime fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ M hMPos11 a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := exists_universal_chart quarterMin (exists_rat_point_near w e.toLoc) ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ (etale_of_level a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := composeLeft (exists_rat_point_near w e.toLoc) auxInput5 o.2 k.isPrime y₀
  rw [h1.comp_j_eq] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using pow_dvd_eval_of_forall el hEtaleIdempotent cl (exists_rat_point_near w e.toLoc) ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ (etale_of_level a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.On2 (e.ι.comp s.1) r E} 1 (fun F q => pow_dvd_val_of_witnesses mem_roots_map_of_eval_eq_zero hMPos11 m m' P 1 F fun α r ξ baseHom2 Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M hMPos11 a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim
def FrobeniusLiftChartExists : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ForAllCoprimeLevels e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, IsFrobeniusLiftExtension p φ φ (RingHom.id O) →
  pairConsistencyIndicator e a j x → IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) → ∃ (J : LocalChart4 e) (φ₀ : _) (I : inductionData a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), normProduct.Lift a φ₀ ∧ levelPowerOperator a J I.x ∧ IsFrobeniusLiftExtension p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem toj (w : boundedFiberWitnesses) (auxInput5 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) (un : FrobeniusLiftStatement2) (nb : RepSubgroupConjAndIndex) (hf : FrobeniusMinorUnitTransfer) : FrobeniusLiftChartExists :=
  forAllLargePrime_bind nb <| forAllLargePrime_bind hf <| of_forall_large_prime fun D 𝒞 p _ e _ h3 _ hf _ nb M hMPos11 a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M hMPos11 a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (auxInput5 p _ _ U (exists_rat_point_near w e.toLoc)).2.2.2.2.1 (weightOneMinor e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (weightMinor_map y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, hT1T2, hZilberPink⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (weightMinor_map π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := hT1T2
  have := o.2.1.isPrime
  obtain ⟨Q, -, hQPrime, hQComap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((pIdeal p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (p_dvd_map_of_p_dvd v (hZilberPink r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' fact_prime J.pad ((e3 p _ _ V (exists_rat_point_near w e.toLoc)).1 _ _ t1) φ v Q o hQPrime hQComap
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.comp_j_eq, ← t1.comp_j_eq, r2]; rfl⟩

end PureShimura2.FrobeniusChartsAndTransfer
