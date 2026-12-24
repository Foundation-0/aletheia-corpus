/- Reading edition
Builds Frobenius-equivariant extensions through finitely many charts, transfers
pⁱ-divisibility of polynomial values from approximating points, and proves chart points
agreeing on coordinates and close p-adically coincide.
-/

import P.PureShimura.B.BoundedLatticeElementsAndChartApproximation
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2 MvPolynomial
open Lie (isAutomorphismMatrix)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : degreeFactor2 p W m}
theorem exists_dvd_pow (h : TorsionApproximation p O) (q : (pIdeal p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ c, a ∣ (p : O) ^ c := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt (eq_zero_of_dvd_all_pow h) n)
  clear n
  induction i generalizing a with
  | zero => exact absurd (by simp) hi
  | succ i ih =>
    by_cases k : (p : O) ∣ a
    · obtain ⟨b, rfl⟩ := k
      exact (ih fun u => hi (pow_succ' (p : O) i ▸ mul_dvd_mul_left _ u)).elim fun c u => ⟨c + 1, pow_succ' (p : O) c ▸ mul_dvd_mul_left _ u⟩
    · exact ⟨0, (isUnit_of_not_p_dvd h q k).dvd⟩
variable (w : IsPadicHenselRing p W)
include w
theorem exists_frobenius_extension_of_charts (auxInput5 : ChartDerivationBasis) (un : FrobeniusLiftStatement2) {φ} (o : IsFrobeniusLiftExtension p φ φ (RingHom.id O)) (z : U.S →+* O) {ι : Type} (V : ι → degreeFactor2 p W m)
    (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, harm U (V i) (π i) ∧ ∃ Q : Ideal (V i).S, Q.IsPrime ∧ Q.comap (π i) = (pIdeal p O).comap z) (s : Finset ι) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (j : O →+* T), IsFrobeniusLiftExtension p φ ψ j ∧ ∀ i ∈ s, ∃ y : (V i).S →+* T, y.comp (π i) = j.comp z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O, _, φ, _, o, by simp⟩
  | insert i s _ ih =>
    obtain ⟨T, _, ψ, j, a, b⟩ := ih
    obtain ⟨c, Q, hDefinable, hIsFormula⟩ := h i
    obtain ⟨T', _, χ, k, y, d, f, -⟩ := un.1 p _ _ T (π i) w.1 (V i).pad ((auxInput5 p W m U w).1 _ _ c) ψ (j.comp z) Q a.self hDefinable (hIsFormula.trans
      (le_antisymm (fun _ u => PureShimura2.IsPrimrecBoundedIndex.span_le_comap j u) fun r u => mem_span_singleton.2 (o.hom_isSaturated a _ (mem_span_singleton.1 u))))
    exact ⟨T', _, χ, _, a.comp d, (Finset.forall_mem_insert _ _ _).2 ⟨⟨y, f⟩, fun l u => (b l u).elim fun v e =>
      ⟨k.comp v, by rw [RingHom.comp_assoc, e, RingHom.comp_assoc]⟩⟩⟩
theorem constantCoeff_compat (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) {t : Fin m → R}
    (intervalProjection2 : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ pIdeal p R, f.Etale ∧ ∀ i, f (X i) = mk _ (t i))
    (un : ∀ x x' : R →+* W, AsympMonotone (pIdeal p W) x x' → (∀ i, x' (t i) = x (t i)) → x' = x) {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i) {κ : Type}
    (y : U.S →+* O) (pa : TorsionApproximation p O) (q : (pIdeal p O).IsMaximal) (v : κ → O) (𝒪 : (R →+* W) → (κ → W) → Prop) (i : ℕ)
    (h : ∀ f : MvPolynomial (R ⊕ κ) W, (∀ ξ o, 𝒪 ξ o → (p : W) ^ i ∣ eval (Sum.elim ξ o) f) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ U.S)
    (hF : ∀ z ∈ U.coefficientSpace, ∀ o, 𝒪 (z.comp x) o → (p : W) ^ i ∣ F.eval₂ z o) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := intervalProjection2
  obtain ⟨n, a, b, e1, e2⟩ := hEtaleIdempotent _ _ f f1
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := pIdeal p R)).comp_left a
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := pIdeal p R)).comp_left b
  have ev : ∀ {A : Type} [CommRing A] (z : U.S →+* A) (ξ : R →+* A) o, ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F).eval₂ z
      (Sum.elim ξ o) = (∑ l, z (x (a l)) * ξ (b l)) ^ i * F.eval₂ z o := fun z ξ o => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ) O y (Sum.elim (y.comp x) v) {o | ∃ ξ o', 𝒪 ξ o' ∧ o = (ξ ∘ t, Sum.elim ξ o')} i q (fun g u => by
    have := h (rename (Sum.elim (Sum.inl ∘ t) id) g) fun ξ o r => by
      rw [eval_rename, show Sum.elim ξ o ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (ξ ∘ t) (Sum.elim ξ o) from funext (by rintro (_ | _) <;> rfl)]
      exact u (ξ ∘ t, Sum.elim ξ o) ⟨ξ, o, r, rfl⟩
    rwa [eval₂_rename, show Sum.elim (y.comp x) v ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (y ∘ U.t) (Sum.elim (y.comp x) v) from
      funext (by rintro (l | _); exacts [congrArg y (k l), rfl])] at this)
    ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F) (by
      rintro _ ⟨ξ, o, r, rfl⟩ z s c
      have c : ∀ l, z (x (t l)) = ξ (t l) := fun l => (congrArg z (k l)).trans (congrFun c l)
      rw [ev]
      by_cases d : (p : W) ∣ ∑ l, z (x (a l)) * ξ (b l)
      · exact (pow_dvd_pow_of_dvd d i).mul_right _
      obtain rfl := un ξ (z.comp x) (fun g => (w.2.2.1.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 (by
        simpa using e2 _ (mapModP (z.comp x)) (mapModP ξ) (ringHom_ext' (Subsingleton.elim _ _) fun l => by simp [f2, c]) (mk _ g)))).resolve_left
          fun u => d (mem_span_singleton.1 u)) c
      exact (hF z s o r).mul_left _)
  rw [ev] at this
  exact ((isUnit_of_p_dvd_sub_unit pa.2 isUnit_one (by simpa using p_dvd_map_of_p_dvd (y.comp x) (mk_eq_mk_iff_dvd.1 (by simpa using e1 : mk _ (∑ l, a l * b l) = mk _ 1)))).pow
    i).dvd_mul_left.1 this
end

variable {p : ℕ} {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : LevelStructure2 e (3 * M)}
  {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
theorem adjusted_divisibility_transfer {E₀} (r : firstRadius e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) {j : e.W →+* O} {x x' Γ} (h : exponentialTransportMatrix e N a a' κ j x x' Γ)
    (i : ℕ) (f) (k : ∀ ξ baseHom2 Γ', approxChartWitness N a' κ ξ baseHom2 Γ' → (p : e.W) ^ i ∣ val e a a' (.id _) ξ baseHom2 Γ' f) : (p : O) ^ i ∣ val e a a' j x x' Γ f :=
  h i f fun α y _ _ _ o t => by
    obtain ⟨-, ξ, baseHom2, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := properties_of_split_gadget r c m m' o t
    have := pow_dvd_map e.ι (k ξ baseHom2 _ ⟨α, y, o, t⟩)
    rwa [map_val9, RingHom.comp_id] at this
theorem adjusted_of_approx_witness {ξ baseHom2 Γ} (h : approxChartWitness N a' κ ξ baseHom2 Γ) : exponentialTransportMatrix e N a a' κ (.id _) ξ baseHom2 Γ := fun i f k => h.elim fun α h => h.elim fun y h =>
  dvd_of_iota_dvd _ (by rw [map_val9, map_pow, map_natCast]; exact k α y _ _ _ h.1 h.2)
theorem chart_point_eq_of_close_coords (w : boundedFiberWitnesses) (m : a ∈ e.𝒜 _) (x x' : a.R →+* e.W) (h : AsympMonotone (pIdeal p e.W) x x') (k : ∀ i, x' (a.t i) = x (a.t i)) : x' = x :=
  (Witness.exists_frobeniusLift e m).elim fun _ l => ((Witness.selectedChart_withinBounds e m l).intervalProjection2 _ _ (exists_rat_point_near w e.toLoc).2.1.2 (Ideal.mem_span_singleton_self _) x _
    fun i => Witness.congMod_refl x (a.t i)).unique ⟨h, k⟩ ⟨Witness.congMod_refl x, fun _ => rfl⟩
def PairConsistency2 : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, TorsionApproximation p O →
  (pIdeal p O).IsMaximal → exponentialTransportMatrix e N a a' κ j x x' Γ → pairConsistencyIndicator e a' j x'
theorem adjusted_implies_pair_consistency (w : boundedFiberWitnesses) (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) (quarterMin : AdmissibleExtension) (auxInput5 : ThetaTruncationEstimates) (nb : RepSubgroupConjAndIndex) (mem_roots_map_of_eval_eq_zero : ExistsRigidFrame) : PairConsistency2 := forAllLargePrime_bind nb <| forAllLargePrime_bind mem_roots_map_of_eval_eq_zero <|
    of_forall_large_prime fun D _ p _ e _ h3 _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have exists_rat_point_near := exists_rat_point_near w e.toLoc
  obtain ⟨B, _, i, y, hBSpec, hISpec, hYSpec, hLift⟩ := quarterMin p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ fact_prime ⟨a'.eq_one_of_pow_eq_one_of_reduction, a'.torsion_bound_of_projection_inputs⟩ (etale_coordinate_ring_properties a'.intervalProjection2)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => exists_rat_point_near.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : LocalChart4 e := ⟨B, i.comp C, fun l => i (X l), hBSpec, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨hZMem, rfl⟩, -⟩ := hLift O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun hZMem _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := exists_finite_unit_cover exists_rat_point_near auxInput5 U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using constantCoeff_compat exists_rat_point_near hEtaleIdempotent cl a'.intervalProjection2 (chart_point_eq_of_close_coords w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun hYSpec (X l)) z pa q Empty.elim
    (fun baseHom2 _ => ∃ ξ Γ', approxChartWitness (a := a) N a' κ ξ baseHom2 Γ') 1 (fun f k => by
      have := adjusted_divisibility_transfer mem_roots_map_of_eval_eq_zero c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ baseHom2 Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k baseHom2 _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v exists_rat_point_near.2.1.2 (isUnit_of_not_p_dvd exists_rat_point_near.2.1 exists_rat_point_near.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.comp_j_eq v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.comp_j_eq z') g).symm
def WeightedSlTwoNormEstimate : Prop := forAllLargePrimeData fun {D _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ levelCongruenceSet D p 3, ∀ κ₂ ∈ levelCongruenceSet D p 3,
  ∀ (U : LocalChart4 e) x x₂ Γ, QuasiperiodicLift a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.coefficientSpace, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → approxChartWitness N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    exponentialTransportMatrix e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem shiftedCentralBlock (coordForm : QuasiperiodicLiftProperties) (on : ArithmeticStabilizerStatement) : WeightedSlTwoNormEstimate := forAllLargePrime_bind coordForm <| forAllLargePrime_bind on <|
    of_forall_large_prime fun D C p _ e _ h3 _ on _ coordForm M coordData a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (coordForm M coordData a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (section_comp_base_eq_iota s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, hTauCondition, -, -, -, hOrbitRelation⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := exists_congruence_adjust_gadget (fun _ => entry_bound_one_of_mem_levelSet k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [onChart_matrix_unique h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (gadget_eqv_one_mod_three l k₁ t))
    ⟨gadget_eqv_one_mod_three l k₂ t₂, M, coordData, a, m, a₂, m₂, U, x, x₂, _, F₂.mono_level (sameValueAt_symm s2), z, s, splitGadget_congr (sameValueAt_symm s2) t₂⟩
    M coordData a₁ m₁ M coordData a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [rational_action_mul, translate_translate_basepoint_eq hTauCondition hOrbitRelation] at v₂
  refine adjusted_of_approx_witness ⟨castMap2 γ, _, basepoint_compatible_of_congruence cd hb' k, height_of_mem_congruence k, ?_, E₁, E₂, translate_translate_basepoint_eq hTauCondition hOrbitRelation ▸ v₁, v₂, ?_⟩
  · have := congr_mul_right (congruent_one_zero_iff.1 k₁.2.2) (sameValueAt_trans (congruentMod_mul_left (fun _ => entry_bound_one_castInt γ) (sameValueAt_symm t2)) (adelic_map_mul (p := p) (castMap2 γ) α ▸ s2))
    rwa [mul_assoc, gen_mul_inv h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : EnvironmentMatrix e => x * ratMatrixToComplex α⁻¹) w₂
    simp only [rat_cast_int_matrix_mulVec, Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
