/- Reading edition
Shows how valuation vectors transform under rational homomorphisms and equivariant basis
changes, using multiplicativity of p-adic casting, flag weight compatibility and
polynomial continuity, then assembles the domain transfer statement.
-/

import P.PureShimura.I.InvariantPolynomialsUnderSymmetries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.M
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.Z.logT
open MvPolynomial (eval X aeval)
variable {p n : ℕ} [hp : Fact p.Prime] {D : Datum2} {C : D.ThetaFamilyData} {S : Upper p → (IsIntegralAutomorph → SquareMatrix D.n ℤ_[p]) → SquareMatrix D.n ℂ} {u : Upper p}
  {ρ ρ' : IsIntegralAutomorph → SquareMatrix D.n ℤ_[p]} {y : Vec2 D.n ℝ} {θ θ' : Vec2 D.n ℂ} {b : Finset ℂ}

lemma padic_cast_mul (a b : SquareMatrix n ℤ_[p]) : cartan_form_lie_y (a * b) = cartan_form_lie_y a * cartan_form_lie_y b := Matrix.map_mul (f := PadicInt.Coe.ringHom)
omit hp in
lemma continuous_eval3 {K ι : Type} [Field K] [Fintype ι] (ν : AbsoluteValue K ℝ) (P : MvPolynomial ι K) (z : ι → K) {η : ℝ} (h : 0 < η) :
    ∃ ε > 0, ∀ z', (∀ i, ν (z' i - z i) < ε) → ν (eval z' P - eval z P) < η := by
  letI := ν.toNormedField
  obtain ⟨ε, e, k⟩ := Metric.continuous_iff.1 P.continuous_eval z η h
  exact ⟨ε, e, fun z' a => (dist_eq_norm _ _).symm.trans_lt (k z' ((dist_pi_lt_iff e).2 fun i => (dist_eq_norm _ _).trans_lt (a i)))⟩
lemma mem_G_empty_of_mem {σ : IsIntegralAutomorph} (h : σ ∈ u.G b) : σ ∈ u.G ∅ := ⟨h.1, h.2.1, by simp⟩
lemma of_empty3 (r : u.DegreeCompatible ∅ ρ) (a : u.AllAlgebraic b) : u.DegreeCompatible b ρ := ⟨a, r.2.1, fun σ s τ t => r.2.2.1 σ (mem_G_empty_of_mem s) τ (mem_G_empty_of_mem t),
  fun ε e => (r.2.2.2 ε e).imp fun _ h => ⟨h.1, fun σ s => h.2 σ (mem_G_empty_of_mem s)⟩⟩
lemma exists_flag_weights_trivial_mod (r : u.DegreeCompatible ∅ ρ) (j : ℕ) : ∃ b, u.AllAlgebraic b ∧ ∀ σ ∈ u.G ∅, (∀ a ∈ b, σ a = a) → gatherAt j (ρ σ) = 1 :=
  (r.2.2.2 _ (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-j : ℤ))).imp fun _ h => ⟨h.1, fun σ s f =>
    (reduce_eq_iff_norm_le.2 fun k k' => (h.2 σ s f k k').le).trans (map_one _)⟩
omit hp in
lemma conj_action_eq2 {g : SquareMatrix D.n ℂ} (i : IsUnit g) (a : harm D.L g) (e : g * ad D.L ℂ θ = ad D.L ℂ θ' * g) : θ' = g *ᵥ θ :=
  ad_injective D.mem (i.mul_right_cancel (e.symm.trans (a θ)))
lemma exists_eq_ad_of_harm (s : MainAssembly2 S) (r : u.DegreeCompatible ∅ ρ) (a : ∀ σ ∈ u.G ∅, harm D.L (ρ σ)) : ∃ θ, S u ρ = ad D.L ℂ θ := by
  have hAdEval : ∀ {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (A : SquareMatrix D.n R) i k l, ev j ((mvPolynomialX _ _ _ * ad D.L _ (Pi.single i 1) -
      ad D.L _ (mvPolynomialX _ _ _ *ᵥ Pi.single i 1) * mvPolynomialX _ _ _ : SquareMatrix D.n _) k l) A =
      (A * ad D.L R (Pi.single i 1) - ad D.L R (A *ᵥ Pi.single i 1) * A) k l := fun j A i k l => by
    change (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix _ k l = _
    have : (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix (mvPolynomialX _ _ _) = A :=
      Matrix.ext fun k l => MvPolynomial.eval₂Hom_X' j (fun i : Fin D.n × Fin D.n => A i.1 i.2) (k, l)
    rw [map_sub, map_mul, map_mul, ad_map_ringHom, ad_map_ringHom, comp_mulVec_map, sum_single_mul_eq, this]
  have hAdComm : ∀ i, ad D.L ℂ (S u ρ *ᵥ Pi.single i 1) = S u ρ * ad D.L ℂ (Pi.single i 1) - ad D.L ℂ (Pi.single i 1) * S u ρ := fun i =>
    (sub_eq_zero.1 (Matrix.ext fun k l => by
      have t := s.loc u ∅ ρ _ r (fun σ m => (hAdEval _ _ i k l).trans (congrFun (congrFun (sub_eq_zero.2
        (isHom_intMatrixToReal PadicInt.Coe.ringHom (a σ m) _)) k) l)) 2
      generalize S u ρ = Θ at t ⊢
      have e : ∀ A B E : SquareMatrix D.n (Polynomial ℂ), ∀ x : Polynomial ℂ, (1 + x • A) * E - (E + x • B) * (1 + x • A) =
          x • (A * E - E * A - B) - x ^ 2 • (B * A) := fun A B E x => by
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      rw [hAdEval, show ∑ i ∈ Finset.range 2, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C) =
        1 + (Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix Θ by simp [Finset.sum_range_succ], add_mulVec, one_mulVec, smul_mulVec, ad_add, ad_smul,
        e, ← sum_single_mul_eq Polynomial.C, ← comp_mulVec_map, ← ad_map_ringHom, ← ad_map_ringHom, ← map_mul, ← map_mul, ← map_sub, ← map_sub] at t
      exact (Polynomial.coeff_C_zero.symm.trans (Polynomial.coeff_X_mul _ 0).symm).trans
        (Polynomial.X_pow_dvd_iff.1 ((dvd_sub_left (dvd_mul_right _ _)).1 t) 1 one_lt_two))).symm
  refine exists_ad_of_derivation D.mem fun x => ?_
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_sum, ad_smul, hAdComm, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
omit hp in
lemma hDist7 {A : SquareMatrix n ℤ} {α : SquareMatrix n ℚ} {q : ℚ} (q0 : q ≠ 0) (h : queryKey A = q • α) : A.det = 0 ↔ α.det = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), Int.cast_det, show A.map _ = q • α from h, det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ q0)]
lemma main_theorem8 (fn : GaloisTransportOfHomomorphisms) {σ : IsIntegralAutomorph} {α : SquareMatrix D.n ℚ} {A : SquareMatrix D.n ℤ} {q : ℚ} (hA : queryKey A = q • α) (i : D.Hom D α) {a a' : SquareMatrix D.n ℤ_[p]}
    (m : CombinedMaskIndex C σ y y a) (m' : CombinedMaskIndex C σ (realMatrix α *ᵥ y) (realMatrix α *ᵥ y) a') :
    ∃ β B, queryKey B = q • β ∧ D.Hom D β ∧ realMatrix α *ᵥ y = realMatrix β *ᵥ y ∧ a' * intToPadicMatrix A = intToPadicMatrix B * a := by
  obtain ⟨w, k, r⟩ := mk_iff.1 m
  obtain ⟨w', k', r'⟩ := mk_iff.1 m'
  obtain ⟨v, k₁, o⟩ := C.inv _ _ _ _ k
  obtain ⟨β, j, ⟨d, A₀, B₀, d0, h1, h2, l⟩, e⟩ := fn D D C C σ α y y _ w w' i k k'
  have c : IsCoherentSeq w := (C.wf _ _ _ _ k).2.2.2.1
  have c' : IsCoherentSeq w' := (C.wf _ _ _ _ k').2.2.2.1
  have e1 := limMatrix_eq_of_congr l
  rw [limMatrix_mul w' fun _ => A₀, limMatrix_mul (fun _ => B₀) w, preservesLie_complexify, preservesLie_complexify, queryKey, queryKey, h1, h2, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
    evaluation_eq_and_mem_of_height_bounds d0] at e1
  have e2 : smooth_hypersurfaces_result (fun N => w' N * A) = ratMatrixToAlgebra (q • β) * smooth_hypersurfaces_result w := by
    rw [limMatrix_mul w' fun _ => A, preservesLie_complexify, hA, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, e1]
  obtain ⟨B, hB⟩ := exists_int_of_limMatrix_eq_rat ((c'.mul (.const A)).mul (C.wf _ _ _ _ k₁).2.2.2.1) (β := q • β) (by
    rw [limMatrix_mul (fun N => w' N * A) v, e2, mul_assoc, ← limMatrix_mul, limMatrix_eq_of_congr (v := fun _ => 1) fun N p => congr_one_mul_comm (o N p), limMatrix_const_one, mul_one])
  rw [hB, ← preservesLie_complexify, ← limMatrix_mul] at e2
  exact ⟨β, B, hB.symm, j, e, ext_of_gatherAt fun j => by
    rw [map_mul, map_mul, r, r', reduce_cast_int_matrix, reduce_cast_int_matrix, ← map_mul, ← map_mul]
    exact congr_iff_reduce_eq2.1 ((congr_iff_limMatrix_eq (c'.mul (.const A)) ((IsCoherentSeq.const B).mul c)).2 e2 _ blockProjectionMatrix)⟩
lemma hke (fn : GaloisTransportOfHomomorphisms) (s : MainAssembly2 S) {q : ℕ} {α : SquareMatrix D.n ℚ} (h : normProduct.IsBoundedIsogeny D D q α) (v : Val C S u y θ) (v' : Val C S u (normProduct.translateWitt α y) θ') :
    θ' = α.map (Rat.castHom ℂ) *ᵥ θ := by
  classical
  obtain ⟨q0, i, α', -, -, e, d⟩ := h
  obtain ⟨⟨m, -⟩, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  obtain ⟨A, hA⟩ : ∃ A : SquareMatrix D.n ℤ, queryKey A = (q : ℚ) • α := ⟨fun i j => (q * α i j).num, Matrix.ext fun i j =>
    Rat.coe_int_num_of_den_eq_one (d i j).1⟩
  have a0 := (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨K, hK⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_by_orbit (D := EntrywiseAnalyticAt.P.channelSide m)
  have hEntryBound : ∀ β B, queryKey B = (q : ℚ) • β → D.Hom D β → β.det ≠ 0 → ∀ i j, |(B i j : ℝ)| ≤ q * (K * (1 + ‖realMatrix β *ᵥ y‖)) :=
    fun β B h j z k l => by
    have : (B k l : ℝ) = q * realMatrix β k l := by simpa [realMatrix] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun h k) l)
    rw [this, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hK (realMatrix β) ⟨(((Rat.castHom ℝ).map_det β).symm.trans_ne ((map_ne_zero _).2 z)).isUnit,
      (realMatrix_mul_ad_eq_ad_mul j :)⟩ k l).1 q.cast_nonneg
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (q * (K * (1 + ‖realMatrix α *ᵥ y‖)) + q * (K * (1 + ‖realMatrix α *ᵥ y‖))) (Nat.one_lt_cast.2 hp.out.one_lt)
  obtain ⟨b, hScaled, hTag⟩ := exists_flag_weights_trivial_mod r N
  obtain ⟨b', first_index_card_le_two_pow_T, hTagPrime⟩ := exists_flag_weights_trivial_mod r' N
  have al : u.AllAlgebraic (b ∪ b') := fun a h => (Finset.mem_union.1 h).elim (hScaled a) (first_index_card_le_two_pow_T a)
  have c := s.exists_integral_conjugate u _ ρ ρ' (cartan_form_lie_y (intToPadicMatrix A)) (of_empty3 r al) (of_empty3 r' al) fun σ g => by
    obtain ⟨β, B, h, j, e1, e2⟩ := main_theorem8 fn hA i (k σ (mem_G_empty_of_mem g)) (k' σ (mem_G_empty_of_mem g))
    have z : β.det ≠ 0 := fun z => a0 ((hDist7 hq0 hA).1 (by
      have := congrArg det e2
      rwa [det_mul, det_mul, intToPadicMatrix, ← RingHom.map_det, ← RingHom.map_det, (hDist7 hq0 h).2 z, map_zero, zero_mul,
        ((isUnit_iff_isUnit_det _).1 (padic_rep_is_automorphism (k' σ (mem_G_empty_of_mem g))).1).mul_right_eq_zero, eq_intCast, Int.cast_eq_zero] at this))
    have := congrArg (gatherAt N) e2
    rw [map_mul, map_mul, hTag σ (mem_G_empty_of_mem g) fun a h => g.2.2 a (Finset.mem_union_left _ h),
      hTagPrime σ (mem_G_empty_of_mem g) fun a h => g.2.2 a (Finset.mem_union_right _ h), one_mul, mul_one, reduce_cast_int_matrix, reduce_cast_int_matrix] at this
    obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun k l => Int.eq_zero_of_abs_lt_dvd (congr_iff_reduce_eq2.2 this k l) (by
      have := ((abs_sub _ _).trans (add_le_add (hEntryBound _ _ hA i a0 k l) (e1 ▸ hEntryBound _ _ h j z k l :))).trans_lt hN
      exact_mod_cast this))
    rw [← padic_cast_mul, ← padic_cast_mul, e2]
  rw [t, t', show (cartan_form_lie_y (intToPadicMatrix A)).map u.j = (q : ℂ) • α.map (Rat.castHom ℂ) from Matrix.ext fun k l =>
    (map_intCast (u.j.comp PadicInt.Coe.ringHom) _).trans (by
      simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun hA k) l)), smul_mul_assoc, mul_smul_comm] at c
  exact conj_action_eq2 (((isUnit_iff_isUnit_det α).2 a0.isUnit).map (Rat.castHom ℂ).mapMatrix) (isHom_intMatrixToReal _ i.1)
    (smul_right_injective _ (Nat.cast_ne_zero.2 q0.ne') c)
lemma val_transport_of_basis_change (s : MainAssembly2 S) {u' : Upper p} {τ : IsIntegralAutomorph} {y' : Vec2 D.n ℝ} {a : SquareMatrix D.n ℤ_[p]} (i : EquivariantBasisChanges u u' τ) (m : CombinedMaskIndex C τ y y' a)
    (v : Val C S u y θ) (v' : Val C S u' y' θ') : θ' = (cartan_form_lie_y a).map u'.j *ᵥ (τ.toRingHom ∘ θ) := by
  obtain ⟨-, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  obtain ⟨b, m', e⟩ := exists_inv2 m
  have e' : ∀ c, a * (b * c) = c := fun c => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have r1 : u'.DegreeCompatible ∅ fun σ => b * (ρ' σ * a) := ⟨r'.1, by simp only [r'.2.1, one_mul, e], fun σ g σ' g' => by
    simp only [r'.2.2.1 σ g σ' g', mul_assoc, e'], fun ε p => (exists_level_norm_lt p).elim fun j q => (exists_flag_weights_trivial_mod r' j).imp fun c h => ⟨h.1, fun σ g f =>
      q _ _ (by rw [map_mul, map_mul, h.2 σ g f, one_mul, ← map_mul, e])⟩⟩
  have c := s.exists_integral_conjugate u' ∅ _ ρ' (cartan_form_lie_y a) r1 r' fun σ _ => by rw [← padic_cast_mul, ← padic_cast_mul, e']
  rw [s.nat u u' τ.toRingHom ∅ ∅ ρ _ i.1 (fun a => (i.2 a).2) r r1 fun σ g σ' g' h => padic_rep_unique
    ((show τ⁻¹ * (σ' * τ) = σ from RingEquiv.ext fun z => τ.symm_apply_eq.2 (h ⟨z, trivial⟩ ⟨_, trivial⟩ rfl)) ▸
      combinedMaskIndex_comp (combinedMaskIndex_comp m (k' σ' g')) m' :) (k σ g), t, t', show (ad D.L ℂ θ).map τ.toRingHom = _ from ad_map_ringHom τ.toRingHom θ] at c
  exact conj_action_eq2 ((padic_rep_is_automorphism m).1.map (u'.j.comp PadicInt.Coe.ringHom).mapMatrix) (isHom_intMatrixToReal (u'.j.comp PadicInt.Coe.ringHom) (padic_rep_is_automorphism m).2) c

omit hp in
theorem transfer_across_domain_assembly : transferFromInputs := fun fn _ rep inr approx_statement_of_theta_topology D C p _ S s => by
  have ex : ∀ (u : Upper p) y, HasRatioCoordsIn C u.K y → ∃ θ, Val C S u y θ := fun u y h => by
    obtain ⟨ρ, k, r⟩ := (rep D C p).2.2 _ y h
    have r' : u.DegreeCompatible ∅ ρ := ⟨by simp [Upper.AllAlgebraic], r.1, fun σ g τ g' => r.2.1 σ g.2.1 τ g'.2.1, fun ε e =>
      (r.2.2 ε e).imp fun b h => ⟨h.1, fun σ g => h.2 σ g.2.1⟩⟩
    exact (exists_eq_ad_of_harm s r' fun σ g => (padic_rep_is_automorphism (k σ g.2.1)).2).imp fun θ e => ⟨h, ρ, fun σ g => k σ g.2.1, r', e⟩
  refine ⟨fun u y h => existsUnique_of_exists_of_unique (ex u y h) fun θ θ' ⟨_, ρ, k, r, t⟩ ⟨_, ρ', k', r', t'⟩ => ad_injective D.mem ?_,
    fun Q i => ⟨fun u u' τ y y' θ θ' a j m n v v' => ?_, fun u j α y θ θ' h n v v' => ?_, fun u y θ c η ⟨m, ρ, k, r, t⟩ n hArg => ?_⟩⟩
  · simpa [t, t'] using s.exists_integral_conjugate u ∅ ρ ρ' 1 r r' fun σ g => by rw [padic_rep_unique (k σ g) (k' σ g), one_mul, mul_one]
  · rw [val_transport_of_basis_change s j m v v', n Q i, ← map_aeval_rat5]; rfl
  · rw [hke fn s h v v', n Q i]
  obtain ⟨π, hπ⟩ := (adLinear D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (ad_injective D.mem))
  obtain ⟨P, hP⟩ : ∃ P : ArithmeticCompatibleForms D.n ℂ, ∀ θ, eval (fun i => ad D.L ℂ θ i.1 i.2) P = aeval θ Q :=
    ⟨aeval (fun l => ∑ i, X i * .C (π (single i.1 i.2 1) l)) Q, fun θ => (map_aeval_rat5 _ _ _).trans (congrArg (aeval · Q) (funext fun l => by
      refine Eq.trans ?_ (congrFun ((congrArg π (matrix_eq_sum_single _).symm).trans (LinearMap.congr_fun hπ θ)) l)
      simp only [Function.comp_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fintype.sum_prod_type, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrFun ((π.map_smul _ _).symm.trans
        (congrArg π ((smul_single _ _ _ _).trans (congrArg _ (mul_one _))))) l))⟩
  obtain ⟨ε, e0, he⟩ := continuous_eval3 u.v.ν P (fun i => ad D.L ℂ θ i.1 i.2) hArg
  obtain ⟨η', e1, h1⟩ := s.continuous_eval3 u ∅ ρ r ε e0
  obtain ⟨ε', e2, h2⟩ := approx_statement_of_theta_topology D C p u.v y c η' m.1 n e1
  refine ⟨ε', e2, fun y' θ' v h => ?_⟩
  obtain ⟨γ, g, h3⟩ := h2 y' v.1.1 h
  obtain ⟨θ₁, v₁⟩ := ex u (act2 γ y') ⟨action_mem_domain2 g v.1.1, v.1.2.1, fun i j => (ratio_eq_of_proportional2 (theta_proportional_under_congruence (first_index_card_le_two_pow_T C) g v.1.1) j i).symm ▸ v.1.2.2 i j⟩
  have q := hke (α := normProduct.queryKey γ.1) fn s ⟨one_pos, (basisChange_of_mem_congruence g).2.2, _, (basisChange_of_mem_congruence (inv_mem g)).2.2, (cast_integral_matrix_inv_products γ).2, (cast_integral_matrix_inv_products γ).1, fun i j =>
    ⟨by simp, by simp [castMap2]⟩⟩ v ((actOn_intCast_eq_arithmeticAction γ y').symm ▸ v₁ :)
  obtain ⟨-, ρ₁, k₁, r₁, t₁⟩ := v₁
  rw [← (inr D C p).1 γ g Q i _ (Rat.castHom ℂ) θ', ← q, ← hP, ← hP]
  exact he _ fun i => by simpa only [t, t₁, Matrix.sub_apply] using h1 ρ₁ r₁ (fun σ g => h3 σ _ _ g.1 (k σ g) (k₁ σ g)) i.1 i.2

end PureShimura2.AdicBranch.M
