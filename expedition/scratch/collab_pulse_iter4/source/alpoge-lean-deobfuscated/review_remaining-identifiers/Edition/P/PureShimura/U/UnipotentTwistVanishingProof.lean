/- Reading edition
Proves rational matrix utilities and lifts of chains via nilpotent exponentials, then
combines these with Galois transport and p-adic inputs to establish vanishing of
polynomials on unipotent twists.
-/

import P.PureShimura.T.TraceDataAndWordPolynomials
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.HasPairedFlagTransfer.K
open Matrix Polynomial PureShimura2.L
open Lie (monoElt isAutomorphismMatrix)
open NormedSpace (exp)
open AdicBranch (ArithmeticCompatibleForms CombinedMaskIndex)
open hasTranslationInvariantSize (Invariant2)
variable {n m : ℕ} {D D₁ : Datum2} {y : Vec2 D.n ℝ}

theorem hConv2 (h : y ∈ D.X) : ∃ U, D.IsMinimalLie U y ∧ U ≤ D.partner y ∧ D.shiftDerivation (D.partner y) ≤ U := by
  obtain ⟨U, s, a, b⟩ : ∃ U, D.Sub U ∧ project2 (D.partner y) ⊓ D.pp y ≤ project2 U ∧ ∀ V, D.Sub V → project2 (D.partner y) ⊓ D.pp y ≤ project2 V → U ≤ V :=
    ⟨sInf {V | D.Sub V ∧ project2 (D.partner y) ⊓ D.pp y ≤ project2 V}, sInf_isSub fun _ => And.left, fun _ c => mem_realSpan_sInf_iff.2 fun _ d => d.2 c,
      fun V c d => sInf_le ⟨c, d⟩⟩
  have le := b _ (admissible_minimal_subspace h).2.1 inf_le_left
  have c : ∀ x ∈ D.partner y, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x ∈ project2 U := fun x k => a ⟨(compatible_of_admissible (admissible_minimal_subspace h)).2.2 x k, _, rfl⟩
  have e : ∀ w, w ∈ LinearGroup.commutatorPreimage D (D.partner y) U ↔ ∀ x ∈ D.partner y, ad D.L ℚ w *ᵥ x ∈ U := fun w => by simp [LinearGroup.commutatorPreimage, ad_mul_vec_antisymm w]
  refine ⟨U, ⟨⟨h, s, fun x k => c x (le k)⟩, fun V d f => b V d ((le_inf a inf_le_right).trans f)⟩, le, Submodule.span_le.2 ?_⟩
  rintro _ ⟨x, k, x', k', rfl⟩
  refine (e x).1 ((show D.partner y ≤ LinearGroup.commutatorPreimage D (D.partner y) U from sInf_le ⟨fun w p w' p' => (e _).2 fun z q => ?_, mem_real_span_iff_rho_add_central.2 fun φ => (e _).2 fun z q =>
    functional_comp_ad_mulVec φ y z ▸ mem_real_span_iff_rho_add_central.1 (c z q) φ⟩) k) x' k'
  rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((e w).1 p _ (le ((e w').1 p' z q))) ((e w').1 p' _ (le ((e w).1 p z q)))
theorem hIgnore {l : ℕ} [Fact l.Prime] (j : ℚ_[l] →+* ℂ) {u : ℕ → SquareMatrix n ℤ} {v : ℕ → SquareMatrix m ℤ} {a : SquareMatrix n ℤ_[l]} {b : SquareMatrix m ℤ_[l]} {α β}
    (h : IsRationallyIntertwined u v α β) (p : ∀ j i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i') (q : ∀ j i i', (l : ℤ_[l]) ^ j ∣ b i i' - v (l ^ j) i i') :
    complexPadicMatrix j b * ratMatrixToComplex α = ratMatrixToComplex β * complexPadicMatrix j a := by
  obtain ⟨d, A, B, d0, e, f, c⟩ := h
  have k : b * A.map Int.cast = B.map Int.cast * a := Matrix.ext fun i i' => sub_eq_zero.1 (by_contra fun z => by
    obtain ⟨s, t⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.p_nonunit z
    have := dvd_sub (dvd_add (Int.cast_dvd_cast (α := ℤ_[l]) _ _ (c _ (pow_pos (NeZero.pos l) (s + 1)) i i')) (by
      exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (q (s + 1) i r).mul_right (A r i')))
      (by exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (p (s + 1) r i').mul_left (B i r))
    exact t (show _ ∣ ∑ r, b i r * A r i' - ∑ r, B i r * a r i' by simpa [Matrix.mul_apply, mul_sub, sub_mul] using this))
  have g : ∀ {A : Matrix (Fin m) (Fin n) ℤ} {α}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
      (A.map Int.cast).map (j.comp PadicInt.Coe.ringHom) = (d : ℂ) • ratMatrixToComplex α := fun e => Matrix.ext fun i i' => by
    simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i i')
  replace k := Matrix.map_mul.symm.trans ((congrArg (Matrix.map · (j.comp PadicInt.Coe.ringHom)) k).trans Matrix.map_mul)
  rw [g e, g f, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') k
theorem exists_evalEntries_mul_mul (Q : ArithmeticCompatibleForms m ℂ) (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ) :
    ∃ Q', ∀ g : SquareMatrix n ℂ, evalEntries Q' g = evalEntries Q (X * g * Y) :=
  ⟨Q.aeval fun i => ∑ b, (∑ a, .C (X i.1 a) * .X (a, b)) * .C (Y b i.2), fun g => (MvPolynomial.comp_aeval_apply _
    (MvPolynomial.aeval _) Q).trans (congrArg (Q.eval ·) (funext fun i => by simp [Matrix.mul_apply]))⟩
theorem exists_int_lift_of_reduction {α : Matrix (Fin m) (Fin n) ℚ} (h : Function.Injective α.mulVec) : ∃ β : Matrix (Fin n) (Fin m) ℚ, β * α = 1 :=
  let ⟨f, e⟩ := (toLin' α).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
theorem ratCastMatrix_mul3 {k : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin k) ℚ) : ratMatrixToComplex (α * β) = ratMatrixToComplex α * ratMatrixToComplex β :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem ratCastMatrix_one2 : ratMatrixToComplex (1 : SquareMatrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem ratCast_mul_segmentProfile (α : Matrix (Fin m) (Fin n) ℚ) (y : Vec2 n ℝ) : ratMatrixToComplex α *ᵥ segmentProfile y = segmentProfile (realMatrix α *ᵥ y) :=
  (mulVec_smul _ _ _).trans (congrArg _ (funext fun i => by simp [mulVec, dotProduct, permutationTags, realMatrix]))
theorem chain_of_normal {φ : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : ∀ x, φ * ad D₁.L ℂ x = ad D.L ℂ (φ *ᵥ x) * φ) {c : Vec2 D.n ℂ}
    (z : ad D.L ℂ c * φ = 0) {x x' : Vec2 D₁.n ℂ} (a : ValuationFieldModels D.L (φ *ᵥ x + c)) (k : HasBoundedDuplicationModel (monoElt D₁.L ℂ) x x') : ∃ l : List (Vec2 D.n ℂ),
      (∀ Z ∈ l, (∃ w, Z = φ *ᵥ w) ∧ ad D.L ℂ Z ^ 3 = 0) ∧ isAutomorphismMatrix D.L (l.map D.e2).prod ∧ (l.map D.e2).prod *ᵥ (φ *ᵥ x + c) = φ *ᵥ x' + c := by
  have s : ∀ a b, φ *ᵥ a + c - (φ *ᵥ b + c) = φ *ᵥ (a - b) := fun a b => by rw [add_sub_add_right_eq_sub, mulVec_sub]
  have b : ∀ a b, monoElt D.L ℂ (φ *ᵥ a + c) (φ *ᵥ b + c) = φ *ᵥ monoElt D₁.L ℂ a b := fun a b => by
    rw [monoElt, monoElt, ad_add, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_antisymm _ c, ad_mulVec_self]
    simp only [mulVec_mulVec, z, h, zero_mulVec, neg_zero, add_zero]
  induction k with
  | refl => exact ⟨[], by simp, ⟨isUnit_one, fun x => by simp⟩, one_mulVec _⟩
  | @tail _ q k e i =>
    obtain ⟨l, l1, hMapsTo12, hlSpec⟩ := i
    obtain ⟨Z, hZOrth, hTopGram, hRatio⟩ := modularAction (y := φ *ᵥ q + c) (chainRelated_preserves_cube_and_trace (hasBoundedDuplicationModel_map (φ *ᵥ · + c) _ s b k) a).1
      (by rw [b, s, s]; exact e.imp (congrArg _) (congrArg _))
    exact ⟨Z :: l, List.forall_mem_cons.2 ⟨⟨hZOrth.elim (fun e => ⟨_, e.trans (s _ _)⟩) fun e => ⟨_, e.trans (s _ _)⟩, hTopGram⟩, l1⟩,
      ⟨(IsUnit.of_mul_eq_one _ (e2_mul_e2_neg hTopGram)).mul hMapsTo12.1, (isAut_exp_of_ad_cube_zero hTopGram).mul hMapsTo12.2⟩, (mulVec_mulVec _ _ _).symm.trans (hlSpec ▸ hRatio.symm)⟩

theorem derivation_kernel_bound : unipotentTwistAssembly := fun _ _ hDefinable hLowerAux _ galois_transport_of_inputs hKernel hul S ht D y k hk l _ j => by
  obtain ⟨_, t, u1, hUSpec⟩ := hConv2 hk.1
  obtain ⟨D₁, φ, hProgression, i, rfl⟩ := galois_transport_of_inputs.1 D _ y t
  obtain ⟨D', α, U₀, ho, i', ⟨s1, E, p, s2, hThreeIter⟩, m, hMem⟩ := hul D₁ hProgression.1
  obtain ⟨r₀, _, r2, hR0Spec⟩ := hLowerAux D' U₀ ⟨s1, E, p, s2, hThreeIter⟩
  have hHo := ho.2 _ hProgression.1.1.1
  obtain ⟨a1, a2⟩ := galois_transport_of_inputs.2 D₁ D (S.C _) (S.C _) φ _ y hProgression
  obtain ⟨a3, hA3Spec⟩ := galois_transport_of_inputs.2 D₁ D' (S.C _) (S.C _) α D₁.y₀ _ ⟨hProgression.1, hHo, fun x _ => ⟨fun x' _ => by
    rw [mulVec_mulVec, ho.1, mulVec_mulVec], by rw [← realMatrix_mulVec_cast, mulVec_mulVec, mulVec_mulVec, realMatrix_mul_ad_eq_ad_mul ho]; rfl⟩⟩
  obtain ⟨k₁, l1, h1⟩ := (a2 k).1 i hk
  obtain ⟨k₂, hMapsTo12, h2⟩ := (hA3Spec k₁).2 ho rfl h1
  obtain ⟨h', c', hu⟩ := ht D' ⟨E, p, s2⟩ r₀ r2 _ k₂ (hR0Spec _ hHo (mem_realSpan_comap_iff.1 (mem_real_span_iff_rho_add_central.2 fun _ => m _))) h2 l j
  obtain ⟨ρ, hRhoSpec, -⟩ := hKernel D _ k y l hk
  obtain ⟨ρ₁, hRho1Spec, -⟩ := hKernel D₁ _ k₁ _ l h1
  obtain ⟨ψ, e1⟩ := exists_int_lift_of_reduction i
  obtain ⟨β, e2⟩ := exists_int_lift_of_reduction i'
  replace e2 := (ratCastMatrix_mul3 _ _).symm.trans ((congrArg ratMatrixToComplex e2).trans ratCastMatrix_one2)
  have hα : ∀ x, ratMatrixToComplex α * ad D₁.L ℂ x = ad D'.L ℂ (ratMatrixToComplex α *ᵥ x) * ratMatrixToComplex α := intertwine_ad_map (Rat.castHom ℂ) ho.1
  have hφ : ∀ x, ratMatrixToComplex φ * ad D₁.L ℂ x = ad D.L ℂ (ratMatrixToComplex φ *ᵥ x) * ratMatrixToComplex φ := intertwine_ad_map (Rat.castHom ℂ) fun x => ext_iff_mulVec.2 fun x' => by
    rw [← mulVec_mulVec, (hProgression.2.2 x trivial).1 x' trivial, mulVec_mulVec]
  have g : ∀ σ a, Invariant2 k₂ σ → CombinedMaskIndex (S.C D') σ _ _ a → complexPadicMatrix j a * ratMatrixToComplex α = ratMatrixToComplex α * complexPadicMatrix j (ρ₁ σ) ∧ complexPadicMatrix j (ρ σ) * ratMatrixToComplex φ = ratMatrixToComplex φ * complexPadicMatrix j (ρ₁ σ) :=
    fun σ a f ⟨w, p, q⟩ =>
      let ⟨_, p1, hEqFirst2⟩ := ((hRho1Spec σ fun z h => f z (hMapsTo12 h)).1 _).2 rfl
      let ⟨_, p2, hEqSecond⟩ := ((hRhoSpec σ fun z h => f z (hMapsTo12 (l1 h))).1 _).2 rfl
      ⟨hIgnore j (a3 _ _ _ p1 p) hEqFirst2 q, hIgnore j (a1 _ _ _ p1 p2) hEqFirst2 hEqSecond⟩
  have lin : ∀ X Y Z : SquareMatrix D'.n ℂ, (∀ σ a, Invariant2 k₂ σ → CombinedMaskIndex (S.C D') σ _ _ a → X * complexPadicMatrix j a * Y = Z) → X * ad D'.L ℂ h' * Y = 0 :=
    fun X Y Z h => by
      have k : ∀ z, z ≠ 0 → X * tripotentPow (ad D'.L ℂ h') z * Y = Z := fun z z0 => Matrix.ext fun a b => by
        obtain ⟨Q, e⟩ := exists_evalEntries_mul_mul (.X (a, b) - .C (Z a b)) X Y
        simpa [evalEntries, sub_eq_zero] using (e _).symm.trans (hu Q (fun σ a f m => by rw [e, h σ a f m]; simp [evalEntries]) z z0)
      have := sub_eq_zero.2 ((k 2 two_ne_zero).trans (k 2⁻¹ (inv_ne_zero two_ne_zero)).symm)
      rwa [← sub_mul, ← mul_sub, show tripotentPow _ 2 - tripotentPow _ 2⁻¹ = (3 / 2 : ℂ) • ad D'.L ℂ h' by simp only [tripotentPow, inv_inv]; module,
        mul_smul_comm, smul_mul_assoc, smul_eq_zero_iff_right (by norm_num)] at this
  have n1 : ad D'.L ℂ h' * ratMatrixToComplex α = ratMatrixToComplex α * (ratMatrixToComplex β * ad D'.L ℂ h' * ratMatrixToComplex α) := by
    have := congrArg (· * ratMatrixToComplex α) (lin (1 - ratMatrixToComplex α * ratMatrixToComplex β) (ratMatrixToComplex α * ratMatrixToComplex β) 0 fun σ a f m => by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (ratMatrixToComplex α), (g σ a f m).1, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc _ (ratMatrixToComplex β), e2]
      simp)
    simpa only [Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.zero_mul, sub_eq_zero] using this
  obtain ⟨h, hHSpec⟩ := exists_ad_of_derivation D₁.mem (δ := ratMatrixToComplex β * ad D'.L ℂ h' * ratMatrixToComplex α) fun x => by
    generalize ratMatrixToComplex β * ad D'.L ℂ h' * ratMatrixToComplex α = δ at n1
    have : ratMatrixToComplex α * ad D₁.L ℂ (δ *ᵥ x) = ratMatrixToComplex α * (δ * ad D₁.L ℂ x - ad D₁.L ℂ x * δ) := by
      rw [hα, mulVec_mulVec, ← n1, ← mulVec_mulVec, ad_bracket_eq_commutator, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, n1, ← hα,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, n1, ← hα, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, e2, one_mul] using congrArg (ratMatrixToComplex β * ·) this
  rw [hHSpec] at n1
  have c := hMem _ h h' (ratCast_mul_segmentProfile α _ ▸ cube_condition_of_real_mem (connectedComponentIn_subset _ _ hHo)) (ratCast_mul_segmentProfile α _ ▸ c') n1 fun b z => by
    refine (Submodule.span_le (p := LinearMap.ker (ad D'.L ℂ h').mulVecLin)).2 ?_ ((mem_span_iff_functionals
      (U := D'.lieCenter (LinearMap.range α.mulVecLin))).2 fun f => mem_centralizer_iff2.2 ?_)
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨d, B, -, d0, e, -⟩ := LinearGroup.exists_common_denominator_vec x x
      have e' : (vecMulVec B 1).map (Int.cast : ℤ → ℚ) = (d : ℚ) • vecMulVec x (1 : Vec2 D'.n ℚ) := Matrix.ext fun s t => by
        simpa [vecMulVec, matrixCentralizer] using congrFun e s
      have hB := mem_realSpan_centralizer_iff.1 (cast_mem_realSpan (e ▸ Submodule.smul_mem _ _ a : matrixCentralizer B ∈ _)) (realMatrix α *ᵥ D₁.y₀)
        (mem_realSpan_comap_iff.1 (mem_real_span_iff_rho_add_central.2 fun _ => LinearMap.mem_range_self _ _))
      have := lin 1 (ratMatrixToComplex (vecMulVec x 1)) _ fun σ a f ⟨w, p, q⟩ => (congrArg (· * _) (one_mul _)).trans (hIgnore j (u := 1) (a := 1)
        ⟨d, _, _, d0, e', e', fun N hN s t => by
          rw [Pi.one_apply, mul_one]
          simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using hDefinable D' _ σ _ w p B hB N s hN⟩
        (fun _ s t => by simp [one_apply]) q)
      rw [one_mul] at this
      exact funext fun s => by simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using congrFun₂ this s s
    rintro _ ⟨x, rfl⟩
    have := congrArg (· *ᵥ fun i => (x i : ℂ)) z
    simp only [← mulVec_mulVec, ad_mul_vec_antisymm b, zero_mulVec, neg_eq_zero] at this
    rw [show ad D'.L ℂ _ = ratMatrixToComplex (ad D'.L ℚ (α *ᵥ x)) from Matrix.ext fun s t => by simp [ad, Matrix.sum_apply, mulVec, dotProduct]] at this
    exact funext fun s => by simpa [mulVec, dotProduct, ← Rat.smul_def] using congrArg f (congrFun this s)
  have z : ad D.L ℂ (segmentProfile y - ratMatrixToComplex φ *ᵥ segmentProfile D₁.y₀) * ratMatrixToComplex φ = 0 := by
    rw [ad_sub, Matrix.sub_mul, ← hφ, segmentProfile, segmentProfile, ad_smul, ad_smul, Matrix.smul_mul, Matrix.mul_smul,
      ad_complexify, ad_complexify, sub_eq_zero]
    refine congrArg _ (Matrix.ext fun s t => ?_)
    simpa [Matrix.mul_apply, mulVec, dotProduct, countable_algebraicClosure_rat, realMatrix, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)] using
      congrArg Complex.ofReal (congrFun (hProgression.2.2 (Pi.single t 1) trivial).2 s)
  obtain ⟨w, hWMem, hWAux, hWSpec⟩ := chain_of_normal (φ := ratMatrixToComplex φ) hφ z (by rw [add_sub_cancel]; exact cube_condition_of_real_mem (connectedComponentIn_subset _ _ hk.1)) c
  rw [add_sub_cancel] at hWSpec
  refine ⟨_, w.get, _, fun s => (hWMem _ (w.get_mem s)).imp_left ?_, rfl, fun A Q a q x x0 => ?_⟩
  · rintro ⟨v, e⟩
    rw [e, mulVec_eq_sum]
    exact sum_mem fun t _ => (op_smul_eq_smul (v t) ((ratMatrixToComplex φ)ᵀ t)).symm ▸ Submodule.smul_mem _ (v t) (Submodule.subset_span
      ⟨_, cast_mem_realSpan (u1 ⟨Pi.single t 1, rfl⟩), funext fun r => by simp [permutationTags, countable_algebraicClosure_rat]⟩)
  obtain ⟨B, rfl⟩ : ∃ B, A = φ * B := ⟨ψ * A, ext_iff_mulVec.2 fun v => by
    obtain ⟨v', e⟩ := hUSpec (a v)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVecLin_apply, mulVec_mulVec v' ψ, e1, one_mulVec]⟩
  obtain ⟨Q', e⟩ := exists_evalEntries_mul_mul Q (ratMatrixToComplex φ * ratMatrixToComplex β) (ratMatrixToComplex α * ratMatrixToComplex B)
  have k : ∀ {X : SquareMatrix D'.n ℂ} {Y : SquareMatrix D₁.n ℂ}, X * ratMatrixToComplex α = ratMatrixToComplex α * Y → ratMatrixToComplex φ * ratMatrixToComplex β * X * (ratMatrixToComplex α * ratMatrixToComplex B) = ratMatrixToComplex φ * Y * ratMatrixToComplex B := fun h => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (ratMatrixToComplex α), h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ratMatrixToComplex β), e2, Matrix.mul_one]
  rw [List.ofFn_comp' w.get, List.ofFn_get, show 1 + _ + _ = tripotentPow (ad D.L ℂ (segmentProfile y)) x by
    simp only [tripotentPow, Datum2.bracket2, Datum2.pm, Datum2.complexAdjoint, segmentProfile, ad_smul, _root_.smul_pow, neg_sq, Complex.I_sq]; module, ← wordPolynomial_intertwine (hWAux.2 _).symm,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hWAux.1), hWSpec, ratCastMatrix_mul3, ← Matrix.mul_assoc,
    wordPolynomial_intertwine (B := ad D₁.L ℂ h) (by rw [ad_add, Matrix.add_mul, z, add_zero]; exact (hφ h).symm), ← k (wordPolynomial_intertwine n1 x), ← e]
  refine hu Q' (fun σ b f m => ?_) x x0
  rw [e, k (g σ b f m).1, ← (g σ b f m).2, Matrix.mul_assoc, ← ratCastMatrix_mul3]
  exact q σ _ (fun z h => f z (hMapsTo12 (l1 h))) (((hRhoSpec σ fun z h => f z (hMapsTo12 (l1 h))).1 _).2 rfl)

end PureShimura2.HasPairedFlagTransfer.K
