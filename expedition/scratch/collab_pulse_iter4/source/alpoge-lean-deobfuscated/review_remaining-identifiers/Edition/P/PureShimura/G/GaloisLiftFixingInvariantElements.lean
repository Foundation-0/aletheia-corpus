/- Reading edition
Shows evaluation values are unique, matrices respect inverses, and that a ring
automorphism lifted compatibly with a field automorphism fixes elements invariant under a
congruence subgroup, given finitely many fixed algebraic numbers.
-/

import P.PureShimura.M.ModelCompatibilityAndReductionHypotheses
import P.PureShimura.A.AutomorphicFunctionFrameworkInterfaces
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings
import P.PureShimura.F.FiniteSiegelCellCover
import P.PureShimura.I.IntegerMatrixReductionsModN
import P.PureShimura.P.PAdicLimitsAndRationalProjections

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix PureShimura2.normProduct CompatibleTransport
open MatrixGroup (AuxiliaryBounds TorsionExponents Is)
open MatrixGroup.AuxiliaryBounds (iota_injective eq_of_agree_on_eigenvectors rho_mul_apply ext_iota homogeneous_rho degree_mul4 extended_degree_pow homogeneous_algebraMap torusCoaction_map torusCoaction_homogeneous coeff_torusCoaction_homogeneous)
namespace boundConstant
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ε : m.κ ≃ Fin (C.r 3)} {W : CompatibleTransport D C s K}
  {ψ : W.F ≃+* T.F} {σ : ℂ ≃+* ℂ} {y y' x x' : Vec2 D.n ℝ} {u v : ℕ → SquareMatrix D.n ℤ} {M : ℕ} {a b : W.F} {z w : ℂ}
theorem exists_correction (m₀ : C.GaloisCompatibleData σ y y' u) (mk : C.GaloisCompatibleData σ x x' v) (l : IsPositiveMultipleOfThree M) (c : sameValueAt M (v M) (u M)) {L : ℕ} (p : 0 < L) :
    ∃ γ ∈ D.level2 M, ∃ w, C.GaloisCompatibleData σ (act2 γ x) x' w ∧ sameValueAt L (w L) (u L) := by
  obtain ⟨u', mu, hInvU⟩ := inv2 m₀
  obtain ⟨v', mv, hInvV⟩ := inv2 mk
  have t := mul_pos l.1 p
  obtain ⟨x₁, w', hX1, c'⟩ := exists_galoisLink_congruent mu t (l.2.mul_right L) (C.wf _ _ _ _ mk).2.1
  obtain ⟨γ, hGammaMem, rfl, hGammaSpec⟩ := exists_congr_relating_targets mv hX1
  obtain ⟨w, hWMem12, hPairIndep⟩ := inv2 hX1
  refine ⟨γ, mem_congruenceSubgroup_iff2.2 ⟨(mem_congruenceSubgroup_iff2.1 hGammaMem).1, congr_iff_reduce_eq2.2 ?_⟩, w, hWMem12, congr_iff_reduce_eq2.2 ?_⟩
  · rw [← mul_one (r M γ.1), ← (hInvV M l.1).1, ← mul_assoc, ← map_mul, ← congr_iff_reduce_eq2.1 (hGammaSpec M l.1), congr_iff_reduce_eq2.1 c,
      congr_iff_reduce_eq2.1 (dropUnit hX1 mu t (dvd_mul_right M L) c'), (hInvU M l.1).1, map_one]
  · rw [← mul_one (r L (w L)), ← (hInvU L p).1, ← mul_assoc, ← congr_iff_reduce_eq2.1 (dropUnit hX1 mu t (dvd_mul_left L M) c'), (hPairIndep L p).1, one_mul]
theorem hasValue_unique (h : W.consistentBlockSum y a z) (h' : W.consistentBlockSum y a w) : z = w := h.2.choose_spec.symm.trans h'.2.choose_spec
theorem ev_substitution (h : W.consistentBlockSum y a z) (h' : W.consistentBlockSum y b w) : W.consistentBlockSum y (a - b) (z - w) := by
  obtain ⟨t, p, rfl⟩ := h
  obtain ⟨-, q, rfl⟩ := h'
  exact ⟨t, sub_mem p q, map_sub (W.ev y) ⟨a, p⟩ ⟨b, q⟩⟩
theorem mem_logT_iff : a ∈ W.logT M ↔ ∀ γ ∈ D.level2 M, W.π (queryKey γ.1) a = a := by
  simp only [CompatibleTransport.logT, Subring.mem_iInf]
  rfl
theorem mat_inv (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm
theorem lift {Φ : T.R ≃+* T.R} (h : ∀ j f, T.extendedDegree j f → T.extendedDegree j (Φ f)) : ∃ Ψ : W.F ≃+* W.F, ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)) := by
  have h' : ∀ j f, T.extendedDegree j f → T.extendedDegree j (Φ.symm f) := fun j f d => by
    have := congrArg (·.coeff j) (torusCoaction_map Φ.toRingHom h (Φ.symm f))
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, torusCoaction_homogeneous d, Polynomial.coeff_monomial_same,
      Polynomial.coeff_map] at this
    rw [(RingEquiv.symm_apply_eq _).2 this]
    exact coeff_torusCoaction_homogeneous _ j
  refine upper_companion (T.φ.comp ψ.toRingHom) (T.ext Φ) (fun a => ?_) fun a => ?_ <;>
    obtain ⟨j, f, g, hFMem11, dg, e⟩ := (T.mem_const_range_iff _).1 ⟨ψ a, rfl⟩
  · obtain ⟨b, q⟩ := (T.mem_const_range_iff _).2 ⟨j, _, _, h j f hFMem11, h j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ (ψ.symm b)) = T.ext Φ (T.φ (ψ a)) by rw [ψ.apply_symm_apply, q, e, map_div₀, ext_iota, ext_iota]⟩
  · obtain ⟨b, q⟩ := (T.mem_const_range_iff _).2 ⟨j, _, _, h' j f hFMem11, h' j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ a) = T.ext Φ (T.φ (ψ (ψ.symm b))) by
      rw [ψ.apply_symm_apply, q, e, map_div₀, ext_iota, ext_iota, Φ.apply_symm_apply, Φ.apply_symm_apply]⟩
variable (o) in
def isCompatibleLift (C : D.ThetaFamilyData) (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix D.n ℤ) (Φ : T.R ≃+* T.R) : Prop := ∀ N (A : Subgroup T.G), 0 < N →
  (∀ g, ∀ γ ∈ D.level2 N, 1 * o.mat g = queryKey γ.1 * 1 → g ∈ A) → ∀ x x' v, C.GaloisCompatibleData σ (translateWitt 1 (o.pr x)) (translateWitt 1 (o.pr x')) v →
    sameValueAt (3 * N) (v (3 * N)) (u (3 * N)) → ∃ s : ℂˣ, T.SingleStepContraction σ Φ A x (s • x')
variable (hTLeL : Compat o m ε W ψ)
include hTLeL
theorem ext_fixes_invariant (h : a ∈ W.logT M) {G : T.G} {γ} (g : γ ∈ D.level2 M) (e : o.mat G = queryKey γ.1) :
    T.ext (T.ρ G).toRingEquiv (T.φ (ψ a)) = T.φ (ψ a) := by
  have p := hTLeL.pi G⁻¹ a
  rw [inv_inv, mat_inv, e, cast_inv2, mem_logT_iff.1 h _ (inv_mem g)] at p
  exact p.symm
variable {Φ : T.R ≃+* T.R} {Ψ : W.F ≃+* W.F} (m₀ : C.GaloisCompatibleData σ y y' u) (hd : ∀ j f, T.extendedDegree j f → T.extendedDegree j (Φ f)) (mv : isCompatibleLift o C σ u Φ)
  (hΨ : ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)))
include m₀ hd mv hΨ
theorem powAct (l : IsPositiveMultipleOfThree M) (h : a ∈ W.logT M) : W.HasBoundedDuplicationModel σ M (u M) a (Ψ a) := fun x x' v z mk c ev => by
  obtain ⟨X, rfl⟩ := o.im.1.ge ev.1
  obtain ⟨X', rfl⟩ := o.im.1.ge (C.wf _ _ _ _ mk).2.1
  obtain ⟨j, f, -, g, -, hFMem11, dg, hGNe7, e1, e2⟩ := (hTLeL.ev X a z).1 ev
  obtain ⟨A₁, hA1Spec, a1⟩ := T.exists_finite_valuation_conditions f
  obtain ⟨A₂, hA2Spec, a2⟩ := T.exists_finite_valuation_conditions g
  obtain ⟨N, hNPos, hN⟩ := (o.op _).1 ((T.up _ hA1Spec).2.1 _ hA2Spec)
  obtain ⟨γ, hGammaMat, w, hWMem12, hJetSpec⟩ := exists_correction m₀ mk l c (mul_pos three_pos hNPos)
  obtain ⟨G, hG⟩ := (o.inj.2 _).2 ⟨1, rationalAut_of_mem_congruenceSubgroup hGammaMat⟩
  obtain ⟨t, ht⟩ := mv N ((A₁ ⊓ A₂).comap (MulAut.conj G⁻¹).toMonoidHom) hNPos (fun h δ hDelta e => by
    obtain ⟨δ', hDeltaPrime, e'⟩ := exists_conj_mem_congruenceSubgroup (M := N) (rationalAut_of_mem_congruenceSubgroup hGammaMat) (δ := δ) (by rwa [one_pow, mul_one])
    rw [one_mul, mul_one] at e
    exact hN (G⁻¹ * h * G⁻¹⁻¹) δ' hDeltaPrime (by rw [inv_inv, map_mul, map_mul, e', mat_inv, hG, e])) (G • X) X' w
      (by rwa [translate_one, translate_one, o.eqv, hG, mulVec_castInt_eq]) hJetSpec
  have k : ∀ f, (∀ h ∈ A₁ ⊓ A₂, T.ρ h f = f) → T.ev (t • X') (Φ (T.ρ G f)) = σ (T.ev X f) := fun f hf => (ht _ fun h q => by
    conv_rhs => rw [← hf (G⁻¹ * h * G⁻¹⁻¹) q, ← rho_mul_apply, inv_inv, mul_assoc, mul_inv_cancel_left, rho_mul_apply]).trans (by rw [T.ev_smul_action])
  have bot : ∀ f, f ∈ T.fixedPoints ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  rw [(o.im.2 X' (t • X')).2 ⟨t, rfl⟩]
  refine (hTLeL.ev _ _ _).2 ⟨j, Φ (T.ρ G f), bot _, Φ (T.ρ G g), bot _, hd _ _ (homogeneous_rho hFMem11), hd _ _ (homogeneous_rho dg), ?_, ?_, ?_⟩
  · rw [k g fun h q => a2 h q.2]
    exact (map_ne_zero σ).2 hGNe7
  · have := congrArg (T.ext (T.ρ G).toRingEquiv) e1
    rw [map_mul, ext_fixes_invariant hTLeL h hGammaMat hG, ext_iota, ext_iota] at this
    rw [hΨ, ← ext_iota, ← ext_iota, ← map_mul]
    exact congrArg _ this
  · rw [k g fun h q => a2 h q.2, k f fun h q => a1 h q.1, ← map_mul, e2]
omit m₀ hd mv hΨ
theorem fixes_of_compatible (exceptionRateNNReal : FrobeniusNorm.ModularFormStatement) (l : IsPositiveMultipleOfThree M) (h : a ∈ W.logT M) : ∃ A : Finset AlgNumbers, ∀ {σ : ℂ ≃+* ℂ} {y y' u Φ} {Ψ : W.F ≃+* W.F},
    (∀ c ∈ A, σ c = c) → σ (C.ζ M) = C.ζ M → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) 1 → (∀ j f, T.extendedDegree j f → T.extendedDegree j (Φ f)) → isCompatibleLift o C σ u Φ →
      (∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a))) → Ψ a = a := by
  classical
  obtain ⟨j, f₀, g₀, hFMem11, dg, e⟩ := (T.mem_const_range_iff _).1 ⟨ψ a, rfl⟩
  obtain rfl | hGNe7 := eq_or_ne g₀ 0
  · rw [map_zero, div_zero, map_eq_zero, map_eq_zero] at e
    exact ⟨∅, fun _ _ _ _ _ _ _ => by rw [e, map_zero]⟩
  let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D.level2 M, 1 * o.mat g = queryKey γ.1 * 1}, fun ⟨γ, p, q⟩ ⟨δ, p', q'⟩ => ⟨γ * δ, mul_mem p p', by
    rw [one_mul, mul_one] at *
    rw [map_mul, q, q', cast_mul_val]⟩⟩, 1, one_mem _, by rw [map_one, Units.val_one, cast_one2]⟩, fun ⟨γ, p, q⟩ => ⟨γ⁻¹, inv_mem p, by
    rw [one_mul, mul_one] at *
    rw [mat_inv, q, cast_inv2]⟩⟩
  obtain ⟨w, wt⟩ := (C.base M l.1 l.2).1.full
  obtain ⟨b, c, hBPos, hCapacity⟩ := exceptionRateNNReal T D D o 1 C 3 m M w ⟨1, absoluteHeight_self⟩ three_pos dvd_rfl hTLeL.is.1 l.1 l.2 wt A fun _ => Iff.rfl
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero wt.1.ne'
  obtain ⟨ι, _, G, ⟨i₀, hi⟩, n⟩ := m.norm (Polynomial.C g₀)
  have n0 := n 0
  simp only [Polynomial.map_C, ← map_prod, Polynomial.coeff_C_zero, Polynomial.C_inj, RingHom.coe_coe] at n0 hi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi] at n0
  have dp : ∀ t : Finset ι, ∃ J, T.extendedDegree J (∏ i ∈ t, T.ρ (G i) g₀) := fun t => Finset.prod_induction _ (fun f => ∃ J, T.extendedDegree J f)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, degree_mul4 p q⟩) ⟨0, map_one (algebraMap MatrixGroup.AlgNumbers T.R) ▸ homogeneous_algebraMap 1⟩ fun _ _ => ⟨j, homogeneous_rho dg⟩
  obtain ⟨J, hJSpec⟩ := dp (Finset.univ.erase i₀)
  have h0 : ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ (T.ρ _).injective).2 hGNe7
  generalize ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ = h₁ at n0 hJSpec h0
  have hStepPow : ∀ f, T.extendedDegree j f → T.extendedDegree (w.succ * (j + J)) (f * h₁ * (g₀ * h₁) ^ w) := fun f p =>
    (show j + J + (j + J) * w = w.succ * (j + J) by rw [Nat.succ_eq_add_one]; ring) ▸ degree_mul4 (degree_mul4 p hJSpec) (extended_degree_pow (degree_mul4 dg hJSpec) w)
  have e2 : T.φ (ψ a) * T.ι (g₀ * h₁ * (g₀ * h₁) ^ w) = T.ι (f₀ * h₁ * (g₀ * h₁) ^ w) := by
    rw [e, mul_assoc g₀, mul_assoc f₀, map_mul, map_mul _ f₀, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ iota_injective).2 hGNe7)]
  have g2 : g₀ * h₁ * (g₀ * h₁) ^ w ≠ 0 := mul_ne_zero (mul_ne_zero hGNe7 h0) (pow_ne_zero _ (mul_ne_zero hGNe7 h0))
  have fg : g₀ * h₁ * (g₀ * h₁) ^ w ∈ T.fixedPoints A := fun g ⟨γ, p, q⟩ => by
    rw [map_mul, map_pow, n0 g ((hTLeL.is.1.level2 g).2 ⟨γ, roundedWeight_le_scaled l.2 p, q⟩)]
  have d1 := hStepPow f₀ hFMem11
  have d2 := hStepPow g₀ dg
  generalize g₀ * h₁ * (g₀ * h₁) ^ w = g at e2 g2 fg d2
  generalize f₀ * h₁ * (g₀ * h₁) ^ w = f at e2 d1
  have hFMem : f ∈ T.fixedPoints A := fun t ⟨γ, p, q⟩ => iota_injective (by
    have := congrArg (T.ext (T.ρ t).toRingEquiv) e2
    rw [map_mul, ext_fixes_invariant hTLeL h p ((one_mul _).symm.trans (q.trans (mul_one _))), ext_iota, ext_iota] at this
    exact this.symm.trans ((congrArg (fun r => T.φ (ψ a) * T.ι r) (fg t ⟨γ, p, q⟩)).trans e2))
  obtain ⟨P, p1, p2⟩ := hCapacity _ f hFMem d1
  obtain ⟨Q, hQDef, hQEq⟩ := hCapacity _ g fg d2
  refine ⟨P.coeffs ∪ Q.coeffs, fun {σ y y' u Φ Ψ} hA hz m₀ c1 hd mv hΨ => ψ.injective (T.φ.injective ?_)⟩
  have key : Φ f * g = f * Φ g := eq_of_agree_on_eigenvectors fun X' => by
    obtain ⟨u', mu, -⟩ := inv2 m₀
    obtain ⟨x₁, v', hVPrime, -⟩ := exists_galoisLink_congruent mu three_pos dvd_rfl (o.im.1.le ⟨X', rfl⟩)
    obtain ⟨v₁, hV1, -⟩ := inv2 hVPrime
    have hThreeLPos := mul_pos three_pos l.1
    obtain ⟨γ, -, v, mk, hGammaSpec2⟩ := exists_correction m₀ hV1 ⟨three_pos, dvd_rfl⟩
      (sameValueAt_trans (C.wf _ _ _ _ hV1).2.2.1 (sameValueAt_symm (C.wf _ _ _ _ m₀).2.2.1)) hThreeLPos
    obtain ⟨X, hX⟩ := o.im.1.ge (C.wf _ _ _ _ mk).1
    rw [← hX] at mk
    obtain ⟨t, ht⟩ := mv M A l.1 (fun g γ p q => ⟨γ, p, q⟩) X X' v (by rwa [translate_one, translate_one]) hGammaSpec2
    obtain ⟨-, -, ρ, hRhoMem, hρ⟩ := (C.ex M σ l.1 l.2 hz).2 _ _ _ mk (sameValueAt_trans (dropUnit mk m₀ hThreeLPos (dvd_mul_left M 3) hGammaSpec2) c1)
    have q : ∀ I, σ (T.ev X (b I)) = σ (c X) / (c X' * ρ ^ T.k) * T.ev X' (b I) := fun I => by
      have := ((hBPos I).2.2 X').1
      rw [((hBPos I).2.2 X).2, ((hBPos I).2.2 X').2, translate_one, translate_one, hρ]
      simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      field_simp
    have hEqF := (hd _ _ d1 t X').symm.trans ((ht f hFMem).trans (p2 ▸ aeval_homogenize6 p1 σ (fun a m => hA a (Finset.mem_union_left _ m)) _ _ b _ q))
    have hEqG := (hd _ _ d2 t X').symm.trans ((ht g fg).trans (hQEq ▸ aeval_homogenize6 hQDef σ (fun a m => hA a (Finset.mem_union_right _ m)) _ _ b _ q))
    rw [map_mul, map_mul]
    exact mul_left_cancel₀ (pow_ne_zero (w.succ * (j + J)) t.ne_zero) (by linear_combination T.ev X' g * hEqF - T.ev X' f * hEqG)
  have hExtEq := congrArg (T.ext Φ) e2
  have hIotaEq := congrArg T.ι key
  rw [map_mul, ext_iota, ext_iota, ← hΨ] at hExtEq
  rw [map_mul, map_mul, ← hExtEq, ← e2, mul_right_comm] at hIotaEq
  exact mul_right_cancel₀ ((map_ne_zero_iff _ iota_injective).2 g2) (mul_right_cancel₀ ((map_ne_zero_iff _ iota_injective).2 ((map_ne_zero_iff _ Φ.injective).2 g2)) hIotaEq)
end boundConstant
end PureShimura2.extendLie
