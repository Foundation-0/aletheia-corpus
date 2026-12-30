import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

theorem coeff_zero_aeval_uni_pow {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (uni p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      bar p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (O K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (O K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (bar p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (O K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (uni p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((bar p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (O K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (uni p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, bar]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem deg_single_coeff_zero {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ) (v : Var (fun _ : σ => m + 1))
    (hv : v.1.2 = 0) : deg p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [dv, hv, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem barCoeff : BarCoeff := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (JetTheory.Kb p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (JetTheory.Kb p)).injective p
  have hbar := coeff_zero_aeval_uni_pow p (JetTheory.Kb p) n (rho' (s := s) n k τ ρ u i)
  refine ⟨hbar, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkH : 1 ≤ kH k := by
    have h8 := Nat.one_le_pow 8 k hk
    unfold kH
    omega
  let v : Var (fun _ : Rl' κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : O (JetTheory.Kb p) (fun _ : Rl' κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdeg := deg_single_coeff_zero (σ := Rl' κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_dGe (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdeg.ge
  · refine (mem_dLe (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdeg]
    exact_mod_cast hkH
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_X, Nat.add_sub_cancel]
    rfl

end AbcNumberFields.E.Homog
