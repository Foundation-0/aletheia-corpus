module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private lemma mem_twistedThetaRelations_iff (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ)
    (P : MvPolynomial (Characteristic g M) ℂ) :
    P ∈ twistedThetaRelations ℂ (RingHom.id ℂ) τ M σ ε ↔
      ∀ z, eval (fun c => ε c * thetaFunction M τ z (σ c)) P = 0 := by
  rw [twistedThetaRelations, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => ε c * thetaFunction M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
      (fun c z => ε c * thetaFunction M τ z (σ c)) P) z =
        eval (fun c => ε c * thetaFunction M τ z (σ c)) P := h
  rw [Pi.zero_apply, h']

private lemma mem_twistedThetaRelations_refl_iff (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (Characteristic g M) ℂ) :
    P ∈ twistedThetaRelations ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) ↔
      ∀ z, eval (fun c => thetaFunction M τ z c) P = 0 := by
  rw [mem_twistedThetaRelations_iff]
  simp only [one_mul, Equiv.refl_apply]

private lemma apply_eval_eq_eval_map (φ : ℂ →+* ℂ) (x : Characteristic g M → ℂ)
    (P : MvPolynomial (Characteristic g M) ℂ) :
    φ (eval x P) = eval (fun c => φ (x c)) (P.map φ) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem conjugateThetaAtOf_holds : ConjugateThetaAtOf := by
  intro hhom hprime htrd hpeq hconjtrd g M hM hg hM2 hM2d exists_place_above₆ φ k hk hφ σ hσ τ hτ
  obtain ⟨τ', κ, hτ', hnull, hpt⟩ := exists_place_above₆ φ k hk hφ σ hσ τ hτ
  set ε : Characteristic g M → ℂ := twistScalar M k
  have hmpr : ∀ P : MvPolynomial (Characteristic g M) ℂ,
      (∀ z, eval (fun c => ε c * thetaFunction M τ' z (σ c)) (P.map (φ : ℂ →+* ℂ)) = 0) →
        ∀ z, eval (fun c => thetaFunction M τ z c) P = 0 := by
    intro P hP z
    obtain ⟨r, z', hrz⟩ := hpt z
    have h0 := hhom g M τ' σ ε hg hM hτ' (P.map (φ : ℂ →+* ℂ)) hP r z'
    rw [← hrz] at h0
    have h1 : (φ : ℂ →+* ℂ) (eval (fun c => thetaFunction M τ z c) P) = 0 := by
      rw [apply_eval_eq_eval_map]
      exact h0
    exact (map_eq_zero_iff (φ : ℂ →+* ℂ) φ.injective).1 h1
  refine ⟨τ', κ, hτ', hnull, fun P => ⟨?_, hmpr P⟩⟩
  set I := twistedThetaRelations ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) with hI
  set J := twistedThetaRelations ℂ (RingHom.id ℂ) τ' M σ ε
  have hJI : J ≤ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I := by
    intro Q hQ
    have hQφ : (Q.map (φ.symm : ℂ →+* ℂ)).map (φ : ℂ →+* ℂ) = Q := by
      rw [MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ :=
        RingHom.ext fun a => φ.apply_symm_apply a
      rw [this, MvPolynomial.map_id]
    have hmem : Q.map (φ.symm : ℂ →+* ℂ) ∈ I := by
      rw [hI, mem_twistedThetaRelations_refl_iff]
      apply hmpr
      rw [hQφ]
      exact (mem_twistedThetaRelations_iff τ' σ ε Q).1 hQ
    rw [← hQφ]
    exact Ideal.mem_map_of_mem _ hmem
  have hIp : I.IsPrime := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
  have hJp : J.IsPrime := hprime g M τ' σ ε hτ'
  have hmapp : (Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (MvPolynomial.mapEquiv (Characteristic g M) φ) (I := I)
    exact this
  have hind := hconjtrd (Characteristic g M) φ I (g + 1)
    (htrd g M τ (Equiv.refl _) (fun _ => 1) hg hM2 hM2d hτ (fun _ => one_ne_zero)).1
  have hnot := (htrd g M τ' σ ε hg hM2 hM2d hτ' (fun c => Complex.exp_ne_zero _)).2
  have heq : J = Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
    hpeq (Characteristic g M) J _ (g + 1) hJp hmapp hJI hind hnot
  intro hP
  have hPI : P ∈ I := by
    rw [hI, mem_twistedThetaRelations_refl_iff]
    exact hP
  have hPJ : P.map (φ : ℂ →+* ℂ) ∈ J := by
    rw [heq]
    exact Ideal.mem_map_of_mem _ hPI
  exact (mem_twistedThetaRelations_iff τ' σ ε _).1 hPJ

end AbcNumberFields.ThetaHeights
