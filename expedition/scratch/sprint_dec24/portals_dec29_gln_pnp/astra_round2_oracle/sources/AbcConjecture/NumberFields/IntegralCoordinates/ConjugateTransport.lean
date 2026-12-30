module

public import AbcConjecture.NumberFields.IntegralCoordinates.ChangeOfTowers

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
namespace TransportOfPartsAux
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField

section Gen
variable {K : Type} [Field K]

theorem map_le_of_mono {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)

theorem dLe_of_dEq' {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : O K dep}
    (h : Q ∈ dEq p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun b hb => (mem_dEq.1 h b hb).le.trans hγ

theorem dLe_mono' {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : O K dep}
    (h : Q ∈ weightedDegreeLE p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun b hb => (mem_dLe.1 h b hb).trans hγ

theorem null₀_mono (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (O K fun _ : ν => n)) : null₀ p K n k r ≤ null₀ p K n k' r := by
  unfold null₀
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => dLe_mono' hQ ?_)
  exact_mod_cast hk

end Gen

theorem self_le_integralCoordDegreeBound (k : ℕ) : k ≤ integralCoordDegreeBound k := (Nat.le_self_pow two_ne_zero k).trans (sq_le_integralCoordDegreeBound k)

section Bar
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem prod_coeff0 {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]

end Bar

theorem psi_U (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (JetTheory.Kb p)))) (hBar : ChangeTowersBar)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (changeTowers p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (X (u j, i))) ^ e) ∈
      Submodule.span (JetTheory.Kb p) {bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (MvPolynomial.map (Int.castRingHom _) (basisPlace co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (changeTowers p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ)))) (bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (X (u j, i))) =
      bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => hBar p (JetTheory.Kb p) ι d n _ (u j, i)
  have hA : (changeTowers p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ)))) (∏ i, bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (JetTheory.Kb p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (rename (fun a => (u j, a)) (map (Int.castRingHom (JetTheory.Kb p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p)),
      prod_coeff0 p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, hE2⟩ : ∃ E : ℤ, basisPlace co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (MvPolynomial.map (Int.castRingHom _) (basisPlace co Nf z u j)) =
      (E : (JetTheory.Kb p)) • bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (rename (fun a => (u j, a)) (map (Int.castRingHom (JetTheory.Kb p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have hE3 : (E : (JetTheory.Kb p)) * (E : (JetTheory.Kb p)) = 1 := by rw [← Int.cast_mul, hE2, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (JetTheory.Kb p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (JetTheory.Kb p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, hE3, one_pow, mul_one]

theorem pt_eq (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (JetTheory.Kb p))) (hpΔ : ¬ (p : ℤ) ∣ Δ)
    (hco : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (JetTheory.Kb p) (JetTheory.Kb p)) (Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (JetTheory.Kb p))) = σ x := by
  have hmap : ∀ w : (WittVector p (JetTheory.Kb p)), WittVector.map (algebraMap (JetTheory.Kb p) (JetTheory.Kb p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (JetTheory.Kb p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (JetTheory.Kb p))).coeff 0 = (Δ : (JetTheory.Kb p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (JetTheory.Kb p))) Δ
    rw [h0]
    intro h
    exact hpΔ ((CharP.intCast_eq_zero_iff (JetTheory.Kb p) p Δ).1 h)
  simp only [hmap]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (JetTheory.Kb p))) =
        Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [hco x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

end TransportOfPartsAux

open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField

theorem transport_of_parts : TransportOfParts := by
  intro hDeg hEv hBar hNull hTau hN0 hRelW hIsIntegrallyClosedInGenericFibre F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ _hdk _hn hNf hρ hrel hpΔ hσ hvan G hG
  have hN := hIsIntegrallyClosedInGenericFibre F d θ f Δ co Nf p σ hθ hNf hσ
  have hv : ev (JetTheory.Kb p) (fun _ : ι × Fin d => n) (auxiliaryPoint p (JetTheory.Kb p) (fun q : ι × Fin d => co (z q.1) q.2)) ((changeTowers p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine hvan _ (hNull p (JetTheory.Kb p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (integralCoordDegreeBound k) s (changeTowers p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + weightShift k) γ (fun j => γ j + weightShift k * k)
      (fun j _ => (∏ i, bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (X (u j, i))) ^ g j)
      (fun j _ => bar p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (MvPolynomial.map (Int.castRingHom _) (basisPlace co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine TransportOfPartsAux.map_le_of_mono _ _ _ fun P hP a ha => ?_
      have hd := hDeg p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine TransportOfPartsAux.dLe_of_dEq' hd ?_
      have h1 : deg p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := mem_dLe.1 hP a ha
      exact h1.trans (by exact_mod_cast TransportOfPartsAux.self_le_integralCoordDegreeBound k)
    · intro j _
      refine TransportOfPartsAux.map_le_of_mono _ _ _ fun P hP a ha => ?_
      have hP1 : deg p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        mem_dLe.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : deg p (fun q : ι × Fin d => τ q.1) a ≤ γ j := mem_dLe.1 (Submodule.mem_inf.1 hP).2 a ha
      have hd1 := TransportOfPartsAux.dLe_of_dEq' (hDeg p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have hd2 := TransportOfPartsAux.dLe_of_dEq' (hDeg p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ weightShift k := by unfold weightShift; positivity
      have h3 := hTau p (JetTheory.Kb p) (ι × Fin d) n k (fun q => τ q.1) (weightShift k) (γ j) hδ (Submodule.mem_inf.2 ⟨hd1, hd2⟩)
      exact Submodule.mem_inf.2 ⟨TransportOfPartsAux.dLe_mono' hd1 (by exact_mod_cast TransportOfPartsAux.self_le_integralCoordDegreeBound k), h3⟩
    · exact (hN0 p (JetTheory.Kb p) (ι × Fin d) κ d n k (changeTowers p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p)) (ρ' i))
        (hRelW F d ι κ n k θ f Δ co ρ' ρ p σ hθ hpΔ hρ hrel)).trans
        (TransportOfPartsAux.null₀_mono p n (TransportOfPartsAux.self_le_integralCoordDegreeBound k) _)
    · intro j _ _
      exact TransportOfPartsAux.psi_U p n θ Δ co Nf z u σ hBar hN j (g j)
  have hE := hEv p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ))) (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) (fun q : ι × Fin d => co (z q.1) q.2))
  have hpt : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (JetTheory.Kb p) (JetTheory.Kb p)) ((fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      auxiliaryPoint p (JetTheory.Kb p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => TransportOfPartsAux.pt_eq p θ Δ co (σ q.2) hpΔ hθ.coord (z q.1)
  have key : ev (JetTheory.Kb p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (JetTheory.Kb p) (fun _ : ι × Fin d => n) (auxiliaryPoint p (JetTheory.Kb p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (changeTowers p (JetTheory.Kb p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (JetTheory.Kb p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (JetTheory.Kb p) (fun _ : ι × Fin d => n)) hpt.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact hv)

end AbcNumberFields
