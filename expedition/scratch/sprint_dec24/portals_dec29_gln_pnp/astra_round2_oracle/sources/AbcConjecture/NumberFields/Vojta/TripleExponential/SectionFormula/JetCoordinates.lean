module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.JetCoordinates.UniversalPoint

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Taylor AbcNumberFields.V.Four.JetCoordinatesOf
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcFoundations.JetTheory (Kb)

private theorem levelZero_mem_dLe {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n) (c₀ : γ → Kb p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalAt (fun g => (C (c₀ g) : O (Kb p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      weightedDegreeLE p _ (Kb p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine eval₂_mem_of_laws
    (fun e : ℕ => {Q | Q ∈ weightedDegreeLE p (fun _ : Fin s => n) (Kb p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => mem_dLe.2 fun d hd => (mem_dLe.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (weightedDegreeLE p (fun _ : Fin s => n) (Kb p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : O (Kb p) fun _ : Fin s => n) ∈ weightedDegreeLE p _ (Kb p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : Kb p →+* O (Kb p) fun _ : Fin s => n) m]
    exact C_mem_dLe _ le_rfl
  · have h := dLe_mul hQ hQ'
    change Q * Q' ∈ weightedDegreeLE p _ (Kb p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact C_mem_dLe _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : O (Kb p) fun _ : Fin s => n) ∈ weightedDegreeLE p _ (Kb p) 1 (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := Cover.X_mem_dLe p (Kb p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [dv] using h

private theorem pow_five_le {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem le_iterate {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem coordinates_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : Step a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := pow_five_le hS.1
  have hmono := hS.1.1
  have hid : ∀ b, b ≤ G b := by
    intro b
    have h15 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at h15
    omega
  set X := G (g + (2 * g + 1)) with hX
  have hgX : g ≤ X := le_trans (by omega) (hid (g + (2 * g + 1)))
  have h2X : c₂ ≤ X := h₂.trans (hmono (by omega))
  have hpoly : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have h25 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (h25.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := hpoly.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := le_iterate hid 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem jetCoordinatesOf_holds : JetCoordinatesOf := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, hCo, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have hBdl := hB.2.1
  have hBW := hB.2.2.1
  have hBel := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := coordinates_bound hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, a₀', b₀, e₀, hCo'⟩ := hCo
  by_cases hU : Nontrivial (JetRing 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v hpt => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := exists_specialisation 𝓜 c hpt
    exact absurd φ.domain_nontrivial hU
  obtain ⟨ΘU, vU, hΘ0, hUpt⟩ := exists_isPoint_univ 𝓜 c hM hc
  set TU := univCoords 𝓜 c with hTU
  set cU := univParams 𝓜 c with hcU
  set θ₀ := AdjoinRoot.root (rootEquation 𝓜 c) with hθ₀
  set D := evalAt cU TU 𝓜.dl with hDdef
  have hD : IsUnit D := hUpt.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map (WittVector.constantCoeff (p := p) (R := JetRing 𝓜 c))
  set u : JetRing 𝓜 c := ↑hD0.unit⁻¹ with hudef
  have huD : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (JetRing 𝓜 c) := fun o => o.elim (WittVector.teichmuller p θ₀) TU with hx
  set y : Option (Option (Fin s)) → WittVector p (JetRing 𝓜 c) := fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, haddneg, hmulS, hsub⟩ := Cover.spanLaws p (Kb p) n _ (JetRing 𝓜 c) y
  have hTy' : ∀ l, Cover.InSpan p (Kb p) n y 1 (TU l) := fun l =>
    Cover.inSpan_generator p (Kb p) n y (some (some l))
  have hθy' : Cover.InSpan p (Kb p) n y 1 (WittVector.teichmuller p θ₀) :=
    Cover.inSpan_generator p (Kb p) n y (some none)
  have huy' : Cover.InSpan p (Kb p) n y 1 (WittVector.teichmuller p u) :=
    Cover.inSpan_generator p (Kb p) n y none
  have hθy : Cover.InSpan p (Kb p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p θ₀) := by
    rw [Nat.cast_one]; exact hθy'
  have huy : Cover.InSpan p (Kb p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact huy'
  have hcy : ∀ i, Cover.InSpan p (Kb p) n y 1 (cU i) := fun i => by
    have h := inSpan_map (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hTx : ∀ l, Cover.InSpan p (Kb p) n x 1 (TU l) := fun l =>
    Cover.inSpan_generator p (Kb p) n x (some l)
  have hcx : ∀ i, Cover.InSpan p (Kb p) n x 1 (cU i) := fun i => by
    have h := inSpan_map (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hintg : ∀ m : ℤ, Cover.InSpan p (Kb p) n y g (m : WittVector p (JetRing 𝓜 c)) := fun m =>
    inSpan_mono (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set Wm := 𝓜.W.map (evalAt cU TU) with hWm
  have hWdeg : Wm.natDegree ≤ g := Polynomial.natDegree_map_le.trans hBW.1
  have hWcoeff : ∀ k, Cover.InSpan p (Kb p) n y ((2 * g + 1 : ℕ) : ℝ) (Wm.coeff k) := fun k => by
    rw [hWm, Polynomial.coeff_map]
    exact inSpan_mono (evalAt_inSpan y cU TU hcy hTy' _ (hBW.2 k).1) (by omega)
  have hΘeval : Wm.eval ΘU = 0 := by rw [hWm, Polynomial.eval_map]; exact hUpt.2.1
  have hsat : Satisfies I cU := satisfies_comp (WittVector.map (algebraMap (Kb p) (JetRing 𝓜 c))) hc
  obtain ⟨-, -, hve⟩ := hCo' (WittVector p (JetRing 𝓜 c)) cU TU ΘU vU hsat hUpt.1 hUpt.2.1 hUpt.2.2
  have huW : (vU e₀).coeff 0 * ((Polynomial.derivative Wm).eval ΘU).coeff 0 = 1 := by
    rw [hWm, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (vU e₀ * evalRoot cU TU ΘU (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [hve, WittVector.one_coeff_zero]
  have hlev : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (evalRoot cU TU ΘU a').coeff 0 = (evalRoot cU TU (WittVector.teichmuller p θ₀) a').coeff 0 := by
    intro a'
    have e1 := map_evalRoot WittVector.constantCoeff cU TU ΘU a'
    have e2 := map_evalRoot WittVector.constantCoeff cU TU (WittVector.teichmuller p θ₀) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, hΘ0, WittVector.teichmuller_coeff_zero]
  have huW' : (vU e₀).coeff 0 =
      u * (evalRoot cU TU (WittVector.teichmuller p θ₀) (𝓜.el e₀)).coeff 0 := by
    rw [← hlev, ← hUpt.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, huD, one_mul]
  have hteich : Cover.InSpan p (Kb p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((vU e₀).coeff 0)) := by
    rw [huW', map_mul]
    have hz := inSpan_teichmuller (evalRoot_inSpan y cU TU hcy hTy' (𝓜.el e₀) (hBel e₀) hθy)
    exact inSpan_mono (hmulS _ _ _ _ huy hz) (by omega)
  have hΘy : Cover.InSpan p (Kb p) n y c₁ ΘU :=
    hR₁ p (Kb p) _ (JetRing 𝓜 c) y Wm ΘU ((vU e₀).coeff 0) hWdeg hWcoeff hΘeval huW
      (by rw [hΘ0]; exact inSpan_mono hθy (by omega)) hteich
  set Dinv : WittVector p (JetRing 𝓜 c) := ↑hD.unit⁻¹ with hDinv
  have hDD : D * Dinv = 1 := hD.mul_val_inv
  have hDinv0 : Dinv.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [huD, ← WittVector.mul_coeff_zero, hDD, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (JetRing 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have hqdeg : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have hqcoeff : ∀ k, Cover.InSpan p (Kb p) n y g (q.coeff k) := by
    intro k
    have hDy : Cover.InSpan p (Kb p) n y g D := evalAt_inSpan y cU TU hcy hTy' _ hBdl.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : Cover.InSpan p (Kb p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact hDy
      · simpa using hintg 0
    have hB' : Cover.InSpan p (Kb p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using hintg 1
      · simpa using hintg 0
    exact (haddneg g _ _ hA' (haddneg g _ _ hB' hB').2).1
  have hqeval : q.eval Dinv = 0 := by simp [hq, hDD]
  have hqder : u * ((Polynomial.derivative q).eval Dinv).coeff 0 = 1 := by
    simp [hq, mul_comm u, huD]
  have hDinvy : Cover.InSpan p (Kb p) n y c₂ Dinv :=
    hR₂ p (Kb p) _ (JetRing 𝓜 c) y q Dinv u hqdeg hqcoeff hqeval hqder
      (by rw [hDinv0]; exact inSpan_mono huy hg1) (inSpan_mono huy hg1)
  have hvy : ∀ f, Cover.InSpan p (Kb p) n y (c₂ + (g + g * c₁) : ℕ) (vU f) := by
    intro f
    have e : vU f = Dinv * evalRoot cU TU ΘU (𝓜.el f) := by
      rw [← hUpt.2.2 f, ← mul_assoc, mul_comm Dinv, hDD, one_mul]
    rw [e]
    exact hmulS _ _ _ _ hDinvy (evalRoot_inSpan y cU TU hcy hTy' (𝓜.el f) (hBel f) hΘy)
  have hPy : ev (Kb p) _ vU P ∈ Cover.jetSpan p (Kb p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ vU _ g hvy ⟨P, hP, rfl⟩
  have hDx : Cover.InSpan p (Kb p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    inSpan_teichmuller (evalAt_inSpan x cU TU hcx hTx _ hBdl.1)
  have hcl := Cover.clearInverse p (Kb p) n (Option (Fin s)) (JetRing 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn huD hDx _ hPy
  set ω : Fin 𝓜.W.natDegree → O (Kb p) (fun _ : Fin s => n) := fun k =>
    evalAt (fun g => (C ((c g).coeff 0) : O (Kb p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : O (Kb p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have hωdeg : ∀ k, ω k ∈ weightedDegreeLE p _ (Kb p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine mem_dLe.2 fun d hd => (mem_dLe.1 (levelZero_mem_dLe hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hBW.2 k).1) hq'
  have hωev : ∀ k : ℕ, ev (Kb p) _ TU (evalAt (fun g => (C ((c g).coeff 0) : O (Kb p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : O (Kb p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        evalAt (toJet 𝓜 c ∘ baseParams c) (toJet 𝓜 c ∘ baseCoords p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, map_evalAt]
    have e1 : ((ev (Kb p) (fun _ : Fin s => n) TU : O (Kb p) (fun _ : Fin s => n) →+* JetRing 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : O (Kb p) fun _ : Fin s => n)) = toJet 𝓜 c ∘ baseParams c := by
      funext i; simp [baseParams, toJet_C]
    have e2 : ((ev (Kb p) (fun _ : Fin s => n) TU : O (Kb p) (fun _ : Fin s => n) →+* JetRing 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : O (Kb p) fun _ : Fin s => n)) = toJet 𝓜 c ∘ baseCoords p s := by
      funext l
      simp [ev, TU, univCoords, baseCoords]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : θ₀ ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (Kb p) _ TU (ω k) * θ₀ ^ (k : ℕ) := by
    have h0 := evalRoot_root 𝓜 c
    rw [evalRoot, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, hωev]
    rw [← Finset.sum_range (fun k => evalAt (toJet 𝓜 c ∘ baseParams c) (toJet 𝓜 c ∘ baseCoords p s)
      (𝓜.W.coeff k) * θ₀ ^ k)]
    linear_combination h0
  obtain ⟨A, hA, hAeq⟩ := reduced_of_jetSpan ω hωdeg hθ hcl
  refine ⟨A, fun j => mem_dLe.2 fun d hd => (mem_dLe.1 (hA j) d hd).trans ?_, fun S _ _ T Θ v hpt => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_ringHom (algebraMap (Kb p) S)
  obtain ⟨φ, hφ, hφθ⟩ := exists_specialisation 𝓜 c hpt
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (Kb p) S) (c g) with hcS
  have hf : ∀ k, φ (algebraMap (Kb p) (JetRing 𝓜 c) k) = algebraMap (Kb p) S k := fun k => by
    rw [← toJet_C, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ cU = cS := by
    funext g; ext j; simp [cU, univParams, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ TU = T := by
    funext i; ext j; simp [TU, univCoords, WittVector.map_coeff, hφ]
  have hS2 := isPoint_comp 𝓜 (WittVector.map φ) hUpt
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ ΘU = Θ := by
    refine root_unique (𝓜.W.map (evalAt cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hpt.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, hΘ0, hφθ]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hcS' : Satisfies I cS := satisfies_comp (WittVector.map (algebraMap (Kb p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hcS' hpt.1 hpt.2.1 hpt.2.2).1).map
        WittVector.constantCoeff
  have hv : (fun f => WittVector.map φ (vU f)) = v := by
    funext f
    apply hpt.1.mul_left_cancel
    rw [hpt.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (evalAt cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, hDdef, map_evalAt, hP', hC]
  have key := congrArg φ hAeq
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', hφθ, ← ev_map φ hf vU P, hv] at key
  simp only [← ev_map φ hf TU, show (fun l => WittVector.map φ (TU l)) = T from hC] at key
  exact key

end AbcNumberFields.V.Four
