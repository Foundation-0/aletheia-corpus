import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula
import AbcConjecture.NumberFields.Vojta.Cover.Main
import AbcConjecture.NumberFields.DegreeFreeVojta.CoverGenericIdentity

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials Polynomial AbcNumberFields.V AbcNumberFields.V.Cover
open AbcFoundations.JetTheory (Kb)

private def baseTowerEmbedding {σ ι ψ : Type} (n : ℕ) (v : Var fun _ : σ => n) : Var fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def functionTowerEmbedding {ι φ ζ : Type} (n : ℕ) (f : φ) (v : Var fun _ : ζ => n) :
    Var fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def formPoly {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : O (Kb p) fun _ : ζ => n) : O (Kb p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (functionTowerEmbedding n f) R

private theorem ev_rename {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (Kb p) S]
    {n : ℕ} (z : Pt p κ S) (g : Var (fun _ : ι => n) → Var fun _ : κ => n)
    (Q : O (Kb p) fun _ : ι => n) :
    ev (Kb p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem ev_formPoly {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (Kb p) S]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : O (Kb p) fun _ : ζ => n) :
    ev (Kb p) _ (AbcNumberFields.Free.packPt x Z β) (formPoly p hn f R) = formValue (β f) R (Z f) := by
  rw [formPoly, map_mul, map_pow, ev_rename]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem ev_rename_baseTowerEmbedding {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (Kb p) S]
    {n : ℕ} (x : Pt p (σ ⊕ ι) S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S)
    (Q : O (Kb p) fun _ : σ => n) :
    ev (Kb p) _ (AbcNumberFields.Free.packPt x Z β) (MvPolynomial.rename (baseTowerEmbedding n) Q) =
      ev (Kb p) _ (fun l => x (.inl l)) Q :=
  ev_rename _ _ _

private theorem trace_at {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : Cover γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : Cover γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (et : 𝒜.Etale I)
    (hτ : IsWeightSum E τ) (hℬ : IsBase 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : O K fun _ : ζ => n), (∀ i, (weight ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weightedDegreeLE p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (weight ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ jetSpan p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (Kb p)} (hc : Satisfies I c) {m : ℕ}
    (A : Fin m → O (Kb p) fun _ : σ => n) (R : Fin m → φ → O (Kb p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ weightedDegreeLE p _ _ 1 k) (hh : MvPolynomial σ (Kb p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (Kb p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (Kb p) S) (c g)
      (evalAt c' x 𝒜.D).coeff 0 ≠ 0 → evalRoot c' x Θ 𝒜.W = 0 →
      (∀ f i, evalAt c' x 𝒜.D * Z f i = evalRoot c' x Θ (𝒜.z f i)) →
      (∀ f, evalAt c' x 𝒜.D * β f = evalRoot c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = formValue (β f) (R i f) (Z f)) ∧
        ev (Kb p) _ (fun l => x (.inl l)) (bar p (fun _ : σ => n) _ hh) =
          ∑ i, ev (Kb p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Kb p) Ω] (x : Pt p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (Kb p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (evalAt (fun g => WittVector.map (algebraMap (Kb p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (Zb : Pt p (Base 𝒜.W.natDegree M ζ) Ω) (β : WittVector p Ω),
      (∀ w, evalAt (fun g => WittVector.map (algebraMap (Kb p) Ω) (c g)) x ℬ.D * Zb w =
        evalRoot (fun g => WittVector.map (algebraMap (Kb p) Ω) (c g)) x 0 (ℬ.z f w)) →
      evalAt (fun g => WittVector.map (algebraMap (Kb p) Ω) (c g)) x ℬ.D * β =
        evalRoot (fun g => WittVector.map (algebraMap (Kb p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ weightedDegreeLE p (fun _ : Base 𝒜.W.natDegree M ζ => n) (Kb p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = formValue β P Zb) ∧
      ev (Kb p) _ (fun l => x (.inl l)) (bar p (fun _ : σ => n) _ hh) =
        ∑ i, ev (Kb p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (Kb p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (Kb p) Ω) (c g) with hc'
  have hunit : IsUnit (evalAt c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hDu, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := evalAt c' x' with hχ
  set ϑ := x (.inr none) with hϑ
  have hlev : cc.comp χ = evalAt (cc ∘ c') (cc ∘ x') := comp_evalAt cc c' x'
  have hc0 : Satisfies I (cc ∘ c') :=
    satisfies_comp (cc.comp (WittVector.map (algebraMap (JetTheory.Kb p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hDu.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have hD0' : evalAt (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact et Ω (cc ∘ c') (cc ∘ x') a hc0 hD0' h.1 h.2
  obtain ⟨Θ₀, hWΘ, hΘinj⟩ := wittRoots p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdeg : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => Θ₀ (finCongr hdeg.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hWΘ.trans (Fintype.prod_equiv (finCongr hdeg) _ _ fun i => rfl)
  have hΘinj' : Function.Injective fun i => cc (Θ i) := hΘinj.comp (finCongr hdeg.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hWϑ : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev]
    have e1 : cc ∘ c' = algebraMap (JetTheory.Kb p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact eval₂_ne_zero_of_injective p (JetTheory.Kb p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hη0 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hWϑ hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoef, hexp⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hη0 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with hεdef
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hη0 (by rw [← hε i, map_mul, h0, zero_mul])
  have hεinj : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact hΘinj' (sub_right_inj.1 this)
  have hwt : ∀ i, (weight ε i).coeff 0 ≠ 0 := weight_coeff_ne_zero p ε hε0 hεinj
  have hDx : (evalAt c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set Dv := hDu.unit with hDv
  have hDv' : (Dv : WittVector p Ω) = χ 𝒜.D := hDu.unit_spec
  have hroot : ∀ i, evalRoot c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalRoot, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hZi : ∀ j f w,
      χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = evalRoot c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← hDv', Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have hβi : ∀ j f, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = evalRoot c' x' (Θ j) (𝒜.β f) :=
    fun j f => by rw [← hDv', Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) hDx (hroot j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => hZi j f w) (fun f => hβi j f)
  choose qj hqj hsumj using H2
  have hcoefW : ∀ (Zb : Pt p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, evalAt c' x ℬ.D * Zb w =
      evalRoot c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = Zb (.inl j) := by
    intro Zb f hZb j
    obtain ⟨-, -, hZrel⟩ := hf f
    obtain ⟨hZinl, -, -, -⟩ := hZrel Zb hZb
    rw [hW] at hZinl
    exact (hcoef j j.2).trans (hZinl j).symm
  have hTU : ∀ (Zb : Pt p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, evalAt c' x ℬ.D * Zb w =
      evalRoot c' x 0 (ℬ.z f w)) → cc (∑ i, weight ε i ^ E) * cc (Zb (.inr (.inr ()))) = 1 := by
    intro Zb f hZb
    obtain ⟨-, -, hZrel⟩ := hf f
    obtain ⟨-, -, -, hτZ⟩ := hZrel Zb hZb
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (hcoefW Zb f hZb), hτZ, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨Du, hDu'⟩ := hunit
  have hZb₀ : ∀ w, evalAt c' x ℬ.D * ((↑Du⁻¹ : WittVector p Ω) * evalRoot c' x 0 (ℬ.z f₀ w)) =
      evalRoot c' x 0 (ℬ.z f₀ w) := fun w => by rw [← hDu', Units.mul_inv_cancel_left]
  have hsW : cc (∑ i, weight ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ hZb₀
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hsWsum : cc (∑ i, weight ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (weight ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, weight ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (weight ε j).coeff 0 ^ (E * p ^ (n - 1)) * qj j i, ?_, ?_⟩
  · intro i f Zb β hZb hβ
    obtain ⟨hβu, hβrel, hZrel⟩ := hf f
    obtain ⟨hZinl, hZsome, hZnone, -⟩ := hZrel Zb hZb
    rw [hW] at hZinl hZsome hZnone
    set βv := hβu.unit with hβv
    have hβv' : (βv : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hβu.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑βv⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with hZ'def
    have hβ' : β = ↑Dv⁻¹ * ↑βv := by
      have := hβrel β hβ
      rw [← hDv', ← hβv'] at this
      rw [← this, Units.inv_mul_cancel_left]
    have hβi0 : ∀ j, (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', hZ'def, Option.elim]
        calc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑βv⁻¹ * ↑βv) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : O (Kb p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (someVar n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
      with hR'
    have hR'k : R' ∈ weightedDegreeLE p _ (Kb p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact dLe_mul (rename_someVar_mem p _ (hR i f)) (X_pow_mem_dLe p _ hn none)
    have hy : ∀ j, qj j i = β.coeff 0 ^ p ^ (n - 1) * ev (Kb p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (Kb p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (Kb p) (fun _ : ζ => n) (fun w => (↑Dv⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [hqj j i f, formValue, hβi0 j, e1, mul_pow]
      ring
    have hexps : ∀ j w, ε j ^ M * Z' j w = ∑ l, Zb (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact expansion_inv βv (ε j) _ _ _
          (hexp M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) hZnone
      | some w =>
        exact expansion_inv Dv (ε j) _ _ _
          (hexp M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hZsome w)
    have key := tr p (Kb p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω Zb ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hcoefW Zb f hZb ⟨j, hj⟩⟩) hexps hR'k
    obtain ⟨P₁, hP₁, hP₁e⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := dLe_mul (X_pow_mem_dLe p (Kb p) hn (.inr (.inr ()) : Base 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (Kb p) (fun _ : Base 𝒜.W.natDegree M ζ => n) Zb
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (Zb (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (Zb (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, weight ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU Zb f hZb)]
        rfl
      rw [formValue, map_mul, map_pow, hX, ht]
      erw [hP₁e]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (Kb p) _ (fun l => x (.inl l)) (bar p (fun _ : σ => n) _ hh) =
        ∑ i, ev (Kb p) _ (fun l => x (.inl l)) (A i) * qj j i := hsumj
    symm
    calc ∑ i, ev (Kb p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, weight ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (weight ε j).coeff 0 ^ (E * p ^ (n - 1)) * qj j i)
        = (cc (∑ i, weight ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (weight ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (Kb p) _ (fun l => x (.inl l)) (A i) * qj j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, weight ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (weight ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (Kb p) _ (fun l => x (.inl l)) (bar p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← hsWsum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsW), one_mul]

private theorem implicitAt_descends {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : Cover γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : Cover γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n) (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (et : 𝒜.Etale I)
    (hτ : IsWeightSum E τ) (hℬ : IsBase 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : O K fun _ : ζ => n), (∀ i, (weight ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weightedDegreeLE p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (weight ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ jetSpan p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (Kb p)} (hc : Satisfies I c)
    (imp : ImplicitAt 𝒜 p n k e c) : ImplicitAt ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, hAR, H⟩ := imp
  have hA : ∀ i, A i ∈ weightedDegreeLE p _ (Kb p) 1 ((kt : ℕ) : ℝ) := fun i =>
    mem_dLe.2 fun a ha => (mem_dLe.1 (hAR i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases AbcNumberFields.Free.generic_transport ℬ hℬ.trivial p n hn c with
    hzero | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, hD₀, hZ₀, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (hzero S x) hD
  obtain ⟨q₀, hq₀, hsum₀⟩ :=
    trace_at hn hM et hτ hℬ tr hc A R (fun i f => (hAR i).2 f) hh H Ω x₀ hinj hD₀
  choose P hP hPq using fun i f => hq₀ i f (Z₀ f) (β₀ f) (hZ₀ f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    mem_dLe.2 fun a ha => (mem_dLe.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ hZ hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ hZ hβ
  refine ⟨fun i => formValue (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (formPoly p hn f₀ (P i f₀) - formPoly p hn f (P i f))
      (by rw [map_sub, ev_formPoly, ev_formPoly, ← hPq, ← hPq, sub_self])
    rwa [map_sub, ev_formPoly, ev_formPoly, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (baseTowerEmbedding n) (bar p _ _ hh) -
        ∑ i, MvPolynomial.rename (baseTowerEmbedding n) (A i) * formPoly p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, ev_rename_baseTowerEmbedding, ev_formPoly, ← hPq]; rw [hsum₀, sub_self])
    simpa only [map_sub, map_sum, map_mul, ev_rename_baseTowerEmbedding, ev_formPoly, sub_eq_zero] using this

private theorem coeff_zero_pow {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem IsMonotoneDominating.add_two_le {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold fair at h2
  omega

private theorem IsMonotoneDominating.double_le {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem IsMonotoneDominating.iterate_mono {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.add_two_le _)

private theorem Step.absorb {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have e3 : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.iterate_mono b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.add_two_le b))
  have hy : G b + 2 ≤ G (G b) := hG.add_two_le _
  have hb : b + 2 ≤ G b := hG.add_two_le b
  have hd := hG.double_le (G (G b))
  have := h.2 b
  omega

theorem implicitDescendsOf_holds : ImplicitDescendsOf := by
  intro a G G' hstep htr N M n k hna hn
  obtain ⟨E, k₀, hEk, hE, tr⟩ := htr N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := hstep.absorb (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at hEk
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM et hτ hℬ p _ c e hc imp
  subst hN
  refine implicitAt_descends (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM et hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw hcoef hexp hR
  have key := tr p K η ζ' Ω x ε Z b R hw hcoef hexp hR
  convert key using 2 with i
  rw [coeff_zero_pow, pow_mul]

end AbcNumberFields.V.Four
