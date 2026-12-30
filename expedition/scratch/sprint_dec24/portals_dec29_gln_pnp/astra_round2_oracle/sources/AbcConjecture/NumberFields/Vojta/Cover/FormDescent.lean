module
public import AbcConjecture.NumberFields.Vojta.Cover.Statement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.IsobaricDegrees

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Cover
open AbcFoundations AbcFoundations.WittJets.WittPolynomials Polynomial

variable {γ ι : Type}

theorem comp_evalAt {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (evalAt c x) = evalAt (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [evalAt]) fun i => by cases i <;> simp [evalAt]

theorem satisfies_comp {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : Satisfies I c) : Satisfies I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem eval₂_ne_zero_of_injective (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (evalAt (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → O K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* O K fun _ : ι => n := evalAt (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : O K (fun _ : ι => n) →ₐ[K] Polynomial (O K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : O K (fun _ : ι => n) →+* Polynomial (O K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evalAt]) fun i => ?_
    rcases i with g | l
    · simp [h, evalAt, φ]
    · have hne : (⟨(e l, 0), hn⟩ : Var fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : Var fun _ : ι => n => w.1.1) h')
      simp only [h, evalAt, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg hne)
  have hQ : (φ : O K (fun _ : ι => n) →+* Polynomial (O K fun _ : ι => n)) (W.eval₂ h (v θ)) = W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : O K (fun _ : ι => n) →+* Polynomial (O K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have hne : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have hev : (ev K (fun _ : ι => n) x : O K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (evalAt (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evalAt]) fun i => ?_
      rcases i with g | l
      · simp [h, evalAt, ev]
      · simp only [h, evalAt, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← hev]
  exact (map_ne_zero_iff _ hx).2 hne

def someVar {ζ : Type} (n : ℕ) (v : Var fun _ : ζ => n) : Var fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem someVar_injective {ζ : Type} (n : ℕ) : Function.Injective (someVar (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [someVar, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem rename_someVar_mem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : O K fun _ : ζ => n} (hR : R ∈ weightedDegreeLE p _ K 1 k) : MvPolynomial.rename (someVar n) R ∈ weightedDegreeLE p _ K 1 k := by
  classical
  refine mem_dLe.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (someVar_injective n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (mem_dLe.1 hR a ha)
  rw [deg, deg, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (someVar_injective n)]
  rfl

theorem natCast_pow_mul_div (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem X_pow_mem_dLe (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : O K fun _ : ζ => n) ^ p ^ (n - 1) ∈ weightedDegreeLE p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : O K fun _ : ζ => n) ∈ weightedDegreeLE p _ K 1 ((p : ℝ) / (p : ℝ) ^ n) := by
    refine mem_dLe.2 fun a ha => le_of_eq ?_
    rw [mem_dEq.1 (DiagonalLocus.X_mem_dEq (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [dv]
  have := dLe_pow h1 (p ^ (n - 1))
  rwa [natCast_pow_mul_div p hn] at this

theorem pow_mem_jetSpan_of_laws (laws : SpanLaws) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {a : ℝ} {s : S}
    (hs : s ∈ jetSpan p K n x a) (m : ℕ) : s ^ m ∈ jetSpan p K n x (m * a) := by
  obtain ⟨-, h1, hmul, -⟩ := laws p K n η S x
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have := hmul _ _ _ _ ih hs
    rwa [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]

theorem expansion_inv {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (hZ : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← hZ j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem weight_coeff_ne_zero (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ} (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (weight ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (weight ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (weight ε i) = _
    rw [weight, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem formDescendsOf : FormDescendsOf := by
  intro laws trace expansion wittRoots generic N M n k hn
  obtain ⟨E, k₁, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM et hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine generic γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β Zb c' hinj hD hZb hβ
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap (JetTheory.Kb p) Ω).injective p
  have hunit : IsUnit (evalAt c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hDu, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨hβu, hβrel, hZrel⟩ := hf f
  obtain ⟨hZinl, hZsome, hZnone, hτZ⟩ := hZrel Zb hZb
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
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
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
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with hεdef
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
  rw [hW] at hZinl hZsome hZnone
  have hcoefEq : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = Zb (.inl j) := fun j =>
    (hcoef j j.2).trans (hZinl j).symm
  have hDx : (evalAt c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, hRk, hR⟩ := fibre Ω x' hDx
  set Dv := hDu.unit with hDv
  set βv := hβu.unit with hβv
  have hDv' : (Dv : WittVector p Ω) = χ 𝒜.D := hDu.unit_spec
  have hβv' : (βv : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hβu.unit_spec
  set Zi : Fin 𝒜.W.natDegree → Pt p ζ Ω := fun i w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with hZidef
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑βv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (Zi i) with hZ'def
  have hroot : ∀ i, evalRoot c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalRoot, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hZi : ∀ i w, χ 𝒜.D * Zi i w = evalRoot c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← hDv', hZidef]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have hβi : ∀ i, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = evalRoot c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← hDv', Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑Dv⁻¹ * ↑βv := by
    have := hβrel β hβ
    rw [← hDv', ← hβv'] at this
    rw [← this, Units.inv_mul_cancel_left]
  have hβ0 : cc β ≠ 0 := by rw [hβ']; exact ((Dv⁻¹ * βv).isUnit.map cc).ne_zero
  have hβi0 : ∀ i, cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', hZ'def, Option.elim]
      calc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑βv⁻¹ * ↑βv) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : O (JetTheory.Kb p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (someVar n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have hR'k : R' ∈ weightedDegreeLE p _ (JetTheory.Kb p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact dLe_mul (rename_someVar_mem p _ hRk) (X_pow_mem_dLe p _ hn none)
  have hev : ∀ i, ev (JetTheory.Kb p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (JetTheory.Kb p) _ (Zi i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hRi : ∀ i, ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (JetTheory.Kb p) _ (Zi i) R := fun i => by
    have h3 := hβi i
    have h2 := hZi i
    have h1 := hroot i
    exact hR (Θ i) _ (Zi i) h1 h2 h3
  have hy : ∀ i, ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (JetTheory.Kb p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [hev, hRi i, hβi0 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (JetTheory.Kb p) _ (Zi i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (JetTheory.Kb p) _ (Zi i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hβ0), mul_one]
  have hexps : ∀ i w, ε i ^ M * Z' i w = ∑ j, Zb (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact expansion_inv βv (ε i) _ _ _
        (hexp M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) hZnone
    | some w =>
      exact expansion_inv Dv (ε i) _ _ _
        (hexp M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hZsome w)
  have key := tr p (JetTheory.Kb p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω Zb ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hcoefEq ⟨j, hj⟩⟩) hexps hR'k hy
  have hTU : cc (∑ i, weight ε i ^ E) * cc (Zb (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have hfun : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => Zb (.inl j) :=
      funext hcoefEq
    rw [hfun, hτZ, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := laws p (JetTheory.Kb p) n (Base 𝒜.W.natDegree M ζ) Ω Zb
  have hU : cc (Zb (.inr (.inr ()))) ^ p ^ (n - 1) ∈ jetSpan p (JetTheory.Kb p) n Zb 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := pow_mem_jetSpan_of_laws laws p (JetTheory.Kb p) n Zb h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, natCast_pow_mul_div p hn] at this
  refine ⟨cc (Zb (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, weight ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (Zb (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, weight ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (Zb (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, weight ε i ^ E) ^ p ^ (n - 1) *
            (ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, weight ε i ^ E) * cc (Zb (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ hβ0), mul_one]

end AbcNumberFields.V.Cover
