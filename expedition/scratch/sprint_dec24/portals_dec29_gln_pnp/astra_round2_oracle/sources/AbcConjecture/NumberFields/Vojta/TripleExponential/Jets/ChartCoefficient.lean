module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.ChartCoefficient.Point

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcFoundations.WittJets.WittPolynomials
open AbcNumberFields.SharpDiscriminant.Core (Eqn)
open AbcNumberFields.SharpDiscriminant.Rat (Jet)
open AbcNumberFields.V.Four.ChartCoefficient

private lemma chart_core (hL : LinearLaws) (hI : InitialForm) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : Jet K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : O K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, Eqn (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : Mon fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : Above p m (monoWeight p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (lin p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (part p m (monoWeight p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (chartArgs p m (monoWeight p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := monoWeight p m I with hw
  obtain ⟨x', hlin, hx0, hrel⟩ := chart_point (m := m) hL e x u' u y w hu hxu
  obtain ⟨hAb, hpart⟩ := hI p m K Ω ι μ Q x _ x' w hA hlin
  set mk := Ideal.Quotient.mk (highIdeal p m μ Ω w) with hmk
  set U := deform m u (y none) with hU
  set U' : Pt p ι (O Ω fun _ : μ => m + 1) := fun l => deform m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → O Ω fun _ : μ => m + 1 := fun l => truncInv m w ((t l).coeff 0) (y (some l)) with hT
  have hU0 : U.coeff 0 = C (u.coeff 0) + linZero m (y none) := deform_coeff_zero m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [hU0, map_add, constantCoeff_linZero, constantCoeff_C, add_zero]
  have hmkf : (Ideal.Quotient.mkₐ K (highIdeal p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((O Ω fun _ : μ => m + 1) ⧸ highIdeal p m μ Ω w) (Pt.map mk x') (Pt.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [Pt.map, WittVector.map_coeff]
      exact isUnit_mk_of_constantCoeff (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact isUnit_mk_of_constantCoeff (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have hU'0 : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + linZero m (y (some l))) := by
        rw [hU', deform_coeff_zero, linZero_smul]; ring
      rw [Pt.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, hU'0, hT]
      simp only [truncInv]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-linZero m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + linZero m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-linZero m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-linZero m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (pow_mem_highIdeal (by rw [map_neg, constantCoeff_linZero, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [hU0, show y none = fun _ => 0 from funext (hy h)]
        simp [linZero, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, Pt.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (chartArgs p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (Pt.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← hmkf, ← ev_map]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (Pt.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (chartArgs p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (ev_map (Ideal.Quotient.mkₐ K (highIdeal p m μ Ω w)) _ R).symm
      rw [hmkf]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, Pt.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := coeff_cancel hAb hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← hpart]
  simp only [part, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private def intDeg (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : Mon dep) : ℕ :=
  Finsupp.weight (fun v : Var dep => p ^ v.1.2) a

private def degLe (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (O K dep)
    :=
  {x | ∀ a ∈ x.support, (intDeg p a : ℤ) ≤ γ}

private lemma degLe_mul {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : O K dep} (hx : x ∈ degLe p dep K γ) (hy : y ∈ degLe p dep K δ) :
    x * y ∈ degLe p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold intDeg at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

private lemma degLe_mono {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : O K dep} (hx : x ∈ degLe p dep K γ) (h : γ ≤ δ) : x ∈ degLe p dep K δ :=
  fun a ha => (hx a ha).trans h

private lemma X_mem_degLe {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : Var dep) :
    X v ∈ degLe p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [intDeg, Finsupp.weight_apply, Finsupp.sum_single_index]

private def degFil (p m : ℕ) (ζ μ K : Type) [Field K] :
    WittJetsTheory.Fil (O (O K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ degLe p (fun _ : ζ => m + 1) K (γ + intDeg p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [intDeg]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := degLe_mul (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : intDeg p b = intDeg p b₁ + intDeg p b₂ := by rw [← hb]; unfold intDeg; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

private lemma degFil_mono (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (degFil p m ζ μ K).F :=
  fun _ _ h _ hP b => degLe_mono (hP b) (by linarith)

private lemma C_mem_degFil {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : O K fun _ : ζ => m + 1}
    (hc : c ∈ degLe p _ K γ) : (C c : O _ fun _ : μ => m + 1) ∈ (degFil p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [intDeg] using hc a ha
  · simp at ha

private lemma X_mem_degFil {p m : ℕ} {ζ μ K : Type} [Field K] (v : Var fun _ : μ => m + 1) :
    (X v : O (O K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (degFil p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [intDeg, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

private lemma inFiltration_sum {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, WittJetsTheory.ComponentsInFiltration Φ γ m (f i)) :
    WittJetsTheory.ComponentsInFiltration Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))

private lemma universal_inFiltration_degFil {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WittJetsTheory.ComponentsInFiltration (degFil p m ζ μ K) (-1) m (uni p (fun _ : μ => m + 1) (O K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [uni, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := X_mem_degFil (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : Var fun _ : μ
      => m + 1)
  simpa using this

private lemma deform_inFiltration_degFil {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (O K fun _ : ζ => m + 1)) (c : μ → O K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ degLe p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ degLe p _ K 2) :
    WittJetsTheory.ComponentsInFiltration (degFil p m ζ μ K) 1 m (deform m a c) := by
  unfold deform
  refine WittJetsTheory.ComponentsInFiltration.add ?_ (inFiltration_sum _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := C_mem_degFil (μ := μ) (ha j hj)
    simpa using this
  · have h := (WittJetsTheory.ComponentsInFiltration.teich (m := m) (p := p) (C_mem_degFil (μ := μ) (hc k))).mul (universal_inFiltration_degFil (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h

private lemma fil_pow {S : Type} [CommRing S] (Φ : WittJetsTheory.Fil S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

private lemma truncInv_mem {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : O K fun _ : ζ => m + 1} {c : μ → O K fun _ : ζ => m + 1} (ht : t ∈ degLe p _ K 1)
    (hc : ∀ k, c k ∈ degLe p _ K 1) : truncInv m w t c ∈ (degFil p m ζ μ K).F 1 := by
  unfold truncInv
  have hL : linZero m c ∈ (degFil p m ζ μ K).F 0 := by
    unfold linZero
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (degFil p m ζ μ K).mul (C_mem_degFil (μ := μ) (hc k))
      (X_mem_degFil (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : Var fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-linZero m c) ^ i ∈ (degFil p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => fil_pow _ (AddSubgroup.neg_mem _ hL) i
  simpa using (degFil p m ζ μ K).mul (C_mem_degFil (μ := μ) ht) hs

private lemma uni_coeff_mem {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (uni p (fun _ : ζ => m + 1) K v).coeff j ∈ degLe p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := X_mem_degLe (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [uni, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

private lemma uni_coeff_zero_mem {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (uni p (fun _ : ζ => m + 1) K v).coeff 0 ∈ degLe p (fun _ : ζ => m + 1) K 1 := by
  simpa using uni_coeff_mem (p := p) (K := K) v 0 (Nat.zero_le m)

private lemma deg_mul_pow {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : Mon fun _ : ζ => m + 1) :
    deg p 1 a * (p : ℝ) ^ m = intDeg p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg, intDeg, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [dv, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma weight_eq_intDeg {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : Mon dep) :
    Finsupp.weight (fun v : Var dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (intDeg p a : ℤ) := by
  simp only [intDeg, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

private lemma chart_degree {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : O K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ weightedDegreeLE p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : Mon fun _ : μ => m + 1)
    (hI : deg p 1 I ≤ θ) :
    let univ := uni p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (chartArgs p m (monoWeight p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      weightedDegreeLE p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := degFil_mono p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := degFil p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with hΦdef
  have hargs : ∀ z, WittJetsTheory.ComponentsInFiltration Φ 1 m (chartArgs p m (monoWeight p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact deform_inFiltration_degFil _ _ (fun j hj => uni_coeff_mem _ j hj)
        (fun k => degLe_mono (uni_coeff_zero_mem _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          degLe p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := degLe_mul
          (uni_coeff_zero_mem (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (uni_coeff_zero_mem (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact deform_inFiltration_degFil _ _ (fun j hj => uni_coeff_mem _ j hj) hc
    · exact WittJetsTheory.ComponentsInFiltration.teich (truncInv_mem (uni_coeff_zero_mem _) fun k => uni_coeff_zero_mem _)
  have hG : ev K _ (chartArgs p m (monoWeight p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine WittJetsTheory.Fil.aeval_le Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine C_mem_degFil (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [intDeg]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [weight_eq_intDeg]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := deg_mul_pow (p := p) a
      have hpm : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (intDeg p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hpm.le
      exact_mod_cast this
  rw [weightedDegreeLE, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := deg_mul_pow (p := p) a
  have h3 := deg_mul_pow (p := p) I
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change deg p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h1' : (intDeg p a : ℝ) ≤ k * (p : ℝ) ^ m + intDeg p I := by exact_mod_cast h1
  have h4 : deg p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI hpm.le
  have : deg p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this hpm

theorem chartCoefficientOf_holds : ChartCoefficientOf := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, hRk, hR⟩ := hT
  refine ⟨_, chart_degree k θ R hRk I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = monoWeight p m I := hw.symm
  subst hww
  rw [chart_core hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : O (O K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have hmap : (MvPolynomial.mapAlgHom (σ := Var fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, ev_map (MvPolynomial.mapAlgHom φ), hmap, map_chartArgs]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := Var fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, Eqn (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (uni p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [uni, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (uni p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := ev_chartArgs_congr (K := K) m (monoWeight p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have ht0 : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (uni p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((uni p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [ht0, hy0]

end AbcNumberFields.V.Four
