module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.WittRingMap
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Pullback
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearDenominator

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V AbcNumberFields.V.Rational
open AbcNumberFields.V.Rational.InputExists AbcNumberFields.V.Cover AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate
open JetTheory (Kb)

variable {p : ℕ} [Fact p.Prime]

private lemma specialize_X_pow_mul {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * f) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c f := by
  simp [specialize]

private lemma totalDegree_specialize_monomial_le {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_X_pow_mul, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma totalDegree_specialize_le {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (totalDegree_specialize_monomial_le c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma add_mul_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (hG : Step a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have hfair : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = fair a b := rfl
    _ ≤ G b := hG.1.2 b
  have hid : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := hfair b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := hfair g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le hid 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem family_identities {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : Cover γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ Free (σ ⊕ ν) φ) ℤ}
    {num : Dependent ζ φ → MvPolynomial (Option γ ⊕ Free (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : Presents 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (Kb p)}
    {c : γ → WittVector p (Kb p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → O (Kb p) fun _ : σ => n} {R : Fin m → φ → O (Kb p) fun _ : ζ => n}
    {h : MvPolynomial σ (Kb p)} (he : h.totalDegree ≤ e)
    (hval : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (Kb p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (Kb p) S) (c g)
      (evalAt c' x 𝒜.D).coeff 0 ≠ 0 → evalRoot c' x Θ 𝒜.W = 0 →
      (∀ f i, evalAt c' x 𝒜.D * Z f i = evalRoot c' x Θ (𝒜.z f i)) →
      (∀ f, evalAt c' x 𝒜.D * β f = evalRoot c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = formValue (β f) (R i f) (Z f)) ∧
        ev (Kb p) _ (fun l => x (.inl l)) (bar p (fun _ : σ => n) _ h) =
          ∑ i, ev (Kb p) _ (fun l => x (.inl l)) (A i) * q i)
    (hpull : PullFacts p (Kb p) n)
    {R' : Fin m → φ → Jet (Kb p) n (Option ζ)} {A' : Fin m → Jet (Kb p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (Kb p) S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (Kb p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (Kb p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (Kb p) S] (x : Pt p (Option σ) S) (y : Pt p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (Kb p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (Kb p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (Kb p) S]
    (x : Pt p (Free (σ ⊕ ν) φ ⊕ Dependent ζ φ) S)
    (h0 : (wittEval p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, wittEval p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      wittEval p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (Kb p) _ x (formSum p _ n (R' i) -
      towerBar p _ n (.inl (.inr (.inr 0))) * formQuotient p _ n (R' i)) = 0) ∧
    ev (Kb p) _ x (denBar p _ n (β := Dependent ζ φ) (specialize c' den) *
        bar p _ _ (rename (fun s => Sum.inl (Free.coordinate s)) (homogenize e h)) -
      ∑ i, pull p _ n Sum.inl (formCoefficient p _ n c' cof (A' i)) * formSum p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (Kb p) S).injective p
  simp only [wittEval_specialize] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (Kb p) S) (c' g)
    with hcS
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (Kb p) S) (c g) with hcc
  have hden : IsUnit (evalAt cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨InvariantUnderN, hInvariantUnderN⟩ := hN.exists_left_inv
  have hNinv' : InvariantUnderN * x (.inl (.inl none)) = 1 := hInvariantUnderN
  set t : σ ⊕ ν → WittVector p S := fun l => InvariantUnderN * x (.inl (.inl (some l))) with ht_def
  have hcc' : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hNinv'
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -evalAt cc t (𝒜.W.coeff 0) with hΘ_def
  have hΘ : evalRoot cc t Θ 𝒜.W = 0 := by
    rw [evalRoot, 𝒜.monic.eq_X_add_C hW]
    simp [hΘ_def]
  obtain ⟨hunit, hid, hsys⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hcc' ht hΘ
  obtain ⟨-, -, hD, hB, hnu, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hE1⟩ := (hsys hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hE1 hid hnu
  obtain ⟨Dinv, hDinv⟩ := hD.exists_left_inv
  obtain ⟨q, hq, hbarq⟩ := hval S t Θ (fun f => Dinv * evalRoot cc t Θ (𝒜.β f))
    (fun f j => Dinv * evalRoot cc t Θ (𝒜.z f j)) (coeff_zero_ne_zero hD) hΘ
    (fun f j => mul_mul_of_mul_eq_one hDinv _) (fun f => mul_mul_of_mul_eq_one hDinv _)
  have hQ : ∀ i f, q i = barHom p n S (Dinv * evalRoot cc t Θ (𝒜.β f)) *
      ev (Kb p) _ (fun j => Dinv * evalRoot cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, formValue, barHom_apply]
  have hwZ : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (Free.denominator f b)) * (Dinv * evalRoot cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination Dinv * hz f b j - x (.inr (some (f, b, j))) * hDinv
  have hRv : ∀ i f b, ev (Kb p) _ x (pull p _ n (classTowers b f) (R' i f)) =
      barHom p n S (x (.inl (Free.denominator f b))) ^ (n * k) *
        ev (Kb p) _ (fun j => Dinv * evalRoot cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(hpull _ (classTowers_injective b f)).2.2.1 S x]
    exact hR' i f S (x ∘ classTowers b f) _ (coeff_zero_ne_zero (hnu f b)) (fun j => hwZ f b j)
  have hd : barHom p n S Dinv * barHom p n S (evalAt cc t 𝒜.D) = 1 := by
    rw [← map_mul, hDinv, map_one]
  have F1 : ∀ i f b, ev (Kb p) _ x (pull p _ n (classTowers b f) (R' i f)) *
      barHom p n S (evalRoot cc t Θ (𝒜.β f)) =
        barHom p n S (x (.inl (Free.denominator f b))) ^ (n * k) *
          barHom p n S (evalAt cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [hRv, hQ i f, map_mul]
    linear_combination -(barHom p n S (x (.inl (Free.denominator f b))) ^ (n * k) *
      barHom p n S (evalRoot cc t Θ (𝒜.β f)) *
      ev (Kb p) _ (fun j => Dinv * evalRoot cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, barHom p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (Kb p) _ x (pull p _ n (classTowers b f) (R' i f))) *
        ∏ f, barHom p n S (evalRoot cc t Θ (𝒜.β f)) =
      barHom p n S (weightedSum (n * k) (x ∘ Sum.inl) (evalAt cc t 𝒜.D)
          (fun f => evalRoot cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [weightedSum, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (barHom p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, barHom p n S (evalRoot cc t Θ (𝒜.β f'))) * F1 i f b
  have hprod : ∏ f, barHom p n S (evalRoot cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (barHom p n S)).ne_zero
  have hE1' := congrArg (barHom p n S) hE1
  have hid' := congrArg (barHom p n S) hid
  simp only [map_mul, map_add, map_pow, map_prod] at hE1' hid'
  have hsumv : ∀ i (j : Fin 4) b, ev (Kb p) _ x (classSum p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, barHom p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (Kb p) _ x (pull p _ n (classTowers b f) (R' i f)) := fun i j b => by
    simp only [classSum, map_sum, map_mul, ev_towerBar hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, formSum, formQuotient, map_mul, map_add, map_mul, hsumv, hsumv,
      ev_towerBar hn, ev_towerBar hn, ev_towerBar hn]
    refine (mul_left_inj' hprod).1 ?_
    rw [zero_mul]
    linear_combination barHom p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      barHom p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      barHom p n S (x (.inl (.inr (.inr 0)))) * barHom p n S (x (.inr none)) * hL i 2 true +
      q i * hE1'
  ·
    have hdenv : ev (Kb p) _ x (denBar p _ n (β := Dependent ζ φ) (specialize c' den)) =
        barHom p n S (evalAt cS (x ∘ Sum.inl) den) := by
      rw [denBar, map_pow, ev_coeff_zero_wittEval hn Sum.inl, wittEval_specialize]
      rfl
    have hbh := ev_bar (K := Kb p) hn (fun l => t (.inl l)) h
    have hbarv : ev (Kb p) (fun _ : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ => n) x
        (bar p _ _ (rename (fun s => Sum.inl (Free.coordinate s)) (homogenize e h))) =
        barHom p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (Kb p) _ (fun l => t (.inl l)) (A i) *
          q i := by
      rw [ev_bar hn, aeval_rename,
        aeval_homogenize he _ (fun l => barHom p n S (t (.inl l))) (fun l => by
        change barHom p n S (x (.inl (.inl (some (.inl l))))) =
          barHom p n S (x (.inl (.inl none))) * barHom p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← hbh, hbarq]
      rfl
    have hAv : ∀ i, ev (Kb p) _ x (pull p _ n Sum.inl (formCoefficient p _ n c' cof (A' i))) =
        barHom p n S (evalAt cS (x ∘ Sum.inl) cof) *
          (barHom p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (Kb p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(hpull _ Sum.inl_injective).2.2.1, formCoefficient, map_mul, map_pow,
        ev_coeff_zero_wittEval hn (fun a => a), (hpull _ coordinate_injective).2.2.1,
        wittEval_specialize,
        hA' i S ((x ∘ Sum.inl) ∘ Free.coordinate) (fun l => t (.inl l)) (coeff_zero_ne_zero hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, hdenv, hbarv, map_sum]
    simp only [map_mul, hAv, formSum, ev_towerBar hn, hsumv]
    refine (mul_left_inj' hprod).1 ?_
    rw [zero_mul]
    have hs : (∑ i, barHom p n S (evalAt cS (x ∘ Sum.inl) cof) *
          (barHom p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (Kb p) _ (fun l => t (.inl l)) (A i)) * (barHom p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, barHom p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (Kb p) _ x (pull p _ n (classTowers true f) (R' i f)))) *
          ∏ f, barHom p n S (evalRoot cc t Θ (𝒜.β f)) =
        barHom p n S (evalAt cS (x ∘ Sum.inl) cof) * barHom p n S (x (.inl (.inl none))) ^ (n * k) *
          barHom p n S (x (.inl (.inr (.inr 1)))) * barHom p n S (weightedSum (n * k) (x ∘ Sum.inl)
            (evalAt cc t 𝒜.D) (fun f => evalRoot cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (Kb p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (barHom p n S (evalAt cS (x ∘ Sum.inl) cof) *
        barHom p n S (x (.inl (.inl none))) ^ (n * k) * ev (Kb p) _ (fun l => t (.inl l)) (A i) *
        barHom p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (Kb p) _ (fun l => t (.inl l)) (A i) * q i) * hid' - hs

theorem PolynomialLeaves.input_holds : Leaf InputImplicit := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hcof _
    p _ c' c hc hImp τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, hAR, hval⟩ := hImp
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (add_mul_le_of_step hG (by omega) (by omega)).trans hk''
  have hpull : PullFacts p (Kb p) n := AbcNumberFields.SharpDiscriminant.RationalSystems.pullFacts p (Kb p) n
  have hclear : Clear p (Kb p) n := AbcNumberFields.SharpDiscriminant.RationalSystems.clear p (Kb p) n
  choose R' hR' using fun i f => hclear (ζ := ζ) k (R i f) hn ((hAR i).2 f)
  choose A' hA' using fun i => hclear (ζ := σ) k (A i) hn (hAR i).1
  have key := family_identities hn hW hP hc he hval hpull
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have hN0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpullR : ∀ i f b, pull p _ n (classTowers (ι := σ ⊕ ν) b f) (R' i f) ∈
      weightedDegreeLE p (fun _ => n) (Kb p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpull _ (classTowers_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact DiagonalLocus.dLe_of_dEq (hR' i f).1)
  have hsum1 : ∀ i j b, classSum p (Kb p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weightedDegreeLE p (fun _ => n) (Kb p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => dLe_mul (towerBar_mem_one hn _) (hpullR i f b)
  have hpullτ : ∀ i f, pull p _ n (classTowers (ι := σ ⊕ ν) true f) (R' i f) ∈
      weightedDegreeLE p (fun _ => n) (Kb p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpull _ (classTowers_injective true f)).1 τ _ _ (mem_dLe_of_mem_dEq (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => formSum p _ n (R' i), fun i => formQuotient p _ n (R' i),
    fun i => formCoefficient p _ n c' cof (A' i), homogenize e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenize_ne_zero he h0, isHomogeneous_homogenize he,
    vanishes_of_isAlgClosed fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine mem_dLe_of_le (dLe_mul (towerBar_mem_dLe hn τ _) (Submodule.sum_mem _ fun f _ =>
      dLe_mul (mem_dLe_of_le (towerBar_mem_dLe hn τ _) (hτ f).2.1) (hpullτ i f))) (le_of_eq ?_)
    ring
  · exact mem_dLe_of_le (dLe_mul (towerBar_mem_one hn _) (hsum1 i 2 true)) (by linarith)
  · exact add_mem (mem_dLe_of_le (hsum1 i 3 false) (by linarith))
      (mem_dLe_of_le (dLe_mul (towerBar_mem_one hn _) (hsum1 i 2 true)) (by linarith))
  · refine mem_dLe_of_le (dLe_mul (coeff_zero_pow_mem_dLe hn _)
      ((hpull _ coordinate_injective).1 1 _ _ (by
        rw [Pi.one_comp]; exact DiagonalLocus.dLe_of_dEq (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (totalDegree_specialize_le c' cof).trans hcof.1
    linarith
  · exact vanishes_of_isAlgClosed fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end AbcNumberFields.V.Four
