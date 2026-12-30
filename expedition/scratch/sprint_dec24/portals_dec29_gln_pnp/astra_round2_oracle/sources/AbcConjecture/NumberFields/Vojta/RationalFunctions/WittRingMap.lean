module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.IsobaricDegrees

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Rational.InputExists
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V

variable {p : ℕ} [Fact p.Prime]

def barHom (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem barHom_apply {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    barHom p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def towerBar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : Jet K n ι :=
  (uni p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def bottom {ι : Type} (hn : 0 < n) (l : ι) : Var fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem uni_coeff_zero {ι : Type} (hn : 0 < n) (l : ι) :
    (uni p (fun _ : ι => n) K l).coeff 0 = X (bottom hn l) := by
  simp [uni, hn, bottom]

omit [Fact p.Prime] in
theorem ev_uni_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x ((uni p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [uni_coeff_zero hn]
  exact ev_X (K := K) x _

theorem ev_towerBar {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x (towerBar p K n l) = barHom p n S (x l) := by
  rw [towerBar, map_pow, ev_uni_coeff_zero hn, barHom_apply]

theorem towerBar_mem_dLe {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    towerBar p K n l ∈ weightedDegreeLE p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [towerBar, uni_coeff_zero hn, X_pow_eq_monomial]
  refine mem_dLe.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [dv, bottom, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem towerBar_mem_one {ι : Type} (hn : 0 < n) (l : ι) : towerBar p K n l ∈ weightedDegreeLE p (fun _ : ι => n) K 1 1 :=
  towerBar_mem_dLe hn 1 l

theorem mem_dLe_of_le {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : Jet K n ι} (h : A ∈ weightedDegreeLE p _ K ω a) (hab : a ≤ b) :
    A ∈ weightedDegreeLE p _ K ω b :=
  mem_dLe.2 fun c hc => (mem_dLe.1 h c hc).trans hab

theorem mem_dLe_of_mem_dEq {ι : Type} {ω : ι → ℝ} {A : Jet K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ dEq p _ K 1 c) : A ∈ weightedDegreeLE p _ K ω (t₀ * c) := by
  refine DiagonalLocus.dLe_of_le (ω' := fun _ => t₀) hω le_rfl (mem_dLe.2 fun a ha => le_of_eq ?_)
  rw [← mem_dEq.1 h a ha]
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem prod_mem_dLe {ι α : Type} (s : Finset α) (A : α → Jet K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ weightedDegreeLE p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ weightedDegreeLE p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact dLe_mul (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem ev_coeff_zero_wittEval {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι) (x : Pt p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((wittEval p K (fun a => uni p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (wittEval p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (wittEval p K (fun a => uni p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (wittEval p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [wittEval, WittVector.map_coeff]
    · simp [wittEval, ev_uni_coeff_zero hn]
  exact DFunLike.congr_fun h F

theorem wittEval_specialize {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    wittEval p K x (specialize c F) = evalAt (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (wittEval p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      evalAt (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [wittEval, evalAt]
  exact DFunLike.congr_fun h F

theorem ev_bar {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (h : MvPolynomial ι K) : ev K _ x (bar p (fun _ : ι => n) K h) = aeval (fun l => barHom p n S (x l)) h := by
  have : (ev K _ x).comp (bar p (fun _ : ι => n) K) = aeval fun l => barHom p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, bar, aeval_X, aeval_X]
    show ev K _ x (towerBar p K n l) = _
    exact ev_towerBar hn x l
  exact DFunLike.congr_fun this h

theorem coeff_zero_pow_mem_dLe [CharP K p] {α : Type} (hn : 0 < n) (F : MvPolynomial α (WittVector p K)) :
    (wittEval p K (fun a => uni p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weightedDegreeLE p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (wittEval p K (fun a => uni p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((barHom p n (Jet K n α)).comp (WittVector.map (algebraMap K (Jet K n α))))
        (fun a => towerBar p K n a) F := by
    rw [← barHom_apply, wittEval, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((barHom p n (Jet K n α)).comp (WittVector.map (algebraMap K (Jet K n α)))) (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [barHom_apply, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (mem_dLe_of_le (prod_mem_dLe _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => dLe_pow (towerBar_mem_one hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def homogenize (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem degree_le_of_mem_support {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem isHomogeneous_homogenize {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (homogenize e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degree_le_of_mem_support he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_homogenize {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (homogenize e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [homogenize, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degree_le_of_mem_support he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ), Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) * ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem homogenize_ne_zero {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    homogenize e h ≠ 0 := by
  intro H
  have := aeval_homogenize (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem vanishes_of_isAlgClosed {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : Jet K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : Pt p (α ⊕ β) S),
      (wittEval p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, wittEval p K (x ∘ Sum.inl) den * x (.inr l) = wittEval p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    Vanishes p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hmap : ∀ F, wittEval p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (wittEval p K (x ∘ Sum.inl) F) := by
    intro F
    have : wittEval p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (wittEval p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [wittEval, WittVector.map_coeff]
      · simp [wittEval, Pt.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (Pt.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hmap, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hmap, hmap, ← hrel l, map_mul]; rfl)
  rw [← map_ev] at key
  exact hj (by rw [key, map_zero])

theorem mul_mul_of_mul_eq_one {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) : u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_zero_ne_zero {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) : y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem coordinate_injective {σ ν φ : Type} : Function.Injective (Free.coordinate (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [Free.coordinate]

def classTowers {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → Free ι φ ⊕ Dependent ζ φ
  | none => .inl (Free.denominator f s)
  | some i => .inr (some (f, s, i))

theorem classTowers_injective {ι ζ φ : Type} (s : Bool) (f : φ) : Function.Injective (classTowers (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [classTowers]

section Forms
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def classSum (j : Fin 4) (s : Bool) (R' : φ → Jet K n (Option ζ)) : Jet K n (Free ι φ ⊕ Dependent ζ φ) :=
  ∑ f, towerBar p K n (.inl (.inr (.inl (f, j)))) * pull p K n (classTowers s f) (R' f)

def formSum (R' : φ → Jet K n (Option ζ)) : Jet K n (Free ι φ ⊕ Dependent ζ φ) :=
  towerBar p K n (.inl (.inr (.inr 1))) * classSum p K n 2 true R'

def formQuotient (R' : φ → Jet K n (Option ζ)) : Jet K n (Free ι φ ⊕ Dependent ζ φ) :=
  classSum p K n 3 false R' + towerBar p K n (.inr none) * classSum p K n 2 true R'

def formCoefficient {γ σ ν : Type} (c' : Option γ → WittVector p K) (cof : MvPolynomial (Option γ ⊕ Free (σ ⊕ ν) φ) ℤ)
    (A' : Jet K n (Option σ)) : Jet K n (Free (σ ⊕ ν) φ) :=
  (wittEval p K (fun a => uni p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n Free.coordinate A'
end Forms

end AbcNumberFields.V.Rational.InputExists

namespace AbcNumberFields.V.Rational
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V InputExists

open Classical in
theorem inputExistsOf_alt : InputExistsOf := by
  intro tools bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e den cof num hn hW hP
  obtain ⟨Ncof, hNcof, -⟩ := bound (Option γ) (Free (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + Ncof, fun p _ c' c hc m Q A R h h0 he hbar hAR τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, hpull, hclear⟩ := tools p (JetTheory.Kb p) n
  choose R' hR' using fun i f => hclear k (R i f) hn ((hAR i).2 f).1
  choose A' hA' using fun i => hclear k (A i) hn (hAR i).1
  have hk : ((n * k + 2 + Ncof : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have hN0 : (0 : ℝ) ≤ Ncof := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpullR : ∀ i f b, pull p _ n (classTowers (ι := σ ⊕ ν) b f) (R' i f) ∈
      weightedDegreeLE p (fun _ => n) (JetTheory.Kb p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpull _ (classTowers_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact DiagonalLocus.dLe_of_dEq (hR' i f).1)
  have hsum1 : ∀ i j b, classSum p (JetTheory.Kb p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weightedDegreeLE p (fun _ => n) (JetTheory.Kb p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => dLe_mul (towerBar_mem_one hn _) (hpullR i f b)
  have hpullτ : ∀ i f, pull p _ n (classTowers (ι := σ ⊕ ν) true f) (R' i f) ∈
      weightedDegreeLE p (fun _ => n) (JetTheory.Kb p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpull _ (classTowers_injective true f)).1 τ _ _ (mem_dLe_of_mem_dEq (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (JetTheory.Kb p) S]
      (x : Pt p (Free (σ ⊕ ν) φ ⊕ Dependent ζ φ) S),
      (wittEval p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, wittEval p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        wittEval p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (JetTheory.Kb p) _ x (formSum p _ n (R' i) -
        towerBar p _ n (.inl (.inr (.inr 0))) * formQuotient p _ n (R' i)) = 0) ∧
      ev (JetTheory.Kb p) _ x (denBar p _ n (β := Dependent ζ φ) (specialize c' den) *
          bar p _ _ (rename (fun s => Sum.inl (Free.coordinate s)) (homogenize e h)) -
        ∑ i, pull p _ n Sum.inl (formCoefficient p _ n c' cof (A' i)) * formSum p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (JetTheory.Kb p) S).injective p
    simp only [wittEval_specialize] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (JetTheory.Kb p) S) (c' g) with hcS
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (JetTheory.Kb p) S) (c g) with hcc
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
    have hQ : ∀ i f, ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (Q i) =
        barHom p n S (Dinv * evalRoot cc t Θ (𝒜.β f)) *
          ev (JetTheory.Kb p) _ (fun j => Dinv * evalRoot cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((hAR i).2 f).2 S t Θ _ _ (coeff_zero_ne_zero hD) hΘ
        (fun j => mul_mul_of_mul_eq_one hDinv _) (mul_mul_of_mul_eq_one hDinv _)
    have hwZ : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (Free.denominator f b)) * (Dinv * evalRoot cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination Dinv * hz f b j - x (.inr (some (f, b, j))) * hDinv
    have hRv : ∀ i f b, ev (JetTheory.Kb p) _ x (pull p _ n (classTowers b f) (R' i f)) =
        barHom p n S (x (.inl (Free.denominator f b))) ^ (n * k) *
          ev (JetTheory.Kb p) _ (fun j => Dinv * evalRoot cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(hpull _ (classTowers_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ classTowers b f) _ (coeff_zero_ne_zero (hnu f b)) (fun j => hwZ f b j)
    have hd : barHom p n S Dinv * barHom p n S (evalAt cc t 𝒜.D) = 1 := by
      rw [← map_mul, hDinv, map_one]
    have F1 : ∀ i f b, ev (JetTheory.Kb p) _ x (pull p _ n (classTowers b f) (R' i f)) *
        barHom p n S (evalRoot cc t Θ (𝒜.β f)) = barHom p n S (x (.inl (Free.denominator f b))) ^ (n * k) *
          barHom p n S (evalAt cc t 𝒜.D) * ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (Q i) := fun i f b => by
      rw [hRv, hQ i f, map_mul]
      linear_combination -(barHom p n S (x (.inl (Free.denominator f b))) ^ (n * k) *
        barHom p n S (evalRoot cc t Θ (𝒜.β f)) *
        ev (JetTheory.Kb p) _ (fun j => Dinv * evalRoot cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, barHom p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (JetTheory.Kb p) _ x (pull p _ n (classTowers b f) (R' i f))) *
          ∏ f, barHom p n S (evalRoot cc t Θ (𝒜.β f)) =
        barHom p n S (weightedSum (n * k) (x ∘ Sum.inl) (evalAt cc t 𝒜.D) (fun f => evalRoot cc t Θ (𝒜.β f)) j b) *
          ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [weightedSum, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (barHom p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, barHom p n S (evalRoot cc t Θ (𝒜.β f'))) * F1 i f b
    have hprod : ∏ f, barHom p n S (evalRoot cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (barHom p n S)).ne_zero
    have hE1' := congrArg (barHom p n S) hE1
    have hid' := congrArg (barHom p n S) hid
    simp only [map_mul, map_add, map_pow, map_prod] at hE1' hid'
    have hsumv : ∀ i (j : Fin 4) b, ev (JetTheory.Kb p) _ x (classSum p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, barHom p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (JetTheory.Kb p) _ x (pull p _ n (classTowers b f) (R' i f)) := fun i j b => by
      simp only [classSum, map_sum, map_mul, ev_towerBar hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, formSum, formQuotient, map_mul, map_add, map_mul, hsumv, hsumv, ev_towerBar hn,
        ev_towerBar hn, ev_towerBar hn]
      refine (mul_left_inj' hprod).1 ?_
      rw [zero_mul]
      linear_combination barHom p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        barHom p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        barHom p n S (x (.inl (.inr (.inr 0)))) * barHom p n S (x (.inr none)) * hL i 2 true +
        ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (Q i) * hE1'
    ·
      have hdenv : ev (JetTheory.Kb p) _ x (denBar p _ n (β := Dependent ζ φ) (specialize c' den)) =
          barHom p n S (evalAt cS (x ∘ Sum.inl) den) := by
        rw [denBar, map_pow, ev_coeff_zero_wittEval hn Sum.inl, wittEval_specialize]
        rfl
      have hbh := ev_bar (K := JetTheory.Kb p) hn (fun l => t (.inl l)) h
      have hbarv : ev (JetTheory.Kb p) (fun _ : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ => n) x
          (bar p _ _ (rename (fun s => Sum.inl (Free.coordinate s)) (homogenize e h))) =
          barHom p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (A i) *
            ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (Q i) := by
        rw [ev_bar hn, aeval_rename, aeval_homogenize he _ (fun l => barHom p n S (t (.inl l))) (fun l => by
          show barHom p n S (x (.inl (.inl (some (.inl l))))) =
            barHom p n S (x (.inl (.inl none))) * barHom p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← hbh, hbar, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (JetTheory.Kb p) _ x (pull p _ n Sum.inl (formCoefficient p _ n c' cof (A' i))) =
          barHom p n S (evalAt cS (x ∘ Sum.inl) cof) * (barHom p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(hpull _ Sum.inl_injective).2.2.1, formCoefficient, map_mul, map_pow,
          ev_coeff_zero_wittEval hn (fun a => a), (hpull _ coordinate_injective).2.2.1, wittEval_specialize,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ Free.coordinate) (fun l => t (.inl l)) (coeff_zero_ne_zero hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, hdenv, hbarv, map_sum]
      simp only [map_mul, hAv, formSum, ev_towerBar hn, hsumv]
      refine (mul_left_inj' hprod).1 ?_
      rw [zero_mul]
      have hs : (∑ i, barHom p n S (evalAt cS (x ∘ Sum.inl) cof) * (barHom p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (A i)) * (barHom p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, barHom p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (JetTheory.Kb p) _ x (pull p _ n (classTowers true f) (R' i f)))) *
            ∏ f, barHom p n S (evalRoot cc t Θ (𝒜.β f)) =
          barHom p n S (evalAt cS (x ∘ Sum.inl) cof) * barHom p n S (x (.inl (.inl none))) ^ (n * k) *
            barHom p n S (x (.inl (.inr (.inr 1)))) * barHom p n S (weightedSum (n * k) (x ∘ Sum.inl)
              (evalAt cc t 𝒜.D) (fun f => evalRoot cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (A i) * ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (barHom p n S (evalAt cS (x ∘ Sum.inl) cof) * barHom p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (A i) * barHom p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (A i) *
        ev (JetTheory.Kb p) _ (fun l => t (.inl l)) (Q i)) * hid' - hs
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
      ((hpull _ coordinate_injective).1 1 _ _ (by rw [Pi.one_comp]; exact DiagonalLocus.dLe_of_dEq (hA' i).1))) ?_
    have := hNcof (WittVector p (JetTheory.Kb p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ Ncof := by exact_mod_cast this
    linarith
  · exact vanishes_of_isAlgClosed fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end AbcNumberFields.V.Rational
