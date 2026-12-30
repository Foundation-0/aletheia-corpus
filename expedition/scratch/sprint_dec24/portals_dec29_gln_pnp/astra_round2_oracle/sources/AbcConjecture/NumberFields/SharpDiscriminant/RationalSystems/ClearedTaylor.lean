module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RetractionStatements
public import AbcConjecture.Preliminaries.WittJets.Carry

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem deg_one_eq_levelWeight_mul {n : ℕ} {ι : Type} (a : Mon fun _ : ι => n) :
    deg p 1 a = (levelWeight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [deg, levelWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [dv, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem levelWeight_le_of_deg_le {n : ℕ} {ι : Type} (hn : 0 < n) {a : Mon fun _ : ι => n} {b : ℕ}
    (h : deg p 1 a ≤ b) : levelWeight p a ≤ p ^ (n - 1) * b := by
  rw [deg_one_eq_levelWeight_mul] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (levelWeight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (levelWeight p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (levelWeight p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem ev_teichmuller_mul_monomial' {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : Pt p ι S) (a : Mon dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ levelWeight p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittJetsTheory.teich_mul_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [levelWeight, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem wittEval_map {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    wittEval p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (wittEval p K z P) := by
  have h : wittEval p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (wittEval p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, wittEval, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [wittEval]
  exact RingHom.congr_fun h P

private theorem map_invClear {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (invClear m D) = invClear m (WittVector.map f D) := by
  simp [invClear, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem coeff_mul_of_eqn {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S} (h : Eqn m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem map_correction_coeff (hE : InvClearEqn) {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (φ : Jet K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (denWitt p K n (β := β) den) * y =
      WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (wittEval p K (fun a => uni p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((correction p K n den num (.inr l)).coeff j) =
      (φ ((denWitt p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (uni p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (correction p K n den num (.inr l)) =
      (y - WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (uni p _ K (.inr l))) *
        (WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (denWitt p K n (β := β) den) *
          invClear n (WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (denWitt p K n (β := β) den))) := by
    simp only [correction, Sum.elim_inr, rel, map_mul, map_neg, map_sub, map_invClear]
    rw [← hy]
    simp only [denWitt]
    ring
  have hE' := hE p S n (WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (denWitt p K n (β := β) den))
  have hc : φ ((correction p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (correction p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, coeff_mul_of_eqn hE' _ hj, ← map_pow, mul_comm, WittJetsTheory.teich_mul_coeff, WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem support_cop_subset {b : ℕ} {A : Jet K n (α ⊕ β)} (hA : A ∈ weightedDegreeLE p _ K 1 b) :
    (cop p _ K A).support ⊆ atMost p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold atMost
  rw [Set.Finite.mem_toFinset]
  show deg p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra hne
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hne
  have h1 := (mem_dLe.1 (D_dLe I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ deg p (1 : α ⊕ β → ℝ) a := deg_nonneg (fun _ => by simp) a
  linarith

private theorem sum_clean_taylor_eq_zero (hE : InvClearEqn) {S : Type} [Field S] [Algebra K S] [CharP S p]
    (φ : Jet K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : Jet K n (α ⊕ β)} (hn : 0 < n)
    (hden : denBar p K n (β := β) den ≠ 0) (hA : A ∈ weightedDegreeLE p _ K 1 b) (hV : Vanishes p K n den num A) :
    ∑ I ∈ atMost p (fun _ : α ⊕ β => n) b, D p K I A * ((denWitt p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - levelWeight p I)) * ev K _ (correction p K n den num) (monomial I 1)) = 0 := by
  have hc0 : (denWitt p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (denWitt p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, hd0⟩ : ∃ d0, φ ((denWitt p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have hd0ne : d0 ≠ 0 := fun h => hc0 (hφ (by rw [hd0, h, map_zero]))
  let X : Pt p (α ⊕ β) S := Pt.map (φ : Jet K n (α ⊕ β) →+* S) (uni p _ K)
  let Dm : WittVector p S := WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (denWitt p K n (β := β) den)
  have hDm0 : Dm.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact hd0
  have hU : IsUnit Dm := WittVector.isUnit_of_coeff_zero_ne_zero Dm (by rw [hDm0]; exact hd0ne)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (wittEval p K (fun a => uni p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, Dm * y l =
      WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (wittEval p K (fun a => uni p _ K (.inl a)) (num l)) := fun l => by
    show Dm * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : Pt p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (uni p _ K (.inl a)) := by
    funext a
    simp [η, X, Pt.map]
  have hden' : wittEval p K ((X + η) ∘ Sum.inl) den = Dm := by
    rw [hxl, wittEval_map]
    all_goals rfl
  have hnum' : ∀ l, wittEval p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : Jet K n (α ⊕ β) →+* S) (wittEval p K (fun a => uni p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, wittEval_map]
  have hvan : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [hden', hDm0]; exact hd0ne) fun l => by
    rw [hden', hnum', ← hy l]
    congr 1
    simp [η]
  have hXev : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := map_ev (p := p) φ (uni p (fun _ : α ⊕ β => n) K) Q
    rwa [ev_uni] at h
  have hcorr : ∀ I : Mon fun _ : α ⊕ β => n, φ (ev K _ (correction p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ levelWeight p I * ev K _ η (monomial I 1) := by
    intro I
    rw [map_ev, ← ev_teichmuller_mul_monomial' (d0 ^ n) η I]
    congr 1
    refine ev_congr fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [correction, Pt.map, η]
    · rw [show (Pt.map (φ : Jet K n (α ⊕ β) →+* S) (correction p K n den num) (.inr l)).coeff (i : ℕ) =
          φ ((correction p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        map_correction_coeff den num hE φ l (y l) (hy l) i.2, WittJetsTheory.teich_mul_coeff, hd0]
      all_goals rfl
  have hP : ∀ I ∈ atMost p (fun _ : α ⊕ β => n) b, levelWeight p I ≤ p ^ (n - 1) * b := fun I hI => by
    unfold atMost at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact levelWeight_le_of_deg_le hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ atMost p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((denWitt p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - levelWeight p I)) * ev K _ (correction p K n den num) (monomial I 1)))
      = ∑ I ∈ atMost p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, hcorr I, hXev (D p K I A), hd0]
        have e : n * (p ^ (n - 1) * b - levelWeight p I) + n * levelWeight p I = n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (levelWeight p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, taylor X η A (support_cop_subset hA)]
    _ = 0 := by rw [hvan, mul_zero]

end

end AbcNumberFields.SharpDiscriminant.RationalSystems

theorem AbcNumberFields.SharpDiscriminant.RationalSystems.cleanTaylorOf : AbcNumberFields.SharpDiscriminant.RationalSystems.CleanTaylorOf := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (AbcNumberFields.SharpDiscriminant.Rat.Jet K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (AbcNumberFields.SharpDiscriminant.Rat.Jet K n (α ⊕ β)))).injective p
  exact AbcNumberFields.SharpDiscriminant.RationalSystems.sum_clean_taylor_eq_zero den num hE
    (IsScalarTower.toAlgHom K (AbcNumberFields.SharpDiscriminant.Rat.Jet K n (α ⊕ β)) (FractionRing (AbcNumberFields.SharpDiscriminant.Rat.Jet K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV
