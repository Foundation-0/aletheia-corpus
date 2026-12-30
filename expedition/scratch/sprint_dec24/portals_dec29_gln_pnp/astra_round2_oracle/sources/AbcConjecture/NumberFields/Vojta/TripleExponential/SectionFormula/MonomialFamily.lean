module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate AbcNumberFields.V.Taylor
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.SharpDiscriminant.Rat (Jet)
open AbcFoundations.JetTheory (Kb)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem deg_add_mon (ω : ι → ℝ) (a b : Mon dep) : deg p ω (a + b) = deg p ω a + deg p ω b
    := by
  simp [deg, map_add]

private theorem mem_dLe_mono {ω : ι → ℝ} {x y : ℝ} {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω x) (h : x
    ≤ y) :
    Q ∈ weightedDegreeLE p dep K ω y :=
  mem_dLe.2 fun b hb => (mem_dLe.1 hQ b hb).trans h

private theorem mul_mem_dLe_add {ω : ι → ℝ} {x y : ℝ} {P Q : O K dep} (hP : P ∈ weightedDegreeLE p dep K ω x)
    (hQ : Q ∈ weightedDegreeLE p dep K ω y) : P * Q ∈ weightedDegreeLE p dep K ω (x + y) := by
  classical
  rw [mem_dLe] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [deg_add_mon]
  exact add_le_add (hP b hb) (hQ c hc)

private theorem one_mem_dLe (ω : ι → ℝ) : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  rw [mem_dLe]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [deg]

private theorem pow_mem_dLe_mul {ω : ι → ℝ} {x : ℝ} {P : O K dep} (hP : P ∈ weightedDegreeLE p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ weightedDegreeLE p dep K ω (k * x) := by
  induction k with
  | zero => simpa using one_mem_dLe ω
  | succ k ih =>
    rw [pow_succ]
    have h := mul_mem_dLe_add ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h

private theorem X_mem_weightedDegreeLE₂ (ω : ι → ℝ) (v : Var dep) : (X v : O K dep) ∈ weightedDegreeLE p dep K ω (ω v.1.1 *
    dv p v) := by
  rw [mem_dLe]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [deg, Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem deg_nonneg_one (a : Mon dep) : 0 ≤ deg p (1 : ι → ℝ) a := by
  unfold deg
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, dv]; positivity) _

end Degrees

section Growth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem sq_le_of_isMonotoneDominating (hG : IsMonotoneDominating a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = fair a x := rfl
    _ ≤ G x := hG.2 x

private theorem add_add_mul_le_of_polyDominating (hG : IsMonotoneDominating a G) {u v z : ℕ} (hu : u ≤ z) (hv : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := sq_le_of_isMonotoneDominating hG z
  nlinarith [Nat.mul_le_mul hu hv]

private theorem iterate_le_iterate (hG : IsMonotoneDominating a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have hstep : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := sq_le_of_isMonotoneDominating hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hstep _ _)

private theorem apply_iterate_le (hG : IsMonotoneDominating a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h

end Growth

section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}

private theorem satisfies_map {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (Kb p)} (hc :
    Satisfies I c)
    (S : Type) [CommRing S] [Algebra (Kb p) S] :
    Satisfies I fun g => WittVector.map (algebraMap (Kb p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (Kb p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

end Points

section Growth2
variable {a : ℕ} {G : ℕ → ℕ}

private theorem pow_four_le_of_polyDominating (hG : IsMonotoneDominating a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = fair a x := rfl
    _ ≤ G x := hG.2 x

private theorem le_iterate_of_le (hG : IsMonotoneDominating a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (iterate_le_iterate hG hij le_rfl)

private theorem add_le_iterate (hG : IsMonotoneDominating a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hv : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := add_add_mul_le_of_polyDominating hG hu hv
  rw [Function.iterate_succ_apply']
  omega

private theorem mul_le_iterate (hG : IsMonotoneDominating a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hv : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := add_add_mul_le_of_polyDominating hG hu hv
  rw [Function.iterate_succ_apply']
  omega

private theorem self_le_iterate (hG : IsMonotoneDominating a G) (i x : ℕ) : x ≤ G^[i] x :=
  iterate_le_iterate hG (Nat.zero_le i) le_rfl

end Growth2

section Models
variable {γ Φ : Type} {s : ℕ}

private theorem bounded_mono_le {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem boundedPoly_mono_le {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : BoundedPoly g q) : BoundedPoly g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono_le h (hq.2 k)⟩

private theorem valid_mono [Fintype γ] [Fintype Φ] {𝓜 : Model γ s Φ Unit} {I : Ideal (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : Valid g 𝓜 I) (h : g ≤ g') : Valid g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, bounded_mono_le h hV.2.2.2.1, boundedPoly_mono_le h hV.2.2.2.2.1,
    fun f => boundedPoly_mono_le h (hV.2.2.2.2.2.1 f), fun β => bounded_mono_le h (hV.2.2.2.2.2.2
        β)⟩

private theorem totalDegree_eval₂_int_le {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd

end Models

section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : Model γ s Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : Classes Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (Kb p)}

private def bottomVar {ι : Type} (hn : 0 < n) (l : ι) : Var fun _ : ι => n := ⟨(l, 0), hn⟩

private theorem bottom_mem_dLe {ι : Type} (hn : 0 < n) (l : ι) :
    (X (bottomVar hn l) : Jet (Kb p) n ι) ∈ weightedDegreeLE p (fun _ : ι => n) (Kb p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := X_mem_weightedDegreeLE₂ (p := p) (K := Kb p) (1 : ι → ℝ) (bottomVar (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, dv, bottomVar, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

private theorem coeff_zero_pow {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k

private theorem isSection_mono {b D k k' : ℕ} {P : Jet (Kb p) n Φ} (hP : IsSection 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : IsSection 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, hv⟩ := hP f
  ⟨R, mem_dLe_mono hR (by exact_mod_cast hk), hv⟩

private theorem gain_algebra {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key

private theorem isSection_mul_bottom (hn : 0 < n) (hH : ModelHolds 𝓜 I) (hc : Satisfies I c) {b D
    k : ℕ}
    {P : Jet (Kb p) n Φ} (hP : IsSection 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ} (hir : i ≤ r) :
    IsSection 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (bottomVar hn a₁) - X (bottomVar hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, hRv⟩ := hP f
  have hq1 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hiq : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r hq1)
  let Z : Option Φ → Jet (Kb p) n (ζ ⊕ Option Φ) := fun o => X (bottomVar hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => bottom_mem_dLe (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := mul_mem_dLe_add hR (mul_mem_dLe_add (pow_mem_dLe_mul (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (pow_mem_dLe_mul (hw none) (r * p ^ (n - 1) - i)))
    refine mem_dLe_mono h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub hiq]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u hpt
    have hinv := (hH _ _ T Θ v (satisfies_map hc S) hpt.1 hpt.2.1 hpt.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' hiq).symm⟩
    rw [map_mul, map_pow, map_sub, hRv S T Θ v u hpt, hN, Nat.add_sub_cancel_left]
    simp only [formValue, Classes.gainTop, Classes.entryTop, WittVector.mul_coeff_zero,
        coeff_zero_pow, Z,
      map_mul, map_pow, map_sub, ev_X]
    simp only [bottomVar, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact gain_algebra _ _ _ _ _ _ _ _ _ _ _ hN hYW

end Sections

section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}

private def levelZeroDiscriminant (𝓜 : Model γ s Φ Unit) (c : γ → WittVector p (Kb p)) (q : ℕ) : MvPolynomial (Fin
    s) (Kb p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl

private theorem totalDegree_levelZeroDiscriminant (𝓜 : Model γ s Φ Unit) (c : γ → WittVector p (Kb p)) (q : ℕ) :
    (levelZeroDiscriminant 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  totalDegree_eval₂_int_le _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]

private theorem ev_bar_eq (hn : 0 < n) {S : Type} [CommRing S] [Algebra (Kb p) S] (T : Pt p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (Kb p)) :
    ev (Kb p) (fun _ : Fin s => n) T (bar p (fun _ : Fin s => n) (Kb p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (Kb p) (fun _ : Fin s => n) T).comp (bar p (fun _ : Fin s => n) (Kb p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, bar, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (uni p (fun _ : Fin s => n) (Kb p) l).coeff 0 = X (bottomVar hn l) := by
      simp [uni, hn, bottomVar]
    rw [hu, ev_X]
    rfl
  exact DFunLike.congr_fun this h

private theorem ev_bar_levelZeroDiscriminant (hn : 0 < n) (𝓜 : Model γ s Φ Unit) (c : γ → WittVector p (Kb p)) {S
    : Type}
    [CommRing S] [Algebra (Kb p) S] [CharP S p] (T : Pt p (Fin s) S) :
    ev (Kb p) (fun _ : Fin s => n) T (bar p (fun _ : Fin s => n) (Kb p) (levelZeroDiscriminant 𝓜 c (p ^ (n - 1))))
        =
      (evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [ev_bar_eq hn, levelZeroDiscriminant]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (Kb p) →ₐ[Kb p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [evalAt, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [evalAt, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end Discriminant

section Assembly
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : Model γ s Φ Unit}
  {𝒞 : Classes Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (Kb p)}

omit [Fact p.Prime] in
private theorem deg_le_of_mem_antidiagonal {J : Mon fun _ : Fin s => n}
    {q : (Mon fun _ : Fin s => n) × (Mon fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : deg p 1 q.1 ≤ deg p 1 J ∧ deg p 1 q.2 ≤ deg p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, deg_add_mon]
  exact ⟨le_add_of_nonneg_right (deg_nonneg_one _), le_add_of_nonneg_left (deg_nonneg_one _)⟩

private theorem familyAt_of_fintype {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y → Jet (Kb p) n (Fin
    s))
    (P : Y → Jet (Kb p) n Φ) (h : MvPolynomial (Fin s) (Kb p)) (h0 : h ≠ 0) (hdeg : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ weightedDegreeLE p _ _ 1 e) (hP : ∀ y, IsSection 𝓜 𝒞 p n c b D e (P y))
    (hval : ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S), WittPoint 𝓜 p c T Θ v
        →
      ev (Kb p) _ T (bar p (fun _ : Fin s => n) _ h) = ∑ y, ev (Kb p) _ T (A y) * ev (Kb p) _ v (P
          y)) :
    FamilyAt 𝓜 𝒞 p n c b D e := by
  let eY := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (eY.symm i), fun i => P (eY.symm i), h, h0, hdeg,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v hpt
  rw [hval S T Θ v hpt]
  exact (Equiv.sum_comp eY.symm fun y => ev (Kb p) _ T (A y) * ev (Kb p) _ v (P y)).symm

end Assembly

theorem monomialFamilyOf_holds : MonomialFamilyOf := by
  intro hOne a G G' hStep hJC hJN hST hEP γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := hStep.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', hTay⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := pow_four_le_of_polyDominating hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have h6 : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have h8 : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have hD'2 : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := sq_le_of_isMonotoneDominating hG g
    have := le_iterate_of_le hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := add_le_iterate hG hg2 hD'2
    have h9 := le_iterate_of_le hG h (by norm_num : 2 + 1 ≤ 9)
    have := hStep.2 g
    omega
  intro b p _ hp c hc hGS
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have hb0 : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := add_add_mul_le_of_polyDominating hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have hGg₁ : G (b * g + 2 * g) ≤ G^[2] (g + b) := apply_iterate_le hG hg₁
  have hD'x : D' ≤ G^[2] (g + b) := hD'2.trans (iterate_le_iterate hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := add_le_iterate hG hGg₁ hD'x
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (self_le_iterate hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (hStep.2 _)
  obtain ⟨P, hPdeg, hPnz, hFamilySection⟩ := hOne γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc hGS
  have hgg₁ : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, hNdeg, P', hP'deg, hN0, hNP⟩ :=
    hJN γ Φ s 𝓜 I n (b * g + 2 * g) (valid_mono hV hgg₁) hn (by omega) p c hc P hPdeg hPnz
  obtain ⟨e₁, he₁, hElim⟩ := hEP s n (G (b * g + 2 * g)) (by omega) hn
  have he₁x : e₁ ≤ G^[3] (g + b) := he₁.trans (apply_iterate_le hG hGg₁)
  have hpe : e₁ < p := (hfin _ (le_iterate_of_le hG he₁x (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, hh0, hhdeg, hbar, hJA⟩ := hElim p hpe (Kb p) N hN0 hNdeg
  obtain ⟨Δ, hΔ⟩ := hTay p c hc
  have hgg₂ : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := sq_le_of_isMonotoneDominating hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, hCoord⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (valid_mono hV hgg₂) hn (by
      omega)
  choose! B hBdeg hBval using hCoord p c hc
  have hEx : E ≤ G^[4] (g + b) := hE.trans (apply_iterate_le hG hg₂)
  have hWg : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let Xa : Jet (Kb p) n Φ := X (bottomVar hn a₁) - X (bottomVar hn a₂)
  by_cases hδ : levelZeroDiscriminant 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v hpt
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (Kb p) S).injective p
    exfalso
    have hu : IsUnit ((evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (hpt.1.map WittVector.constantCoeff).pow _
    rw [← ev_bar_levelZeroDiscriminant hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine familyAt_of_fintype (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * Xa
          ^ (y.2.2 : ℕ))
    (h * levelZeroDiscriminant 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero hh0 (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add hhdeg ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((totalDegree_levelZeroDiscriminant 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := mul_le_iterate hG hEx (hgx 4)
    have h6 := add_le_iterate hG (le_iterate_of_le hG he₁x (by norm_num : 3 ≤ 5)) h5
    exact le_iterate_of_le hG h6 (by norm_num)
  ·
    intro y
    have hq := deg_le_of_mem_antidiagonal (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (hJA y.1).1)).1 _ P' hP'deg
    refine mem_dLe_mono (mul_mem_dLe_add (hJA y.1).2 (hBdeg _ hmem y.2.2)) ?_
    have h4 := apply_iterate_le hG hg₂
    have h5 := add_le_iterate hG (le_iterate_of_le hG he₁x (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (le_iterate_of_le hG h5 (by norm_num))
  ·
    intro y
    have hq := deg_le_of_mem_antidiagonal (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (hJA y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P hFamilySection
    have h2 := isSection_mul_bottom hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans hWg)
    refine isSection_mono h2 (hfin _ ?_)
    have h3 := add_le_iterate hG (le_iterate_of_le hG hg₁ (by norm_num : 1 ≤ 2)) hD'x
    have h4 := add_le_iterate hG h3 (hgx 3)
    exact le_iterate_of_le hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v hpt
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (Kb p) S).injective p
    have hΘ' : Θ.coeff 0 = ev (Kb p) _ v Xa := by
      have hd := (hΘ (WittVector p S) _ T Θ v (satisfies_map hc S) hpt.1 hpt.2.1 hpt.2.2).1
      rw [← hd, map_sub, ev_X, ev_X]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, ev_bar_levelZeroDiscriminant hn 𝓜 c T, hbar, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (hJA i).1).2.2 N P P' hNP S T Θ v hpt, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := deg_le_of_mem_antidiagonal (p := p) q.2
    have hBv := hBval _ ((hΔ _ (hq.2.trans (hJA i).1)).1 _ P' hP'deg) S T Θ v hpt
    calc _ = ev (Kb p) _ T (A i) * ev (Kb p) _ v (Δ q.1.1 P) *
          ((evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (Kb p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [hBv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, hΘ']
          ring

end AbcNumberFields.V.Four
