module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcFoundations.WittJets.WittPolynomials
open AbcNumberFields.SharpDiscriminant.Core (Eqn)

variable {p : ℕ} {m : ℕ}

section Above

private lemma above_zero {ι S : Type} [CommRing S] (w : ℕ) :
    Above p m w (0 : O S fun _ : ι => m + 1) := by
  intro a ha; simp at ha

private lemma above_mono {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : O S fun _ : ι => m + 1} (hP : Above p m w P) : Above p m w' P :=
  fun a ha => h.trans (hP a ha)

private lemma above_add {ι S : Type} [CommRing S] {w : ℕ} {P Q : O S fun _ : ι => m + 1}
    (hP : Above p m w P) (hQ : Above p m w Q) : Above p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma above_neg {ι S : Type} [CommRing S] {w : ℕ} {P : O S fun _ : ι => m + 1}
    (hP : Above p m w P) : Above p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha

private lemma above_sub {ι S : Type} [CommRing S] {w : ℕ} {P Q : O S fun _ : ι => m + 1}
    (hP : Above p m w P) (hQ : Above p m w Q) : Above p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact above_add hP (above_neg hQ)

private lemma above_mul {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : O S fun _ : ι => m + 1}
    (hP : Above p m w P) (hQ : Above p m w' Q) : Above p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma above_mul_left {ι S : Type} [CommRing S] {w : ℕ} (P : O S fun _ : ι => m + 1)
    {Q : O S fun _ : ι => m + 1} (hQ : Above p m w Q) : Above p m w (P * Q) := by
  simpa using above_mul (w := 0) (fun a _ => Nat.zero_le _) hQ

private lemma above_sum {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → O S fun _ : ι => m + 1) (h : ∀ k ∈ s, Above p m w (f k)) :
    Above p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Above p m w) (fun _ _ => above_add) (above_zero w) h

private lemma above_pow {ι S : Type} [CommRing S] {w : ℕ} {P : O S fun _ : ι => m + 1}
    (hP : Above p m w P) (k : ℕ) : Above p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact above_mul ih hP

private lemma above_prod {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → O S fun _ : ι => m + 1) (h : ∀ k ∈ s, Above p m (w k) (f k)) :
    Above p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact above_mul (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

private lemma weight_eq_sum {ι : Type} (a : Var (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : Var (fun _ : ι => m + 1) => levelWeight p m v.1.2) a =
      ∑ v ∈ a.support, a v * levelWeight p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl

private lemma levelWeight_pos [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < levelWeight p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)

private lemma above_X {ι S : Type} [CommRing S] (v : Var fun _ : ι => m + 1) :
    Above p m (levelWeight p m v.1.2) (X v : O S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [weight_eq_sum]

private lemma above_one [Fact p.Prime] {ι S : Type} [CommRing S] {P : O S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : Above p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr hv
  rw [weight_eq_sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * levelWeight p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hv (levelWeight_pos v.2).ne')

private lemma above_lin {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : Var fun _ : ι => m + 1) : Above p m (levelWeight p m v.1.2) (lin p m J (X v)) := by
  rw [lin, aeval_X]
  exact above_sum _ _ fun k _ => above_mul_left _ (above_X (S := S) ⟨(k, v.1.2), v.2⟩)

private lemma above_eval₂ {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* O S fun _ : ι => m + 1) (g : Var (fun _ : κ₁ => m + 1) → O S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, Above p m (levelWeight p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : O A fun _ : κ₁ => m + 1} (hP : Above p m w P) : Above p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine above_sum _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine above_mul_left _ ?_
  have hdw := hP d hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hdw; omega
  obtain ⟨v0, hv0⟩ := Finsupp.support_nonempty_iff.mpr hd0
  rw [Finsupp.prod]
  refine above_mono ?_ (above_prod d.support (fun v => d v * (levelWeight p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => above_pow (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv0)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) hv0)
  rw [weight_eq_sum] at hdw
  simp only [mul_add, Finset.sum_add_distrib]
  omega

end Above

section Witt
variable [Fact p.Prime]

private lemma truncate_eq {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)

private lemma coeff_of_truncate {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this

private lemma sub_coeff_of_zero {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply coeff_of_truncate
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    truncate_eq fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]

omit [Fact p.Prime] in
private lemma uni_coeff {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (uni p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [uni, WittVector.coeff_mk, show j ≤ m by omega]

private lemma coeff_zero_eval {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl

end Witt

section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

omit [Fact p.Prime] in
private lemma constantCoeff_of_above {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : O S fun _ : ι => m + 1} (h : Above p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega

private lemma above_add_coeff (LL : LinearLaws) {κ : Type} (s : ℕ)
    (a b : WittVector p (O Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, Above p m (levelWeight p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, Above p m (levelWeight p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    Above p m (levelWeight p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := LL p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* O Ω fun _ : Fin 2 => m + 1)
      ((0 : Pt p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * uni p (fun _ : Fin 2 => m + 1) Ω k) =
      uni p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : Above p m (levelWeight p m j + 1)
      ((eval₂ (WittVector.map C) (uni p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : Pt p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        lin p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : Above p m (levelWeight p m j + 1)
      ((uni p (fun _ : Fin 2 => m + 1) Ω 0 + uni p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : Pt p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [lin]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : Var (fun _ : Fin 2 => m + 1) → O Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, Above p m (levelWeight p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := above_eval₂ C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (O Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (uni p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply truncate_eq
    intro i hi
    rw [WittVector.map_coeff, uni_coeff k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((uni p (fun _ : Fin 2 => m + 1) Ω 0 +
      uni p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply coeff_of_truncate
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring

omit [CharP Ω p] in
private lemma constantCoeff_eval {ι κ : Type} (x : Pt p ι Ω)
    (x' : Pt p ι (O Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [coeff_zero_eval, coeff_zero_eval, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]

omit [CharP Ω p] in
private lemma constantCoeff_of_linear {ι κ : Type} [Fintype κ] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (O Ω fun _ : κ => m + 1)} (h : Linear p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : Above p m (levelWeight p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - lin p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := constantCoeff_of_above (by omega) h0
  have e1 := constantCoeff_of_above (levelWeight_pos (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (above_lin (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0

private lemma exists_inverse {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun hv i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this

end Newton

section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

private lemma newton_base (LL : LinearLaws) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, Eqn (m + 1) (eval x (ρ i)) 0)
    (hJ : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : Pt p ι (O Ω fun _ : κ => m + 1), Linear p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      Above p m (levelWeight p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := LL p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : Above p m (levelWeight p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        lin p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hlin : lin p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [lin]
    refine (aeval_X _ _).trans ?_
    simp [hJ i hi, zero_pow hp0]
  rw [hlin, sub_zero, sub_coeff_of_zero] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]

private lemma newton_step (LL : LinearLaws) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (hMT : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : Pt p ι (O Ω fun _ : κ => m + 1)) (hx' : Linear p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      Above p m (levelWeight p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : Pt p ι (O Ω fun _ : κ => m + 1), Linear p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      Above p m (levelWeight p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (O Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with hEdef
  have hE' : ∀ i ∉ T, ∀ j ≤ m, Above p m (levelWeight p m j + s) ((E i).coeff j) := hE
  set c : Var (fun _ : ι => m + 1) → O Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have hcA : ∀ v, Above p m (levelWeight p m v.1.2 + s) (c v) := by
    intro v
    have hv : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact above_zero _
    · exact above_neg (hE' _ h _ (by omega))
  have hcA' : ∀ k j (hj1 : j < m + 1), Above p m (levelWeight p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => hcA _
  set σ : (O (O Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* O Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have hσA : ∀ {w : ℕ} (_ : 0 < w) {P : O (O Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      Above p m w P → Above p m (w + s) (σ P) :=
    fun hw _ hP => above_eval₂ (RingHom.id _) c s hcA hw hP
  have hσC : ∀ y : WittVector p (O Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have hσlin : ∀ (K : ι → ι → O Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (lin p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [lin]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → O Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set ρR : ι → MvPolynomial ι (WittVector p (O Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with hρR
  obtain ⟨h3, hY⟩ := LL p m (O Ω fun _ : κ => m + 1) ι ι x' J'
  set x3 : Pt p ι (O (O Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      uni p (fun _ : ι => m + 1) (O Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → O Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (ρR i))).coeff 0 * J' l k with hG
  have hY' : Linear p m (fun i => eval x' (ρR i)) G
      (fun i => eval₂ (WittVector.map C) x3 (ρR i)) := hY x3 h3 ι ρR
  have hx0 := constantCoeff_of_linear hx'
  refine ⟨fun l => WittVector.map σ (x3 l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        Above p m (levelWeight p m j + s) ((WittVector.map σ (x3 l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : Above p m (levelWeight p m j + 1)
          ((x3 l - WittVector.map C (x' l)).coeff j - lin p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (x3 l) - x' l).coeff j =
          σ ((x3 l - WittVector.map C (x' l)).coeff j - lin p m J' (X ⟨(l, j), hj1⟩)) +
            σ (lin p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, hσC]
      rw [e1, hσlin]
      refine above_add (above_mono (by omega) (hσA (by omega) h)) ?_
      exact above_sum _ _ fun k _ => above_mul_left _ (hcA' _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have hj1' : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change Above p m (levelWeight p m j + 1)
      ((WittVector.map σ (x3 l) - WittVector.map C (x l)).coeff j -
        lin p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, Above p m (levelWeight p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : Above p m (levelWeight p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - lin p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : Above p m (levelWeight p m j) (lin p m J (X ⟨(l, j), hj2⟩)) := above_lin J _
      simpa using above_add (above_mono (by omega) h) h'
    have hsum := above_add_coeff LL 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (x3 l) - x' l) ha (fun j hj => above_mono (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (x3 l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (x3 l) - x' l) := by ring
    have h : Above p m (levelWeight p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - lin p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have e3 : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (x3 l) - x' l)).coeff j -
        lin p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (x3 l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (x3 l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - lin p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (x3 l) - x' l).coeff j := by ring
    rw [e3]
    exact above_add (above_add (by simpa using hsum) h) (above_mono (by omega) (hδ l j hj))
  ·
    intro i hi
    have hring : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* O Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have hval : eval₂ (WittVector.map C) (fun l => WittVector.map σ (x3 l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) x3 (ρR i)) := by
      rw [eval₂_comp_left, hρR]
      simp only
      rw [eval₂_map, hring]
      rfl
    set Y := eval₂ (WittVector.map C) x3 (ρR i) with hYdef
    have hEi : eval x' (ρR i) = E i := by simp only [hρR, hEdef]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (ρR i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [hρR]
        rw [pderiv_map]
        exact constantCoeff_eval x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, hMT _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), Above p m (levelWeight p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : Above p m (levelWeight p m j + 1)
          ((Y - WittVector.map C (eval x' (ρR i))).coeff j - lin p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [hEi] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - lin p m G (X ⟨(i, j), hj1⟩)) +
            σ (lin p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, hσC]
      have hGs : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have hfirst : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases hkT : k ∈ T
          · simp [hkT, hc]
          · simp [hkT, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have hsecond : Above p m (levelWeight p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine above_sum _ _ fun k _ => ?_
        have hn : Above p m 1 (G i k - C (constantCoeff (G i k))) := above_one (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have hpow : Above p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact above_mul_left _ hn
        exact above_mono (by omega) (above_mul hpow (hcA' k j hj1))
      have e3 : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← hfirst, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hGs, add_mul]
      rw [e1, hσlin, e3]
      have hQ := above_mono
        (show levelWeight p m j + (s + 1) ≤ levelWeight p m j + 1 + s by omega) (hσA (by omega) h)
      convert above_add hQ hsecond using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have hdA : ∀ j ≤ m, Above p m (levelWeight p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := above_sub (above_mono (by omega) (hd j (by omega))) (hE' i hi j hj)
      simpa using this
    have hcar := above_add_coeff LL s (E i) (WittVector.map σ Y - E i) (hE' i hi) hdA j hj
    rw [hval]
    have e5 : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [e5]
    convert above_add (above_mono (by omega) hcar) (hd j hj1) using 1
    ring

end Step

theorem etaleDeformationOf_holds : EtaleDeformationOf := by
  intro LL p _ m t Ω ι κ _ _ _ _ T ρ x J hz hEt hJ
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, coeff_zero_eval, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, hMT, hM⟩ := exists_inverse T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v hvT hv => hEt.2 v hvT fun i hi => by simpa only [hD] using hv i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : Pt p ι (O Ω fun _ : κ => m + 1), Linear p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, Above p m (levelWeight p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact newton_base LL T ρ x J hz hJ
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact newton_step LL T ρ x J M hMT hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => above_mono (by omega) (h2 i hi j hj)⟩

end AbcNumberFields.V.Four
