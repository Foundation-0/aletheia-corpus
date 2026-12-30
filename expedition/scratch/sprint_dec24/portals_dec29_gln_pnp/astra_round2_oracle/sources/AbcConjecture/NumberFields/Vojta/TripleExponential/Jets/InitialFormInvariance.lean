module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcFoundations.WittJets.WittPolynomials
open AbcNumberFields.SharpDiscriminant.Rat (Jet)


variable {p : ℕ} {m : ℕ}

private lemma levelWeight_pos [Fact p.Prime] {σ : Type} (v : Var fun _ : σ => m + 1) :
    0 < levelWeight p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)

private lemma above_mono {σ S : Type} [CommRing S] {a b : ℕ} {P : O S fun _ : σ => m + 1}
    (h : Above p m a P) (hb : b ≤ a) : Above p m b P :=
  fun d hd => hb.trans (h d hd)

private lemma above_add {σ S : Type} [CommRing S] {a : ℕ} {P R : O S fun _ : σ => m + 1}
    (hP : Above p m a P) (hR : Above p m a R) : Above p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]

private lemma above_sum {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → O S fun _ : σ => m + 1) (h : ∀ i ∈ s, Above p m a (P i)) :
    Above p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact above_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma above_mul {σ S : Type} [CommRing S] {a b : ℕ} {P R : O S fun _ : σ => m + 1}
    (hP : Above p m a P) (hR : Above p m b R) : Above p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)

private lemma above_monomial {σ S : Type} [CommRing S] (d : Mon fun _ : σ => m + 1) (r : S) :
    Above p m (Finsupp.weight (fun v => levelWeight p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]

private lemma part_eq_zero {σ S : Type} [CommRing S] {w : ℕ} {P : O S fun _ : σ => m + 1}
    (h : Above p m (w + 1) P) : part p m w P = 0 := by
  ext d
  simp only [part, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp

private lemma above_one_of_constantCoeff [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : O S fun _ : σ => m + 1} (h : constantCoeff P = 0) : Above p m 1 P := by
  classical
  intro d hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 hd0
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 hv
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • levelWeight p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hv (levelWeight_pos v).ne')

private lemma constantCoeff_of_above {σ S : Type} [CommRing S] {P : O S fun _ : σ => m + 1}
    (h : Above p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this

private lemma above_rename {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (Var fun _ : σ => m + 1) → Var fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : O S fun _ : σ => m + 1} (h : Above p m a P) : Above p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine above_sum _ _ fun d hd => ?_
  rw [rename_monomial]
  refine above_mono (above_monomial _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]

private lemma lin_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : Var fun _ : ι => m + 1) :
    lin p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : Var fun _ : κ => m + 1) :=
  aeval_X _ _

private lemma lin_C {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    lin p m J (C a : O S fun _ : ι => m + 1) = C a := by
  unfold lin
  rw [aeval_C, algebraMap_eq]

private lemma lin_C_mul_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : Var fun _ : ι => m + 1) :
    lin p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : Var fun _ : κ => m + 1)) := by
  rw [map_mul, lin_C, lin_X, Finset.mul_sum]
  rfl

private lemma lin_map {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : O S fun _ : ι => m + 1) :
    (lin p m A P).map f = lin p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [lin_C, MvPolynomial.map_C, MvPolynomial.map_C, lin_C]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (lin_X A v)).trans ?_).trans
      (congrArg (lin p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [lin_X, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))

private lemma lin_lin [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : O S fun _ : ι => m + 1) :
    lin p m B (lin p m A P) = lin p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, lin_X, lin_X, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    lin_C_mul_X B _ (⟨(k, v.1.2), v.2⟩ : Var fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private def rightVar {σ τ : Type} (v : Var fun _ : τ => m + 1) : Var fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩

private def cols {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c

private lemma linear_add [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (LL : LinearLaws) {x : Pt p ι S} {A B : ι → κ → S}
    {y y' : Pt p ι (O S fun _ : κ => m + 1)} (hy : Linear p m x A y) (hy' : Linear p m 0 B y') :
    Linear p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : Linear p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : lin p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : Var fun _ : ι ⊕ ι => m + 1)) =
          lin p m A (X (⟨(l, j), h⟩ : Var fun _ : ι => m + 1)) :=
        (lin_X _ _).trans (lin_X A ⟨(l, j), h⟩).symm
      change Above _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : lin p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : Var fun _ : ι ⊕ ι => m + 1)) =
          lin p m B (X (⟨(l, j), h⟩ : Var fun _ : ι => m + 1)) :=
        (lin_X _ _).trans (lin_X B ⟨(l, j), h⟩).symm
      change Above _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (LL p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp

private lemma linear_const [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (LL : LinearLaws) (x : Pt p ι S) :
    Linear p m x (fun _ _ => (0 : S)) (Pt.map C x : Pt p ι (O S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (LL p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [Pt.map]

private lemma linear_uni [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (LL : LinearLaws) :
    Linear p m (0 : Pt p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => uni p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (LL p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]

private def rightMap (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (O Ω fun _ : κ => m + 1) →ₐ[K] O Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (rightVar (σ := ι) (m := m))).restrictScalars K

private lemma linear_rename [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (O Ω fun _ : κ => m + 1)}
    (h : Linear p m x J x') :
    Linear p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (Pt.map ((rightMap (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (O Ω fun _ : κ => m + 1) →+* O Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (rightMap (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have hφX : ∀ w : Var fun _ : κ => m + 1, φ (X w) = X (rightVar w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (O Ω fun _ : κ => m + 1) →+* O Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (O Ω fun _ : κ => m + 1) →+* O Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : lin p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (lin p m J (X v)) := by
    refine (lin_X _ _).trans (Eq.trans ?_ (congrArg φ (lin_X J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : Var fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (hφX _))).symm
  change Above p m _ ((WittVector.map (φ : (O Ω fun _ : κ => m + 1) →+* O Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    lin p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact above_rename (rightVar (σ := ι)) (fun _ => rfl) (h v)

private lemma constantCoeff_ev [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω} {x' : Pt p ι (O Ω fun _ : κ => m + 1)}
    (h : Linear p m x J x') (g : Jet K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (O Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (O Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have hφC : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (map_ev φ x' g).trans
    (congrArg (fun e : Jet K (m + 1) ι →ₐ[K] Ω => e g) (ev_congr fun l => ?_))
  have hz : ∀ v : Var fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := constantCoeff_of_above (above_mono (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [lin_X, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφC _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [Pt.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩

private lemma ev_uni_comp {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : Jet K (m + 1) ι) :
    ev K _ (fun l => uni p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : Var fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : Var fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, ev_X]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : Var fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : Var fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm

private lemma ev_map_C [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (g : Jet K (m + 1) ι) :
    ev K _ (Pt.map (C : Ω →+* O Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (map_ev (IsScalarTower.toAlgHom K Ω (O Ω fun _ : σ => m + 1)) x g).symm

private lemma coeff_shift [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (Q : Jet K (m + 1) ι) (I : Mon fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : Mon fun _ : ι => m + 1,
      ev K _ (uni p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (ev_uni_comp (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [taylor _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [ev_map_C, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [D_apply, MvPolynomial.notMem_support_iff.1 h, map_zero]

private lemma above_ev_left {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : Mon fun _ : ι => m + 1) :
    Above p m (Finsupp.weight (fun v => levelWeight p m v.1.2) I)
      (ev K _ (fun l => uni p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [ev_uni_comp, MvPolynomial.map_monomial, map_one]
  exact above_rename (p := p) (S := Ω)
    (fun v : Var fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : Var fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (above_monomial (p := p) I (1 : Ω))

private lemma lin_cols_eq [Fact p.Prime] (LL : LinearLaws) (IF : InitialForm) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : Jet K (m + 1) ι) (x : Pt p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : Above p m w (shift p m x Q)) (hS : Slides p m K x J) :
    lin p m (cols J) (part p m w (shift p m x Q)) =
      lin p m (cols (0 : ι → κ → Ω)) (part p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', hlin, hsl⟩ := hS (w + 1)
  let η : Pt p ι (O Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => uni p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (rightMap (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : Pt p ι (O Ω fun _ : ι ⊕ κ => m + 1) :=
    Pt.map (φ : (O Ω fun _ : κ => m + 1) →+* O Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := linear_uni (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) LL
  have h1 : Linear p m x (cols J) (xs + η) := by
    have hJ : cols J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [cols]
    rw [hJ]
    exact linear_add LL (linear_rename K hlin) hη
  have h0 : Linear p m x (cols 0) (Pt.map C x + η) := by
    have hJ : cols (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [cols]
    rw [hJ]
    exact linear_add LL (linear_const (κ := ι ⊕ κ) LL x) hη
  rw [← (IF p m K Ω ι (ι ⊕ κ) Q x (cols J) (xs + η) w hA h1).2,
    ← (IF p m K Ω ι (ι ⊕ κ) Q x (cols 0) (Pt.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : O Ω fun _ : ι ⊕ κ => m + 1,
      part p m w a - part p m w b = part p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine part_eq_zero ?_
  rw [taylor xs η Q (Finset.Subset.refl _), taylor (Pt.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine above_sum _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := above_ev_left (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : Jet K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) := fun g => (map_ev φ x' g).symm
  rw [hxs, ev_map_C]
  by_cases hI : Finsupp.weight (fun v => levelWeight p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← coeff_shift]
      by_contra hne
      have := hA I (MvPolynomial.mem_support_iff.2 hne)
      omega
    rw [hc, map_zero, sub_zero]
    exact above_mono (above_mul (above_rename (rightVar (σ := ι)) (fun _ => rfl) (hsl _ hc)) hM)
      (by omega)
  · have h1' : Above p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine above_one_of_constantCoeff ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, constantCoeff_ev hlin, sub_self]
    exact above_mono (above_mul h1' hM) (by omega)

public theorem invarianceOf_holds : InvarianceOf := by
  intro LL IF p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := lin_cols_eq LL IF Q x J w hA hS
  set P := part p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      lin p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
          (P.map (algebraMap Ω Ω')) =
        lin p m (Sum.elim ν b) ((lin p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [lin_map, lin_lin]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (cols J l c) * Sum.elim ν b c a := by
    funext l a
    simp [cols, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (cols (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [cols, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc lin p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = lin p m (Sum.elim ν b) ((lin p m (cols J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = lin p m (Sum.elim ν b) ((lin p m (cols 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = lin p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]

end AbcNumberFields.V.Four
