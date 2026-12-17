/- Reading edition
Combines the weighted perturbation chain rule and initial form formula to establish
translation invariance of shifted Witt polynomials along directions preserving relations.
-/

import P.Vojta.W.WeightedWittAuxiliaryPolynomialHypotheses

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

variable {p : ℕ} {m : ℕ}

private lemma perturbationWeight_pos [Fact p.Prime] {σ : Type} (v : CoordIndex fun _ : σ => m + 1) :
    0 < wittLevelWeight p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)

private lemma rational_pair_above_mono {σ S : Type} [CommRing S] {a b : ℕ} {P : CoordPolynomial S fun _ : σ => m + 1}
    (h : RationalPairAbove p m a P) (hb : b ≤ a) : RationalPairAbove p m b P :=
  fun d hd => hb.trans (h d hd)

private lemma rational_pair_above_add2 {σ S : Type} [CommRing S] {a : ℕ} {P R : CoordPolynomial S fun _ : σ => m + 1}
    (hP : RationalPairAbove p m a P) (hR : RationalPairAbove p m a R) : RationalPairAbove p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]

private lemma rational_pair_above_sum2 {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → CoordPolynomial S fun _ : σ => m + 1) (h : ∀ i ∈ s, RationalPairAbove p m a (P i)) :
    RationalPairAbove p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact rational_pair_above_add2 (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma rational_pair_above_mul2 {σ S : Type} [CommRing S] {a b : ℕ} {P R : CoordPolynomial S fun _ : σ => m + 1}
    (hP : RationalPairAbove p m a P) (hR : RationalPairAbove p m b R) : RationalPairAbove p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)

private lemma rational_pair_above_monomial {σ S : Type} [CommRing S] (d : WittMultiIndex fun _ : σ => m + 1) (r : S) :
    RationalPairAbove p m (Finsupp.weight (fun v => wittLevelWeight p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]

private lemma coordinateSubmodule_eq_zero_of_above_succ {σ S : Type} [CommRing S] {w : ℕ} {P : CoordPolynomial S fun _ : σ => m + 1}
    (h : RationalPairAbove p m (w + 1) P) : coordinateSubmodule p m w P = 0 := by
  ext d
  simp only [coordinateSubmodule, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp

private lemma rational_pair_above_one_of_constantCoeff [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : CoordPolynomial S fun _ : σ => m + 1} (h : constantCoeff P = 0) : RationalPairAbove p m 1 P := by
  classical
  intro d hd
  have hDNeZero : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, hCoordNe⟩ := Finsupp.ne_iff.1 hDNeZero
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 hCoordNe
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • wittLevelWeight p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hCoordNe (perturbationWeight_pos v).ne')

private lemma constantCoeff_eq_zero_of_above_one {σ S : Type} [CommRing S] {P : CoordPolynomial S fun _ : σ => m + 1}
    (h : RationalPairAbove p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this

private lemma rational_pair_above_rename {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (CoordIndex fun _ : σ => m + 1) → CoordIndex fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : CoordPolynomial S fun _ : σ => m + 1} (h : RationalPairAbove p m a P) : RationalPairAbove p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine rational_pair_above_sum2 _ _ fun d hd => ?_
  rw [rename_monomial]
  refine rational_pair_above_mono (rational_pair_above_monomial _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]

private lemma ratio_scalar_descends_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : CoordIndex fun _ : ι => m + 1) :
    ratio_scalar_descends p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : CoordIndex fun _ : κ => m + 1) :=
  aeval_X _ _

private lemma ratio_scalar_descends_C {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    ratio_scalar_descends p m J (C a : CoordPolynomial S fun _ : ι => m + 1) = C a := by
  unfold ratio_scalar_descends
  rw [aeval_C, algebraMap_eq]

private lemma ratio_scalar_descends_C_mul_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : CoordIndex fun _ : ι => m + 1) :
    ratio_scalar_descends p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : CoordIndex fun _ : κ => m + 1)) := by
  rw [map_mul, ratio_scalar_descends_C, ratio_scalar_descends_X, Finset.mul_sum]
  rfl

private lemma ratio_scalar_descends_map {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : CoordPolynomial S fun _ : ι => m + 1) :
    (ratio_scalar_descends p m A P).map f = ratio_scalar_descends p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [ratio_scalar_descends_C, MvPolynomial.map_C, MvPolynomial.map_C, ratio_scalar_descends_C]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (ratio_scalar_descends_X A v)).trans ?_).trans
      (congrArg (ratio_scalar_descends p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [ratio_scalar_descends_X, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))

private lemma ratio_scalar_descends_comp [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : CoordPolynomial S fun _ : ι => m + 1) :
    ratio_scalar_descends p m B (ratio_scalar_descends p m A P) = ratio_scalar_descends p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, ratio_scalar_descends_X, ratio_scalar_descends_X, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    ratio_scalar_descends_C_mul_X B _ (⟨(k, v.1.2), v.2⟩ : CoordIndex fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private def inrWittCoord {σ τ : Type} (v : CoordIndex fun _ : τ => m + 1) : CoordIndex fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩

private def augmentIdentity2 {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c

private lemma weighted_perturbation_add [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (hSmallSupp : WeightedLinearPartCalculus) {x : CoordinateFamily p ι S} {A B : ι → κ → S}
    {y y' : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)} (hy : HasWeightedLinearPart p m x A y)
        (hy' : HasWeightedLinearPart p m 0 B y') :
    HasWeightedLinearPart p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : HasWeightedLinearPart p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : ratio_scalar_descends p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : CoordIndex fun _ : ι ⊕ ι => m + 1)) =
          ratio_scalar_descends p m A (X (⟨(l, j), h⟩ : CoordIndex fun _ : ι => m + 1)) :=
        (ratio_scalar_descends_X _ _).trans (ratio_scalar_descends_X A ⟨(l, j), h⟩).symm
      change RationalPairAbove _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : ratio_scalar_descends p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : CoordIndex fun _ : ι ⊕ ι => m + 1)) =
          ratio_scalar_descends p m B (X (⟨(l, j), h⟩ : CoordIndex fun _ : ι => m + 1)) :=
        (ratio_scalar_descends_X _ _).trans (ratio_scalar_descends_X B ⟨(l, j), h⟩).symm
      change RationalPairAbove _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (hSmallSupp p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp

private lemma weighted_perturbation_zero [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (hSmallSupp : WeightedLinearPartCalculus) (x : CoordinateFamily p ι S) :
    HasWeightedLinearPart p m x (fun _ _ => (0 : S)) (CoordinateFamily.map C x : CoordinateFamily p ι
        (CoordPolynomial S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (hSmallSupp p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [CoordinateFamily.map]

private lemma weighted_perturbation_identity [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (hSmallSupp : WeightedLinearPartCalculus) :
    HasWeightedLinearPart p m (0 : CoordinateFamily p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => wittVariables p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (hSmallSupp p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]

private def renameRightAlgHom (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (CoordPolynomial Ω fun _ : κ => m + 1) →ₐ[K] CoordPolynomial Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (inrWittCoord (σ := ι) (m := m))).restrictScalars K

private lemma weighted_perturbation_extend_left [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : CoordinateFamily p ι Ω} {J : ι → κ → Ω}
    {x' : CoordinateFamily p ι (CoordPolynomial Ω fun _ : κ => m + 1)}
    (h : HasWeightedLinearPart p m x J x') :
    HasWeightedLinearPart p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (CoordinateFamily.map ((renameRightAlgHom (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (CoordPolynomial Ω fun _ : κ => m + 1) →+* CoordPolynomial Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (renameRightAlgHom (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have hPhiX : ∀ w : CoordIndex fun _ : κ => m + 1, φ (X w) = X (inrWittCoord w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (CoordPolynomial Ω fun _ : κ => m + 1) →+* CoordPolynomial Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (CoordPolynomial Ω fun _ : κ => m + 1) →+* CoordPolynomial Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : ratio_scalar_descends p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (ratio_scalar_descends p m J (X v)) := by
    refine (ratio_scalar_descends_X _ _).trans (Eq.trans ?_ (congrArg φ (ratio_scalar_descends_X J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : CoordIndex fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (hPhiX _))).symm
  change RationalPairAbove p m _ ((WittVector.map (φ : (CoordPolynomial Ω fun _ : κ =>
      m + 1) →+* CoordPolynomial Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    ratio_scalar_descends p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact rational_pair_above_rename (inrWittCoord (σ := ι)) (fun _ => rfl) (h v)

private lemma constantCoeff_ev_perturbation [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : CoordinateFamily p ι Ω} {J : ι → κ → Ω} {x' : CoordinateFamily p ι (CoordPolynomial Ω fun _ : κ => m + 1)}
    (h : HasWeightedLinearPart p m x J x') (g : WittCoordinatePolynomial K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (CoordPolynomial Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (CoordPolynomial Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have hPhiC : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (ev_map_eq φ x' g).trans
    (congrArg (fun e : WittCoordinatePolynomial K (m + 1) ι →ₐ[K] Ω => e g) (ev_eq_of_truncate_eq fun l => ?_))
  have hz : ∀ v : CoordIndex fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := constantCoeff_eq_zero_of_above_one (rational_pair_above_mono (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [ratio_scalar_descends_X, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hPhiC _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [CoordinateFamily.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩

private lemma ev_wittVariables_rename {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : WittCoordinatePolynomial K (m + 1) ι) :
    ev K _ (fun l => wittVariables p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : CoordIndex fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : CoordIndex fun _ : τ => m + 1))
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
    exact ((congrArg (rename fun v : CoordIndex fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : CoordIndex fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm

private lemma ev_map_C [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : CoordinateFamily p ι Ω) (g : WittCoordinatePolynomial K (m + 1) ι) :
    ev K _ (CoordinateFamily.map (C : Ω →+* CoordPolynomial Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (ev_map_eq (IsScalarTower.toAlgHom K Ω (CoordPolynomial Ω fun _ : σ => m + 1)) x g).symm

private lemma coeff_shift_eq_ev_derivative [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : CoordinateFamily p ι Ω) (Q : WittCoordinatePolynomial K (m + 1) ι) (I : WittMultiIndex fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : WittMultiIndex fun _ : ι => m + 1,
      ev K _ (wittVariables p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (ev_wittVariables_rename (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [ev_add_taylor _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [ev_map_C, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [diff_eq_coeff_addition_pullback, MvPolynomial.notMem_support_iff.1 h, map_zero]

private lemma rational_pair_above_monomial_weight {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : WittMultiIndex fun _ : ι => m + 1) :
    RationalPairAbove p m (Finsupp.weight (fun v => wittLevelWeight p m v.1.2) I)
      (ev K _ (fun l => wittVariables p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [ev_wittVariables_rename, MvPolynomial.map_monomial, map_one]
  exact rational_pair_above_rename (p := p) (S := Ω)
    (fun v : CoordIndex fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : CoordIndex fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (rational_pair_above_monomial (p := p) I (1 : Ω))

private lemma ratio_scalar_descends_augment_zero [Fact p.Prime] (hSmallSupp : WeightedLinearPartCalculus)
    (hLiftExt : LeadingComponentPullback) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : WittCoordinatePolynomial K (m + 1) ι) (x : CoordinateFamily p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : RationalPairAbove p m w (shift p m x Q)) (hS : HasWeightedApproximation p m K x J) :
    ratio_scalar_descends p m (augmentIdentity2 J) (coordinateSubmodule p m w (shift p m x Q)) =
      ratio_scalar_descends p m (augmentIdentity2 (0 : ι → κ → Ω)) (coordinateSubmodule p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', hLiftCondition, hLiftEstimate⟩ := hS (w + 1)
  let η : CoordinateFamily p ι (CoordPolynomial Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => wittVariables p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (renameRightAlgHom (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : CoordinateFamily p ι (CoordPolynomial Ω fun _ : ι ⊕ κ => m + 1) :=
    CoordinateFamily.map (φ : (CoordPolynomial Ω fun _ : κ => m + 1) →+* CoordPolynomial Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := weighted_perturbation_identity (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) hSmallSupp
  have h1 : HasWeightedLinearPart p m x (augmentIdentity2 J) (xs + η) := by
    have hIndexJ : augmentIdentity2 J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [augmentIdentity2]
    rw [hIndexJ]
    exact weighted_perturbation_add hSmallSupp (weighted_perturbation_extend_left K hLiftCondition) hη
  have h0 : HasWeightedLinearPart p m x (augmentIdentity2 0) (CoordinateFamily.map C x + η) := by
    have hIndexJ : augmentIdentity2 (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [augmentIdentity2]
    rw [hIndexJ]
    exact weighted_perturbation_add hSmallSupp (weighted_perturbation_zero (κ := ι ⊕ κ) hSmallSupp x) hη
  rw [← (hLiftExt p m K Ω ι (ι ⊕ κ) Q x (augmentIdentity2 J) (xs + η) w hA h1).2,
    ← (hLiftExt p m K Ω ι (ι ⊕ κ) Q x (augmentIdentity2 0) (CoordinateFamily.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : CoordPolynomial Ω fun _ : ι ⊕ κ => m + 1,
      coordinateSubmodule p m w a - coordinateSubmodule p m w b = coordinateSubmodule p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine coordinateSubmodule_eq_zero_of_above_succ ?_
  rw [ev_add_taylor xs η Q (Finset.Subset.refl _), ev_add_taylor (CoordinateFamily.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine rational_pair_above_sum2 _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := rational_pair_above_monomial_weight (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : WittCoordinatePolynomial K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) := fun g => (ev_map_eq φ x' g).symm
  rw [hxs, ev_map_C]
  by_cases hI : Finsupp.weight (fun v => wittLevelWeight p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← coeff_shift_eq_ev_derivative]
      by_contra hNonzero
      have := hA I (MvPolynomial.mem_support_iff.2 hNonzero)
      omega
    rw [hc, map_zero, sub_zero]
    exact rational_pair_above_mono (rational_pair_above_mul2 (rational_pair_above_rename (inrWittCoord (σ :=
        ι)) (fun _ => rfl) (hLiftEstimate _ hc)) hM)
      (by omega)
  · have hEvalDiff : RationalPairAbove p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine rational_pair_above_one_of_constantCoeff ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, constantCoeff_ev_perturbation hLiftCondition, sub_self]
    exact rational_pair_above_mono (rational_pair_above_mul2 hEvalDiff hM) (by omega)

theorem translation_invariance_from_perturbations2 : TranslationInvarianceFromPullback := by
  intro hSmallSupp hLiftExt p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := ratio_scalar_descends_augment_zero hSmallSupp hLiftExt Q x J w hA hS
  set P := coordinateSubmodule p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      ratio_scalar_descends p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        ratio_scalar_descends p m (Sum.elim ν b) ((ratio_scalar_descends p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [ratio_scalar_descends_map, ratio_scalar_descends_comp]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (augmentIdentity2 J l c) * Sum.elim ν b c a := by
    funext l a
    simp [augmentIdentity2, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (augmentIdentity2 (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [augmentIdentity2, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc ratio_scalar_descends p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = ratio_scalar_descends p m (Sum.elim ν b) ((ratio_scalar_descends p m (augmentIdentity2 J) P).map
          (algebraMap Ω Ω')) := by rw [e1, key]
    _ = ratio_scalar_descends p m (Sum.elim ν b) ((ratio_scalar_descends p m (augmentIdentity2 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = ratio_scalar_descends p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]

end ArithmeticCore.V.FourPointHypotheses
