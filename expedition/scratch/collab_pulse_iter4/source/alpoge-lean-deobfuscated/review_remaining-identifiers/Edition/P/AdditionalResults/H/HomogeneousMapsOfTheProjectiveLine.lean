/- Reading edition
Studies pairs of binary forms without common projective zeros, relating them to
dehomogenized coprime polynomials, proving the induced action is nonvanishing and
homogeneous, bounding fibre sizes by the degree, and composing and iterating such maps.
-/

import P.AdditionalResults.D.DynamicalUniformBoundednessFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation
namespace M
open Polynomial TwoEmbeddingInterpolation.Resultant3
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

def mono (de k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (de - k)

@[simp] theorem mono_zero (de k : ℕ) : mono de k 0 = k := by simp [mono]
@[simp] theorem mono_one (de k : ℕ) : mono de k 1 = de - k := by simp [mono]

theorem homogeneous_eq_sum_mono {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    F = ∑ k : Fin (de + 1), MvPolynomial.monomial (mono de k) (F.coeff (mono de k)) := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m 0 + m 1 = de
  · have hk : m 0 < de + 1 := by omega
    rw [Finset.sum_eq_single ⟨m 0, hk⟩]
    · have : mono de (m 0) = m := by
        ext i; fin_cases i <;> simp <;> omega
      simp [this]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext (by simpa using congrArg (fun d => d 0) h))
    · simp
  · rw [hF.coeff_eq_zero]
    · symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro h
      apply hm
      subst h
      have := b.isLt
      simp
      omega
    · rw [Finsupp.degree_eq_sum]; simpa [Fin.sum_univ_two] using hm

theorem eval₂_eq {L : Type*} [CommSemiring L] (φ : K →+* L) (v : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ v F =
      ∑ k : Fin (de + 1), φ (F.coeff (mono de k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  conv_lhs => rw [homogeneous_eq_sum_mono hF]
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [Fin.prod_univ_two]

theorem eval_homogeneous_eq_sum (v : Fin 2 → K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval v F =
      ∑ k : Fin (de + 1), F.coeff (mono de k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) :=
  eval₂_eq (RingHom.id K) v hF

theorem eval₂_smul {L : Type*} [CommSemiring L] (φ : K →+* L) (c : L) (w : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ (c • w) F = c ^ de * MvPolynomial.eval₂ φ w F := by
  rw [eval₂_eq φ _ hF, eval₂_eq φ _ hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) + (de - k) = de := Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)
  have hc : c ^ de = c ^ (k : ℕ) * c ^ (de - k) := by rw [← pow_add, hk]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hc]
  ring

theorem eval2_at_infinity {L : Type*} [CommSemiring L] (φ : K →+* L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ ![1, 0] F = φ (F.coeff (mono de de)) := by
  rw [eval₂_eq φ _ hF, Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have hb' : de - (b : ℕ) ≠ 0 := by
      have := b.isLt
      have : (b : ℕ) ≠ de := fun h => hb (Fin.ext (by simpa using h))
      omega
    simp [zero_pow hb']
  · simp

theorem dehomog_eq_sum {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    dehomogenize3 F = ∑ k : Fin (de + 1), Polynomial.C (F.coeff (mono de k)) * Polynomial.X ^ (k : ℕ) := by
  rw [dehomogenize3, MvPolynomial.aeval_def, eval₂_eq _ _ hF]
  simp [Polynomial.algebraMap_eq]

theorem coeff_dehomog {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) (k : Fin (de + 1)) :
    (dehomogenize3 F).coeff k = F.coeff (mono de k) := by
  rw [dehomog_eq_sum hF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Fin.ext h.symm)
  · simp

theorem coeff_dehomog_top {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (dehomogenize3 F).coeff de = F.coeff (mono de de) := by
  simpa using coeff_dehomog hF (Fin.last de)

theorem natDegree_dehomog_le {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (dehomogenize3 F).natDegree ≤ de := by
  rw [dehomog_eq_sum hF]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

theorem eval2_dehomog {L : Type*} [CommSemiring L] (φ : K →+* L) (t : L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (dehomogenize3 F).eval₂ φ t = MvPolynomial.eval₂ φ ![t, 1] F := by
  rw [dehomog_eq_sum hF, eval₂_eq φ _ hF, Polynomial.eval₂_finsetSum]
  simp

theorem eval_dehomog (t : K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (dehomogenize3 F).eval t = MvPolynomial.eval ![t, 1] F := by
  rw [← Polynomial.eval₂_id, eval2_dehomog (RingHom.id K) t hF]
  rfl

theorem affine_vec_ne_zero (t : K) : (![t, 1] : Fin 2 → K) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp at this

theorem dehomog_isCoprime (f : HomogeneousMap2 K de) : IsCoprime (dehomogenize3 f.F) (dehomogenize3 f.G) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)
    (dehomogenize3 f.F) (dehomogenize3 f.G)).2 fun a => ?_
  rw [Polynomial.aeval_def, Polynomial.aeval_def, eval2_dehomog _ _ f.homogeneousLeft, eval2_dehomog _ _ f.homogeneousRight,
    ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def]
  exact f.hTrivialZero _ (affine_vec_ne_zero a)

theorem top_coeff_ne_zero (f : HomogeneousMap2 K de) :
    f.F.coeff (mono de de) ≠ 0 ∨ f.G.coeff (mono de de) ≠ 0 := by
  have h := f.hTrivialZero ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval2_at_infinity _ f.homogeneousLeft,
    eval2_at_infinity _ f.homogeneousRight] at h
  rcases h with h | h
  · exact Or.inl fun h0 => h (by rw [h0, map_zero])
  · exact Or.inr fun h0 => h (by rw [h0, map_zero])

theorem eval2_ne_zero_of_ne_zero (f : HomogeneousMap2 K de) {E : Type*} [Field E] (φ : K →+* E) (v : Fin 2 → E)
    (hWitness : v ≠ 0) : MvPolynomial.eval₂ φ v f.F ≠ 0 ∨ MvPolynomial.eval₂ φ v f.G ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hv1 : v 1 = 0
  · have hvZeroNe : v 0 ≠ 0 := by
      intro h0; apply hWitness; funext i; fin_cases i <;> simp [h0, hv1]
    have hVEq : v = v 0 • ![1, 0] := by
      funext i; fin_cases i <;> simp [hv1]
    rw [hVEq, eval₂_smul φ _ _ f.homogeneousLeft, eval2_at_infinity φ f.homogeneousLeft] at h1
    rw [hVEq, eval₂_smul φ _ _ f.homogeneousRight, eval2_at_infinity φ f.homogeneousRight] at h2
    have hp : v 0 ^ de ≠ 0 := pow_ne_zero _ hvZeroNe
    rcases top_coeff_ne_zero f with h | h
    · exact h (φ.injective (by simpa [hp] using h1))
    · exact h (φ.injective (by simpa [hp] using h2))
  · have hVEq : v = v 1 • ![v 0 / v 1, 1] := by
      funext i
      fin_cases i
      · simp
        field_simp
      · simp
    rw [hVEq, eval₂_smul φ _ _ f.homogeneousLeft, ← eval2_dehomog φ _ f.homogeneousLeft] at h1
    rw [hVEq, eval₂_smul φ _ _ f.homogeneousRight, ← eval2_dehomog φ _ f.homogeneousRight] at h2
    have hp : v 1 ^ de ≠ 0 := pow_ne_zero _ hv1
    have e1 : (dehomogenize3 f.F).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h1
    have e2 : (dehomogenize3 f.G).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h2
    obtain ⟨a, b, hab⟩ := dehomog_isCoprime f
    have := congrArg (Polynomial.eval₂ φ (v 0 / v 1)) hab
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, e1, e2] at this

theorem map_apply_eq_sum_monomials (f : HomogeneousMap2 K de) (v : Fin 2 → K) (i : Fin 2) :
    f.act2 v i = ∑ k : Fin (de + 1),
      coefficientVector de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  have h0 := eval_homogeneous_eq_sum v f.homogeneousLeft
  have h1 := eval_homogeneous_eq_sum v f.homogeneousRight
  fin_cases i
  · simpa [HomogeneousMap2.act2, coefficientVector, mono] using h0
  · simpa [HomogeneousMap2.act2, coefficientVector, mono] using h1

theorem map_affine_rep (f : HomogeneousMap2 K de) (x : K) :
    f.act2 ![x, 1] = ![(dehomogenize3 f.F).eval x, (dehomogenize3 f.G).eval x] := by
  funext i
  fin_cases i <;> simp [HomogeneousMap2.act2, eval_dehomog x f.homogeneousLeft, eval_dehomog x f.homogeneousRight]

theorem map_smul6 (f : HomogeneousMap2 K de) (c : K) (v : Fin 2 → K) :
    f.act2 (c • v) = c ^ de • f.act2 v := by
  have hs : ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous de →
      MvPolynomial.eval (c • v) P = c ^ de * MvPolynomial.eval v P :=
    fun P hP => eval₂_smul (RingHom.id K) c v hP
  funext i
  fin_cases i <;> simp [HomogeneousMap2.act2, hs _ f.homogeneousLeft, hs _ f.homogeneousRight]

theorem action_ne_zero (f : HomogeneousMap2 K de) (v : Fin 2 → K) (hWitness : v ≠ 0) : f.act2 v ≠ 0 := by
  intro h
  rcases eval2_ne_zero_of_ne_zero f (RingHom.id K) v hWitness with h' | h'
  · exact h' (by simpa [HomogeneousMap2.act2] using congrFun h 0)
  · exact h' (by simpa [HomogeneousMap2.act2] using congrFun h 1)

theorem homogeneous_map_basic_facts : Resultant3.HomogeneousMapProperties := by
  intro K _ de f
  refine ⟨natDegree_dehomog_le f.homogeneousLeft, natDegree_dehomog_le f.homogeneousRight, dehomog_isCoprime f, ?_, ?_, map_apply_eq_sum_monomials f,
    map_affine_rep f, action_ne_zero f, map_smul6 f⟩
  · rw [coeff_dehomog_top f.homogeneousLeft, coeff_dehomog_top f.homogeneousRight]
    exact top_coeff_ne_zero f
  · intro k
    exact ⟨(coeff_dehomog f.homogeneousLeft k).symm, (coeff_dehomog f.homogeneousRight k).symm⟩


theorem action_at_infinity (f : HomogeneousMap2 K de) :
    f.act2 ![1, 0] = ![f.F.coeff (mono de de), f.G.coeff (mono de de)] := by
  have h0 : MvPolynomial.eval ![1, 0] f.F = _ := eval2_at_infinity (RingHom.id K) f.homogeneousLeft
  have h1 : MvPolynomial.eval ![1, 0] f.G = _ := eval2_at_infinity (RingHom.id K) f.homogeneousRight
  funext i
  fin_cases i <;> simp [HomogeneousMap2.act2, h0, h1]

theorem projCoords_cross_eq_zero (w : Fin 2 → K) (y : Option K) (h : projRatio w = y) :
    projCoords y 1 * w 0 - projCoords y 0 * w 1 = 0 := by
  subst h
  unfold projRatio
  split_ifs with h1
  · simp [projCoords, h1]
  · simp [projCoords, h1]

theorem projCoords_ne_zero2 (y : Option K) : projCoords y 0 ≠ 0 ∨ projCoords y 1 ≠ 0 := by
  cases y with
  | none => left; simp [projCoords]
  | some b => right; simp [projCoords]

theorem card_projective_fiber_le_degree (P Q : K[X]) (hde : 1 ≤ de) (hPDeg3 : P.natDegree ≤ de) (hQDeg10 : Q.natDegree ≤ de)
    (hcop : IsCoprime P Q) (htop : P.coeff de ≠ 0 ∨ Q.coeff de ≠ 0) (coefB2 one_le_y : K)
    (hy : coefB2 ≠ 0 ∨ one_le_y ≠ 0) (T : Finset (Option K))
    (hsome : ∀ a : K, some a ∈ T → one_le_y * P.eval a - coefB2 * Q.eval a = 0)
    (hnone : none ∈ T → one_le_y * P.coeff de - coefB2 * Q.coeff de = 0) : T.card ≤ de := by
  let R : K[X] := Polynomial.C one_le_y * P - Polynomial.C coefB2 * Q
  have hRDegLe : R.natDegree ≤ de :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hPDeg3)
      ((Polynomial.natDegree_C_mul_le _ _).trans hQDeg10))
  have hRNeZero : R ≠ 0 := by
    intro h0
    have e : Polynomial.C one_le_y * P = Polynomial.C coefB2 * Q := sub_eq_zero.mp h0
    obtain ⟨a, b, hab⟩ := hcop
    have hc : P.natDegree = 0 ∧ Q.natDegree = 0 := by
      by_cases hy1 : one_le_y = 0
      · have hy0 : coefB2 ≠ 0 := hy.resolve_right (not_not.mpr hy1)
        have hQZero8 : Q = 0 := by
          rw [hy1, map_zero, zero_mul] at e
          exact (mul_eq_zero.mp e.symm).resolve_left (Polynomial.C_ne_zero.mpr hy0)
        rw [hQZero8, mul_zero, add_zero] at hab
        exact ⟨Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right a hab),
          by simp [hQZero8]⟩
      · have hPc : P = Polynomial.C (one_le_y⁻¹ * coefB2) * Q := by
          rw [map_mul, mul_assoc, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy1, map_one, one_mul]
        have h1 : (a * Polynomial.C (one_le_y⁻¹ * coefB2) + b) * Q = 1 := by rw [← hab, hPc]; ring
        have hQ : Q.natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ h1)
        refine ⟨?_, hQ⟩
        rw [hPc]
        exact Nat.le_zero.mp ((Polynomial.natDegree_C_mul_le _ _).trans hQ.le)
    obtain ⟨hc1, hcSecond⟩ := hc
    have hP0 : P.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hQZero8 : Q.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rcases htop with h | h <;> contradiction
  have hsub : ∀ x ∈ T, x = none ∨ ∃ a ∈ R.roots.toFinset, some a = x := by
    intro x hx
    cases x with
    | none => exact Or.inl rfl
    | some a =>
      right
      refine ⟨a, ?_, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hRNeZero, Polynomial.IsRoot.def]
      simpa [R] using hsome a hx
  by_cases hn : none ∈ T
  · have hlt : R.natDegree < de := by
      refine lt_of_le_of_ne hRDegLe fun heq => hRNeZero ?_
      rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, heq]
      simpa [R] using hnone hn
    have hT : T ⊆ insert none (R.roots.toFinset.image some) := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    calc T.card ≤ (insert none (R.roots.toFinset.image some)).card := Finset.card_le_card hT
      _ ≤ (R.roots.toFinset.image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ R.roots.toFinset.card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ R.roots.card + 1 := by gcongr; exact Multiset.toFinset_card_le _
      _ ≤ R.natDegree + 1 := by gcongr; exact Polynomial.card_roots' _
      _ ≤ de := by omega
  · have hT : T ⊆ R.roots.toFinset.image some := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · subst h; exact absurd hx hn
      · exact Finset.mem_image_of_mem _ ha
    calc T.card ≤ (R.roots.toFinset.image some).card := Finset.card_le_card hT
      _ ≤ R.roots.toFinset.card := Finset.card_image_le
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ de := hRDegLe

theorem fibre_card_le_degree : Resultant3.fibreCardLeDegree := by
  intro K _ de f y T hde hT
  refine card_projective_fiber_le_degree (dehomogenize3 f.F) (dehomogenize3 f.G) hde (natDegree_dehomog_le f.homogeneousLeft) (natDegree_dehomog_le f.homogeneousRight)
    (dehomog_isCoprime f) ?_ (projCoords y 0) (projCoords y 1) (projCoords_ne_zero2 y) T ?_ ?_
  · rw [coeff_dehomog_top f.homogeneousLeft, coeff_dehomog_top f.homogeneousRight]
    exact top_coeff_ne_zero f
  · intro a ha
    have h0 : evalProjective f (some a) = y := hT (some a) ha
    have hp : projCoords (some a) = ![a, 1] := rfl
    rw [evalProjective, hp, map_affine_rep] at h0
    have h := projCoords_cross_eq_zero _ y h0
    simpa using h
  · intro hn
    have h0 : evalProjective f none = y := hT none hn
    have hp : projCoords (none : Option K) = ![1, 0] := rfl
    rw [evalProjective, hp, action_at_infinity] at h0
    have h := projCoords_cross_eq_zero _ y h0
    simpa [coeff_dehomog_top f.homogeneousLeft, coeff_dehomog_top f.homogeneousRight] using h

def comp {a b e : ℕ} (f : HomogeneousMap2 K a) (g : HomogeneousMap2 K b) (h : e = b * a) : HomogeneousMap2 K e where
  F := MvPolynomial.bind₁ ![g.F, g.G] f.F
  G := MvPolynomial.bind₁ ![g.F, g.G] f.G
  homogeneousLeft := by
    rw [h]
    exact f.homogeneousLeft.aeval _ fun i => by fin_cases i <;> simp [g.homogeneousLeft, g.homogeneousRight]
  homogeneousRight := by
    rw [h]
    exact f.homogeneousRight.aeval _ fun i => by fin_cases i <;> simp [g.homogeneousLeft, g.homogeneousRight]
  hTrivialZero v hWitness := by
    have hw : (fun i => MvPolynomial.aeval v (![g.F, g.G] i)) =
        ![MvPolynomial.aeval v g.F, MvPolynomial.aeval v g.G] := by
      funext i; fin_cases i <;> rfl
    rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁, hw]
    apply f.hTrivialZero
    intro h0
    rcases g.hTrivialZero v hWitness with h1 | h1
    · exact h1 (by simpa using congrFun h0 0)
    · exact h1 (by simpa using congrFun h0 1)

theorem comp_action {a b e : ℕ} (f : HomogeneousMap2 K a) (g : HomogeneousMap2 K b) (h : e = b * a)
    (v : Fin 2 → K) : (comp f g h).act2 v = f.act2 (g.act2 v) := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) v (![g.F, g.G] i)) = g.act2 v := by
    funext i; fin_cases i <;> rfl
  have key : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.eval v (MvPolynomial.bind₁ ![g.F, g.G] P) = MvPolynomial.eval (g.act2 v) P := by
    intro P
    change MvPolynomial.eval₂Hom (RingHom.id K) v (MvPolynomial.bind₁ ![g.F, g.G] P) =
      MvPolynomial.eval₂Hom (RingHom.id K) (g.act2 v) P
    rw [MvPolynomial.eval₂Hom_bind₁, hw]
  funext i
  fin_cases i
  · exact key f.F
  · exact key f.G

def idMap (e : ℕ) (h : e = 1) : HomogeneousMap2 K e where
  F := MvPolynomial.X 0
  G := MvPolynomial.X 1
  homogeneousLeft := by rw [h]; exact MvPolynomial.isHomogeneous_X K 0
  homogeneousRight := by rw [h]; exact MvPolynomial.isHomogeneous_X K 1
  hTrivialZero v hWitness := by
    by_contra hc
    simp only [not_or, ne_eq, not_not, MvPolynomial.aeval_X] at hc
    apply hWitness
    funext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2

theorem idMap_action (e : ℕ) (h : e = 1) (v : Fin 2 → K) : (idMap (K := K) e h).act2 v = v := by
  funext i
  fin_cases i <;> simp [HomogeneousMap2.act2, idMap]

noncomputable def ultrafilterProd (f : HomogeneousMap2 K de) : (n : ℕ) → HomogeneousMap2 K (de ^ n)
  | 0 => idMap _ (pow_zero de)
  | n + 1 => comp f (ultrafilterProd f n) (pow_succ de n)

theorem iterate_action (f : HomogeneousMap2 K de) (n : ℕ) (v : Fin 2 → K) : (ultrafilterProd f n).act2 v = f.act2^[n] v := by
  induction n with
  | zero => rw [ultrafilterProd]; exact idMap_action _ _ v
  | succ n ih => rw [ultrafilterProd, comp_action, ih, Function.iterate_succ_apply']

theorem exists_homogeneous_map_iterate : Resultant3.HomogeneousMapIterateExists := fun _ _ _ n f => ⟨ultrafilterProd f n, iterate_action f n⟩

theorem exists_base_change : Resultant3.baseChangeExists := by
  intro K L _ _ _ _ s de f
  refine ⟨⟨MvPolynomial.C 1 * f.F.map s, MvPolynomial.C 1 * f.G.map s, ?_, ?_, ?_⟩, 1, one_ne_zero,
    rfl, rfl⟩
  · simpa using f.homogeneousLeft.map s
  · simpa using f.homogeneousRight.map s
  · intro v hWitness
    simp only [map_one, one_mul, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact eval2_ne_zero_of_ne_zero f _ v hWitness

end M
end TwoEmbeddingInterpolation
