import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

open MvPolynomial IsogenyEstimate.G

namespace ShearsAndZeroSets

variable {n : ℕ}

theorem shear_hom (j : Fin n) (c : Fin n → ℕ) (i : Fin n) : (shear j c i).IsHomogeneous 1 := by
  unfold shear
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem shearInv_hom (j : Fin n) (c : Fin n → ℕ) (i : Fin n) :
    (shearInv j c i).IsHomogeneous 1 := by
  unfold shearInv
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).sub (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem mvNorm_X' (i : Fin n) : mvNorm (X i : MvPolynomial (Fin n) ℤ) = 1 := by
  rw [X, PolynomialNormAndLatticeGenerators.mvNorm_monomial]; rfl

theorem C_mul_X_eq (a : ℤ) (i : Fin n) :
    (C a * X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) a := by
  rw [X, C_mul_monomial, mul_one]

theorem shear_norm (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mvNorm (shear j c i) ≤ b + 1 := by
  unfold shear
  split_ifs
  · calc mvNorm (X i + C (c i : ℤ) * X j)
        ≤ mvNorm (X i : MvPolynomial (Fin n) ℤ) + mvNorm (C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) :=
          PolynomialNormAndLatticeGenerators.mvNorm_add_le _ _
      _ ≤ b + 1 := by
          rw [mvNorm_X', C_mul_X_eq, PolynomialNormAndLatticeGenerators.mvNorm_monomial, Int.natAbs_natCast]
          have := hc i; omega
  · rw [mvNorm_X']; omega

theorem shearInv_norm (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mvNorm (shearInv j c i) ≤ b + 1 := by
  unfold shearInv
  split_ifs
  · have e : (X i - C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) = X i + C (-(c i : ℤ)) * X j := by
      rw [C_neg, neg_mul, sub_eq_add_neg]
    rw [e]
    calc mvNorm (X i + C (-(c i : ℤ)) * X j)
        ≤ mvNorm (X i : MvPolynomial (Fin n) ℤ) +
            mvNorm (C (-(c i : ℤ)) * X j : MvPolynomial (Fin n) ℤ) := PolynomialNormAndLatticeGenerators.mvNorm_add_le _ _
      _ ≤ b + 1 := by
          rw [mvNorm_X', C_mul_X_eq, PolynomialNormAndLatticeGenerators.mvNorm_monomial, Int.natAbs_neg, Int.natAbs_natCast]
          have := hc i; omega
  · rw [mvNorm_X']; omega

theorem shear_shearInv (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (shear j c) (bind₁ (shearInv j c) H) = H := by
  have h : (fun i => bind₁ (shear j c) (shearInv j c i)) = X := by
    funext i
    unfold shearInv
    split_ifs with hi
    · simp [shear, hi]
    · simp [shear, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem shearInv_shear (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (shearInv j c) (bind₁ (shear j c) H) = H := by
  have h : (fun i => bind₁ (shearInv j c) (shear j c i)) = X := by
    funext i
    unfold shear
    split_ifs with hi
    · simp [shearInv, hi]
    · simp [shearInv, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem deg_shear (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (shear j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (G4subst_holds _ _ H _).2 (fun i => (shear_hom j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (shearInv j c) (bind₁ (shear j c) H)).totalDegree := by
          rw [shearInv_shear]
      _ ≤ _ := (G4subst_holds _ _ _ _).2 (fun i => (shearInv_hom j c i).totalDegree_le)

theorem deg_shearInv (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (shearInv j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (G4subst_holds _ _ H _).2 (fun i => (shearInv_hom j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (shear j c) (bind₁ (shearInv j c) H)).totalDegree := by
          rw [shear_shearInv]
      _ ≤ _ := (G4subst_holds _ _ _ _).2 (fun i => (shear_hom j c i).totalDegree_le)

theorem hc_bind (f : Fin n → MvPolynomial (Fin n) ℤ) (hf : ∀ i, (f i).IsHomogeneous 1) (D : ℕ)
    (F : MvPolynomial (Fin n) ℤ) :
    homogeneousComponent D (bind₁ f F) = bind₁ f (homogeneousComponent D F) := by
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum]
  have hk : ∀ k, homogeneousComponent D (bind₁ f (homogeneousComponent k F)) =
      if D = k then bind₁ f (homogeneousComponent k F) else 0 := by
    intro k
    apply homogeneousComponent_of_mem
    have := (homogeneousComponent_isHomogeneous k F).aeval f hf
    rw [one_mul, aeval_eq_bind₁] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  simp_rw [hk]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem eval_single_hom (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous D) :
    eval (Pi.single j 1) F = F.coeff (Finsupp.single j D) := by
  rw [eval_eq']
  have key : ∀ d ∈ F.support, F.coeff d * ∏ i, (Pi.single j (1 : ℤ) : Fin n → ℤ) i ^ d i =
      if d = Finsupp.single j D then F.coeff d else 0 := by
    intro d hd
    have hdeg : ∑ i ∈ d.support, d i = D := (hF.degree_eq_sum_deg_support hd).symm
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [Pi.single_apply, hij, h, Finsupp.single_apply, Ne.symm hij]
    · obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ d i ≠ 0 := by
        by_contra hne
        simp only [not_exists, not_and, not_not] at hne
        apply h
        have hd' : d = Finsupp.single j (d j) := by
          ext i
          by_cases hij : i = j
          · rw [hij]; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hij), hne i hij]
        have h2 : (Finsupp.single j (d j)).degree = D := by
          rw [← hd']; exact hdeg
        rw [Finsupp.degree_single] at h2
        rw [hd', h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [Pi.single_apply, hij, hi]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    exact h.symm

theorem coeff_single_eq (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) :
    F.coeff (Finsupp.single j D) = eval (Pi.single j 1) (homogeneousComponent D F) := by
  rw [eval_single_hom j D _ (homogeneousComponent_isHomogeneous D F), coeff_homogeneousComponent,
    if_pos (Finsupp.degree_single _ _)]

theorem eval_bind' (x : Fin n → ℤ) (f : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

theorem coeff_shear (j : Fin n) (c : Fin n → ℕ) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (j' : Fin n) :
    (bind₁ (shear j c) F).coeff (Finsupp.single j' D) =
      eval (fun i => eval (Pi.single j' 1) (shear j c i)) (homogeneousComponent D F) := by
  rw [coeff_single_eq, hc_bind _ (shear_hom j c), eval_bind']

theorem vec_above (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) :
    (fun i => eval (Pi.single j' 1) (shear j c i)) = Pi.single j' 1 := by
  funext i
  unfold shear
  split_ifs with hi
  · simp [Pi.single_apply, (hi.trans hj).ne, hj.ne]
  · simp

theorem vars_shear (j : Fin n) (c : Fin n → ℕ) (i k : Fin n) (hk : k ∈ (shear j c i).vars) :
    k = i ∨ k = j := by
  classical
  unfold shear at hk
  split_ifs at hk
  · rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
    · left; simpa [vars_X] using h
    · right
      have := vars_mul _ _ h
      rw [vars_C, Finset.empty_union, vars_X] at this
      simpa using this
  · left; simpa [vars_X] using hk

theorem lead_shear (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ)
    (hL : HasPurePowerLeadingTerm j' H) : HasPurePowerLeadingTerm j' (bind₁ (shear j c) H) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    have := vars_bind₁ (shear j c) H hk
    rw [Finset.mem_biUnion] at this
    obtain ⟨i, hi, hk'⟩ := this
    have hi' := hL.1 hi
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases vars_shear j c i k hk' with rfl | rfl
    · exact hi'
    · exact hj.le
  · rw [deg_shear, coeff_shear, vec_above j j' hj c, ← coeff_single_eq]
    exact hL.2

theorem pderiv_shear (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    pderiv j' (bind₁ (shear j c) H) = bind₁ (shear j c) (pderiv j' H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    have hk : pderiv j' (shear j c k) = bind₁ (shear j c) (pderiv j' (X k)) := by
      unfold shear
      by_cases hkj : k = j'
      · subst hkj
        have : ¬ k < j := not_lt.mpr hj.le
        simp [pderiv_X, this]
      · split_ifs with hk
        · simp [pderiv_X, Pi.single_apply, hkj, hj.ne]
        · simp [pderiv_X, Pi.single_apply, hkj]
    simp only [map_mul, pderiv_mul, ih, bind₁_X_right, map_add, hk]

end ShearsAndZeroSets

open ShearsAndZeroSets in
theorem E1b_holds : E1b := by
  intro n j c b hc H
  exact ⟨deg_shear j c H, deg_shearInv j c H,
    (G4subst_holds _ _ H (shear j c)).1 (b + 1) (by omega) (shear_norm j c b hc),
    (G4subst_holds _ _ H (shearInv j c)).1 (b + 1) (by omega) (shearInv_norm j c b hc),
    shear_shearInv j c H, shearInv_shear j c H,
    fun j' hj => ⟨lead_shear j j' hj c H, pderiv_shear j j' hj c H⟩⟩


namespace ShearsAndZeroSets

variable {n : ℕ}

noncomputable def wz (j : Fin n) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i else if i = j then 1 else 0

def wv {L : Type} [Zero L] [One L] (j : Fin n) (x : Fin n → L) : Fin n → L :=
  fun i => if i < j then x i else if i = j then 1 else 0

noncomputable def lpoly {L : Type} [Field L] (j : Fin n) (l0 : L) (l1 : Fin n → L) :
    MvPolynomial (Fin n) L :=
  C l0 + ∑ i ∈ Finset.univ.filter (fun i => i < j), C (l1 i) * X i

theorem eval_lpoly {L : Type} [Field L] (j : Fin n) (l0 : L) (l1 : Fin n → L) (x : Fin n → L) :
    eval x (lpoly j l0 l1) = l0 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * x i := by
  simp [lpoly, map_sum]

theorem lpoly_ne {L : Type} [Field L] (j : Fin n) (l0 : L) (l1 : Fin n → L)
    (hl : l0 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) : lpoly j l0 l1 ≠ 0 := by
  have key : ∃ x, eval x (lpoly j l0 l1) ≠ 0 := by
    by_cases h0 : l0 = 0
    · rcases hl with h0' | ⟨i, hi, hli⟩
      · exact absurd h0 h0'
      · refine ⟨Pi.single i 1, ?_⟩
        rw [eval_lpoly, h0, zero_add, Finset.sum_eq_single i]
        · simpa using hli
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro hni; simp [hi] at hni
    · exact ⟨0, by rw [eval_lpoly]; simpa using h0⟩
  obtain ⟨x, hx⟩ := key
  intro h; apply hx; rw [h, map_zero]

theorem deg_lpoly {L : Type} [Field L] (j : Fin n) (l0 : L) (l1 : Fin n → L) :
    (lpoly j l0 l1).totalDegree ≤ 1 := by
  unfold lpoly
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (isHomogeneous_C_mul_X _ _).totalDegree_le

theorem deg_map_le {L : Type} [Field L] (p : MvPolynomial (Fin n) ℤ) :
    (map (Int.castRingHom L) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem cast_eval {L : Type} [CommRing L] (v : Fin n → ℤ) (P : MvPolynomial (Fin n) ℤ) :
    (Int.castRingHom L) (eval v P) = eval (fun i => (v i : L)) (map (Int.castRingHom L) P) := by
  rw [eval_map]
  show (Int.castRingHom L) (eval₂ (RingHom.id ℤ) v P) = _
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

theorem eval_congr_below {L : Type} [CommRing L] (j : Fin n) (G : MvPolynomial (Fin n) ℤ)
    (hG : G.vars ⊆ below j) (D : ℕ) (x y : Fin n → L) (hxy : ∀ i, i ≤ j → x i = y i) :
    eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
      eval y (map (Int.castRingHom L) (homogeneousComponent D G)) := by
  show eval₂ (RingHom.id L) x _ = eval₂ (RingHom.id L) y _
  apply eval₂_congr
  intro i d hi hd
  apply hxy
  have hd' : G.coeff d ≠ 0 := by
    rw [coeff_map, coeff_homogeneousComponent] at hd
    split_ifs at hd
    · intro h0; apply hd; rw [h0, map_zero]
    · exact absurd (map_zero _) hd
  have hv : i ∈ G.vars := (mem_vars_iff_mem_support i).mpr ⟨d, mem_support_iff.mpr hd', hi⟩
  have := hG hv
  simpa [below] using this

theorem eval_smul_hom {L : Type} [Field L] (F : MvPolynomial (Fin n) L) (D : ℕ)
    (hF : F.IsHomogeneous D) (a : L) (x : Fin n → L) :
    eval (a • x) F = a ^ D * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i, d i = D := by
    rw [hF.degree_eq_sum_deg_support hd]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem top_ne (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) :
    homogeneousComponent G.totalDegree G ≠ 0 := by
  obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_iff_ne_empty.mpr (fun h => hG (support_eq_empty.mp h)))
    (fun s => s.sum fun _ e => e)
  have hdd : d.degree = G.totalDegree := by
    unfold totalDegree; rw [hdeg]; rfl
  intro h0
  have : (homogeneousComponent G.totalDegree G).coeff d = G.coeff d := by
    rw [coeff_homogeneousComponent, if_pos hdd]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact (mem_support_iff.mp hd) this.symm

theorem totalDegree_wz_le_one (j : Fin n) (i : Fin n) : (wz j i).totalDegree ≤ 1 := by
  unfold wz
  split_ifs
  · rw [totalDegree_X]
  · rw [totalDegree_one]; omega
  · rw [totalDegree_zero]; omega

theorem eval_map_bind_wz {L : Type} [Field L] (j : Fin n) (P : MvPolynomial (Fin n) ℤ) (x : Fin n → L) :
    eval x (map (Int.castRingHom L) (bind₁ (wz j) P)) = eval (wv j x) (map (Int.castRingHom L) P) := by
  rw [eval_map, eval_map]
  show eval₂Hom (Int.castRingHom L) x (bind₁ (wz j) P) = _
  rw [eval₂Hom_bind₁]
  show eval₂ (Int.castRingHom L) _ P = eval₂ (Int.castRingHom L) _ P
  congr 1
  funext i
  simp only [wz, wv]
  split_ifs <;> simp

theorem exists_shear_hasPurePowerLeadingTerm (j : Fin n) (G : MvPolynomial (Fin n) ℤ) (hG0 : G ≠ 0) (hG : G.vars ⊆ below j)
    (L : Type) [Field L] [CharZero L] (l0 : L) (l1 : Fin n → L)
    (hl : l0 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
      l0 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
      HasPurePowerLeadingTerm j (bind₁ (shear j c) G) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = G.totalDegree := ⟨_, rfl⟩
  rw [← hD]
  have hGD0 : homogeneousComponent D G ≠ 0 := by rw [hD]; exact top_ne G hG0
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hQ0 : map (Int.castRingHom L) (bind₁ (wz j) (homogeneousComponent D G)) ≠ 0 := by
    intro hQ
    have hall : ∀ x : Fin n → L,
        eval (wv j x) (map (Int.castRingHom L) (homogeneousComponent D G)) = 0 := by
      intro x; rw [← eval_map_bind_wz, hQ, map_zero]
    have hXGL : (X j : MvPolynomial (Fin n) L) *
        map (Int.castRingHom L) (homogeneousComponent D G) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_X, map_zero]
      by_cases hx : x j = 0
      · rw [hx, zero_mul]
      · have hsc : x = (x j) • ((x j)⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
        have e1 : eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
            (x j) ^ D * eval ((x j)⁻¹ • x) (map (Int.castRingHom L) (homogeneousComponent D G)) := by
          conv_lhs => rw [hsc]
          exact eval_smul_hom _ D ((homogeneousComponent_isHomogeneous D G).map _) _ _
        rw [e1, eval_congr_below j G hG D _ (wv j ((x j)⁻¹ • x)), hall, mul_zero, mul_zero]
        intro i hi
        simp only [wv]
        split_ifs with h1 h2
        · rfl
        · rw [h2]; simp [hx]
        · exact absurd (lt_of_le_of_ne hi h2) h1
    have hGL : map (Int.castRingHom L) (homogeneousComponent D G) = 0 :=
      (mul_eq_zero.mp hXGL).resolve_left (X_ne_zero j)
    apply hGD0
    apply map_injective (Int.castRingHom L) (Int.cast_injective (α := L))
    rw [hGL, map_zero]
  have hp0 : map (Int.castRingHom L) (bind₁ (wz j) (homogeneousComponent D G)) * lpoly j l0 l1 ≠ 0 :=
    mul_ne_zero hQ0 (lpoly_ne j l0 l1 hl)
  have hpdeg : (map (Int.castRingHom L) (bind₁ (wz j) (homogeneousComponent D G)) *
      lpoly j l0 l1).totalDegree ≤ D + 1 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (deg_lpoly j l0 l1))
    refine (deg_map_le _).trans ?_
    refine ((G4subst_holds _ _ _ _).2 (totalDegree_wz_le_one j)).trans ?_
    exact (homogeneousComponent_isHomogeneous D G).totalDegree_le
  obtain ⟨S, hSdef⟩ : ∃ S : Finset L, S = (Finset.range (D + 2)).image (Nat.cast : ℕ → L) :=
    ⟨_, rfl⟩
  have hS : S.card = D + 2 := by
    rw [hSdef, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsz := schwartz_zippel_totalDegree hp0 S
  obtain ⟨f, hf, hfp⟩ : ∃ f ∈ Fintype.piFinset (fun _ : Fin n => S),
      eval f (map (Int.castRingHom L) (bind₁ (wz j) (homogeneousComponent D G)) *
        lpoly j l0 l1) ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    rw [Finset.filter_true_of_mem hne, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hS] at hsz
    have hpos : (0 : NNRat) < ((D + 2 : ℕ) : NNRat) := by positivity
    have h1 : (1 : NNRat) ≤ (((map (Int.castRingHom L) (bind₁ (wz j) (homogeneousComponent D G)) *
        lpoly j l0 l1).totalDegree : ℕ) : NNRat) / ((D + 2 : ℕ) : NNRat) := by
      have hne0 : (((D + 2) ^ n : ℕ) : NNRat) ≠ 0 := by positivity
      push_cast at hsz hne0 ⊢
      rw [div_self hne0] at hsz
      exact hsz
    rw [one_le_div hpos] at h1
    have h2 : D + 2 ≤ (map (Int.castRingHom L) (bind₁ (wz j) (homogeneousComponent D G)) *
        lpoly j l0 l1).totalDegree := by exact_mod_cast h1
    omega
  have hfS : ∀ i, ∃ a, a < D + 2 ∧ (a : L) = f i := by
    intro i
    have := Fintype.mem_piFinset.mp hf i
    rw [hSdef, Finset.mem_image] at this
    obtain ⟨a, ha, hfa⟩ := this
    exact ⟨a, Finset.mem_range.mp ha, hfa⟩
  choose c0 hc0 hcf using hfS
  rw [map_mul, mul_ne_zero_iff] at hfp
  obtain ⟨hfQ, hfl⟩ := hfp
  refine ⟨fun i => if i < j then c0 i else 0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · have := hc0 i; omega
    · omega
  · intro i hi; dsimp only; rw [if_neg (not_lt.mpr hi)]
  · rw [eval_lpoly] at hfl
    convert hfl using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    dsimp only
    rw [if_pos hi.2, hcf i]
  · refine ⟨?_, ?_⟩
    · intro k hk
      have := vars_bind₁ (shear j _) G hk
      rw [Finset.mem_biUnion] at this
      obtain ⟨i, hi, hk'⟩ := this
      have hi' := hG hi
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      rcases vars_shear j _ i k hk' with rfl | rfl
      · exact hi'
      · exact le_rfl
    · rw [deg_shear, ← hD, coeff_shear]
      intro hz
      apply hfQ
      rw [eval_map_bind_wz]
      have hv : wv j f = fun i => (((fun i => eval (Pi.single j 1)
          (shear j (fun i => if i < j then c0 i else 0) i)) i : ℤ) : L) := by
        funext i
        simp only [wv, shear]
        by_cases h1 : i < j
        · simp [h1, Pi.single_apply, h1.ne, hcf i]
        · by_cases h2 : i = j
          · simp [h1, h2, Pi.single_apply]
          · simp [h1, h2, Pi.single_apply]
      rw [hv, ← cast_eval, hz, map_zero]

end ShearsAndZeroSets

open ShearsAndZeroSets in
theorem E1a_holds : E1a := by
  intro n j G hG0 hG L _ _ l0 l1 hl
  exact exists_shear_hasPurePowerLeadingTerm j G hG0 hG L l0 l1 hl

end IsogenyEstimate.E
