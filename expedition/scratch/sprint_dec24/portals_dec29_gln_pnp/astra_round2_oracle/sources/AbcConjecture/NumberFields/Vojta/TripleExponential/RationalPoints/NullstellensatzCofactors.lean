module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.NullstellensatzCofactors
open MvPolynomial Module AbcNumberFields.V.EffectiveHeightInequalities
open Fintype (card)

private def homogenize {ι : Type} (i : ι) (D : ℕ) (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  ∑ s ∈ p.support, monomial (s + Finsupp.single i (D - s.degree)) (p.coeff s)

private lemma eval_smul_monomial {ι : Type} (s : ι →₀ ℕ) (c : ℚ) (z : ι → ℚ) (t : ℚ) :
    eval (t • z) (monomial s c) = t ^ s.degree * eval z (monomial s c) := by
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

private lemma isHomogeneous_homogenize {ι : Type} (i : ι) {D : ℕ} {p : MvPolynomial ι ℚ}
    (hp : p.totalDegree ≤ D) : (homogenize i D p).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ isHomogeneous_monomial _ ?_
  have : s.degree ≤ D := (le_totalDegree hs).trans hp
  rw [map_add, Finsupp.degree_single]
  omega

private lemma eval_smul_homogenize {ι : Type} (i : ι) {D : ℕ} {p : MvPolynomial ι ℚ}
    (hp : p.totalDegree ≤ D) (z : ι → ℚ) (hz : z i = 1) (t : ℚ) :
    eval (t • z) (homogenize i D p) = t ^ D * eval z p := by
  conv_rhs => rw [p.as_sum]
  simp only [homogenize, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have : s.degree ≤ D := (le_totalDegree hs).trans hp
  rw [eval_smul_monomial, map_add, Finsupp.degree_single, ← mul_one (p.coeff s),
    ← monomial_mul_monomial, mul_one, eval_mul, ← X_pow_eq_monomial, eval_pow, eval_X, hz, one_pow,
    mul_one, show s.degree + (D - s.degree) = D by omega]

private lemma eval_smul_of_isHomogeneous {ι : Type} {m : ℕ} {f : MvPolynomial ι ℚ}
    (hf : f.IsHomogeneous m) (z : ι → ℚ) (t : ℚ) : eval (t • z) f = t ^ m * eval z f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hs)
  rw [eval_smul_monomial, hs']

private lemma exists_rat_identity (hN : Chevalley.Nullstellensatz) {g m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ) (hg : 1 ≤ g)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ (f k).totalDegree ≤ g)
    (hroot : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) (i : ι) :
    ∃ H : κ → MvPolynomial ι ℚ, (∀ k, (H k).IsHomogeneous (Chevalley.cofactorDegree (card ι) g)) ∧
      ∑ k, H k * map (Int.castRingHom ℚ) (f k) =
        X i ^ (Chevalley.cofactorDegree (card ι) g + m) := by
  classical
  set D := Chevalley.cofactorDegree (card ι) g with hD
  let φ : Option κ → MvPolynomial ι ℚ :=
    fun o ↦ o.elim (X i - 1) fun k ↦ map (Int.castRingHom ℚ) (f k)
  have hdeg (o : Option κ) : (φ o).totalDegree ≤ g := by
    cases o with
    | none =>
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simpa [totalDegree_X] using hg
      · simp
    | some k =>
      change (map (Int.castRingHom ℚ) (f k)).totalDegree ≤ g
      exact Finset.sup_le fun s hs ↦ (le_totalDegree (support_map_subset _ (f k) hs)).trans (hf k).2
  have hmap (k : κ) (y : ι → AlgebraicClosure ℚ) :
      aeval y (map (Int.castRingHom ℚ) (f k)) = aeval y (f k) := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have hnz (y : ι → AlgebraicClosure ℚ) : ∃ o, aeval y (φ o) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h1 : y i = 1 := by
      have := hcon none
      simp only [φ, Option.elim, map_sub, aeval_X, map_one] at this
      exact sub_eq_zero.mp this
    have h0 := hroot y fun k ↦ by simpa [φ, hmap] using hcon (some k)
    simp [h0] at h1
  obtain ⟨h, hhdeg, hsum⟩ := hN ℚ ι (Option κ) g φ hdeg hnz
  refine ⟨fun k ↦ homogenize i D (h (some k)), fun k ↦ isHomogeneous_homogenize i (hhdeg _), ?_⟩
  apply mul_left_cancel₀ (X_ne_zero i : (X i : MvPolynomial ι ℚ) ≠ 0)
  apply MvPolynomial.funext
  intro y
  by_cases hy : y i = 0
  · simp [hy]
  set t := y i with ht
  set z : ι → ℚ := t⁻¹ • y with hzdef
  have hz : z i = 1 := by simp [z, ← ht, hy]
  have hyz : y = t • z := by
    ext j
    have hj : t * (t⁻¹ * y j) = y j := by rw [← mul_assoc, mul_inv_cancel₀ hy, one_mul]
    simp [z, hj]
  have key : ∑ k, eval z (h (some k)) * eval z (map (Int.castRingHom ℚ) (f k)) = 1 := by
    have := congrArg (eval z) hsum
    simpa [Fintype.sum_option, φ, hz, map_sum] using this
  have hti : (t • z) i = t := by simp [hz]
  rw [hyz]
  simp only [eval_mul, map_sum, eval_X, eval_pow, hti]
  rw [Finset.sum_congr rfl fun k _ ↦ by
    rw [eval_smul_homogenize i (hhdeg _) z hz t,
      eval_smul_of_isHomogeneous ((hf k).1.map (Int.castRingHom ℚ)) z t]]
  rw [show ∑ k, t ^ D * eval z (h (some k)) * (t ^ m * eval z (map (Int.castRingHom ℚ) (f k))) =
      t ^ (D + m) * ∑ k, eval z (h (some k)) * eval z (map (Int.castRingHom ℚ) (f k)) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring, key, mul_one]

open Matrix Submodule in
private theorem exists_nonzero_minor {K μ ι : Type} [Field K] [Finite ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (a : Fin r → μ) (h : Fin r → ι), Function.Injective h ∧
      (of fun i k ↦ A (a i) (h k)).det ≠ 0 ∧
      ∀ m, A m ∈ span K (Set.range fun i ↦ A (a i)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨κ, a, -, hspan, hind⟩ := exists_linearIndependent' K A
  have : Finite κ := hind.finite
  let _ := Fintype.ofFinite κ
  let B : Matrix κ ι K := of fun i j ↦ A (a i) j
  have hcols : span K (Set.range B.col) = ⊤ := by
    refine eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_span_cols, rank_eq_finrank_span_row, show B.row = A ∘ a from rfl,
      finrank_span_eq_card hind,
      finrank_fintype_fun_eq_card]
  obtain ⟨κ', f, hf, hsp, hli⟩ := exists_linearIndependent' K B.col
  let e := (Basis.mk hli (by rw [hsp, hcols])).indexEquiv (Pi.basisFun K κ)
  let n := Fintype.equivFin κ
  let S : Matrix κ κ K := of fun i k ↦ B i (f (e.symm k))
  have hS : S.det ≠ 0 := by
    refine (isUnit_iff_isUnit_det S).1 (linearIndependent_cols_iff_isUnit.1 ?_) |>.ne_zero
    exact hli.comp _ e.symm.injective
  refine ⟨Fintype.card κ, a ∘ n.symm, f ∘ e.symm ∘ n.symm,
    hf.comp (e.symm.injective.comp n.symm.injective), ?_, fun m ↦ ?_⟩
  · rwa [show (of fun i k ↦ A ((a ∘ n.symm) i) ((f ∘ e.symm ∘ n.symm) k)) =
      S.submatrix n.symm n.symm from rfl, det_submatrix_equiv_self]
  · rw [show (fun i ↦ A ((a ∘ n.symm) i)) = (A ∘ a) ∘ n.symm from rfl,
      n.symm.surjective.range_comp, hspan]
    exact subset_span ⟨m, rfl⟩

open Matrix Submodule in
private theorem minor_solution {K μ ι : Type} [Field K] [Fintype ι] {r : ℕ} (A : μ → ι → K)
    (b : μ → K) (a : Fin r → μ) (h : Fin r → ι) (hh : Function.Injective h)
    (hdet : (of fun i k ↦ A (a i) (h k)).det ≠ 0)
    (hspan : ∀ m, A m ∈ span K (Set.range fun i ↦ A (a i)))
    (hsol : ∃ c : ι → K, ∀ m, ∑ j, A m j * c j = b m) (m : μ) :
    ∑ j, A m j * Function.extend h (fun k ↦ (of fun i k ↦ A (a i) (h k)).det⁻¹ *
      ((of fun i k ↦ A (a i) (h k)).updateCol k (b ∘ a)).det) 0 j = b m := by
  obtain ⟨c₀, hc₀⟩ := hsol
  set M : Matrix (Fin r) (Fin r) K := of fun i k ↦ A (a i) (h k)
  set c := Function.extend h (fun k ↦ M.det⁻¹ * (M.updateCol k (b ∘ a)).det) 0
  have hsum (v : ι → K) : ∑ j, v j * c j = ∑ k, v (h k) * (M.det⁻¹ * (M.updateCol k (b ∘ a)).det) :=
    (Fintype.sum_of_injective h hh _ _ (fun j hj ↦ by simp [c, Function.extend_apply' _ _ _ hj])
      fun k ↦ by simp [c, hh.extend_apply]).symm
  have hrow (i : Fin r) : ∑ j, A (a i) j * c j = ∑ j, A (a i) j * c₀ j := by
    have := congrFun (mulVec_cramer M (b ∘ a)) i
    simp only [mulVec, dotProduct, cramer_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at this
    rw [hsum, hc₀, ← inv_mul_cancel_left₀ hdet (b (a i)), ← this, Finset.mul_sum]
    simp [M, mul_left_comm]
  have key : ∀ v ∈ span K (Set.range fun i ↦ A (a i)), ∑ j, v j * c j = ∑ j, v j * c₀ j := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hrow i
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
    | smul t x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
  rw [key _ (hspan m), hc₀]

open Matrix in
private lemma exists_int_solution {μ J : Type} [Fintype J] (A : μ → J → ℤ) (b : μ → ℤ) {B : ℕ}
    (hB : 1 ≤ B) (hA : ∀ e j, (A e j).natAbs ≤ B) (hb : ∀ e, (b e).natAbs ≤ B)
    (hsol : ∃ c : J → ℚ, ∀ e, ∑ j, (A e j : ℚ) * c j = b e) :
    ∃ (R : ℤ) (c : J → ℤ), R ≠ 0 ∧ (∀ j, (c j).natAbs ≤ (card J).factorial * B ^ card J) ∧
      ∀ e, ∑ j, A e j * c j = R * b e := by
  classical
  obtain ⟨r, a, h, hh, hdet, hspan⟩ := exists_nonzero_minor fun e j ↦ (A e j : ℚ)
  set Mz : Matrix (Fin r) (Fin r) ℤ := of fun i k ↦ A (a i) (h k)
  set M : Matrix (Fin r) (Fin r) ℚ := of fun i k ↦ (A (a i) (h k) : ℚ)
  have hM : M = Mz.map (Int.cast) := by ext; simp [M, Mz]
  have hMd : (Mz.det : ℚ) = M.det := by rw [hM, Int.cast_det]
  have hU (k : Fin r) : ((Mz.updateCol k (b ∘ a)).det : ℚ) =
      (M.updateCol k (fun i ↦ (b (a i) : ℚ))).det := by
    rw [Int.cast_det]
    congr 1
    ext i l
    simp [updateCol_apply, M, Mz]
  have hdz : Mz.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hMd, h0, Int.cast_zero]
  set cz : J → ℤ := Function.extend h (fun k ↦ (Mz.updateCol k (b ∘ a)).det) 0
  have hr : r ≤ card J := by simpa using Fintype.card_le_of_injective h hh
  refine ⟨Mz.det, cz, hdz, fun j ↦ ?_, fun e ↦ ?_⟩
  · by_cases hj : ∃ k, h k = j
    · obtain ⟨k, rfl⟩ := hj
      simp only [cz, hh.extend_apply]
      have hle := Matrix.det_le (A := Mz.updateCol k (b ∘ a)) (abv := AbsoluteValue.abs)
        (x := (B : ℤ)) fun i l ↦ by
          rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]
          rw [updateCol_apply]
          split_ifs
          · exact_mod_cast hb _
          · exact_mod_cast hA _ _
      rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at hle
      have h1 : (Nat.factorial r * B ^ r : ℕ) ≤ (card J).factorial * B ^ card J :=
        Nat.mul_le_mul (Nat.factorial_le hr) (Nat.pow_le_pow_right hB hr)
      have h2 : ((Mz.updateCol k (b ∘ a)).det.natAbs : ℤ) ≤ (Nat.factorial r * B ^ r : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_pow]
        exact hle
      have h3 : (Mz.updateCol k (b ∘ a)).det.natAbs ≤ Nat.factorial r * B ^ r := by
        exact_mod_cast h2
      exact h3.trans h1
    · simp [cz, Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hj ⟨k, hk⟩]
  · have hsol' : ∑ j, (A e j : ℚ) * Function.extend h (fun k ↦ M.det⁻¹ *
        (M.updateCol k ((fun e ↦ (b e : ℚ)) ∘ a)).det) 0 j = b e :=
      minor_solution (fun e j ↦ (A e j : ℚ)) (fun e ↦ (b e : ℚ)) a h hh hdet hspan hsol e
    have hc (j : J) : (cz j : ℚ) = M.det * Function.extend h (fun k ↦ M.det⁻¹ *
        (M.updateCol k ((fun e ↦ (b e : ℚ)) ∘ a)).det) 0 j := by
      by_cases hj : ∃ k, h k = j
      · obtain ⟨k, rfl⟩ := hj
        simp only [cz, hh.extend_apply]
        rw [hU, mul_inv_cancel_left₀ hdet]
        rfl
      · simp [cz, Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hj ⟨k, hk⟩]
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum, Int.cast_mul]
    simp_rw [hc]
    rw [hMd, ← hsol', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

def unknownBound (g : ℕ) : ℕ := (g + 2) ^ (g * (g + 4))

def cofactorBound (g : ℕ) : ℕ :=
  unknownBound g ^ (unknownBound g + 1) * 2 ^ (g * unknownBound g)

private def monomialsOfDegree (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) : Finset (ι →₀ ℕ) :=
  ((Finset.univ : Finset (ι → Fin (D + 1))).image fun v ↦
    Finsupp.equivFunOnFinite.symm fun j ↦ (v j : ℕ)).filter (·.degree = D)

private lemma card_monomialsOfDegree_le (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) :
    (monomialsOfDegree ι D).card ≤ (D + 1) ^ card ι := by
  unfold monomialsOfDegree
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp [Finset.card_univ, Fintype.card_fin]

private lemma mem_monomialsOfDegree {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {s : ι →₀ ℕ}
    (hs : s.degree = D) : s ∈ monomialsOfDegree ι D := by
  unfold monomialsOfDegree
  have hle (j : ι) : s j < D + 1 := by
    refine Nat.lt_succ_of_le (hs ▸ ?_)
    by_cases hj : j ∈ s.support
    · exact Finset.single_le_sum (f := fun i ↦ s i) (fun _ _ ↦ Nat.zero_le _) hj
    · simp [Finsupp.notMem_support_iff.mp hj]
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨fun j ↦ ⟨s j, hle j⟩, Finset.mem_univ _, ?_⟩, hs⟩
  ext j
  simp

private lemma unknowns_le {g n k : ℕ} (hg : 1 ≤ g) (h : n + k ≤ g) :
    n * k * (Chevalley.cofactorDegree n g + 1) ^ n ≤ unknownBound g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hD : Chevalley.cofactorDegree n g + 1 ≤ (g + 2) ^ (g + 3) := by
    unfold Chevalley.cofactorDegree
    have h1 : (g + 1) ^ (n + 2) < (g + 2) ^ (n + 2) := Nat.pow_lt_pow_left (by omega) (by omega)
    calc (n + 2) * (g + 1) ^ (n + 2) + 1 ≤ (n + 2) * ((g + 1) ^ (n + 2) + 1) := by nlinarith
      _ ≤ (g + 2) * (g + 2) ^ (n + 2) := Nat.mul_le_mul (by omega) h1
      _ = (g + 2) ^ (n + 3) := by ring
      _ ≤ (g + 2) ^ (g + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnk : n * k ≤ (g + 2) ^ 2 := by nlinarith
  unfold unknownBound
  calc n * k * (Chevalley.cofactorDegree n g + 1) ^ n ≤ (g + 2) ^ 2 * ((g + 2) ^ (g + 3)) ^ n :=
        Nat.mul_le_mul hnk (Nat.pow_le_pow_left hD n)
    _ = (g + 2) ^ (2 + (g + 3) * n) := by rw [← pow_mul, ← pow_add]
    _ ≤ (g + 2) ^ (g * (g + 4)) := Nat.pow_le_pow_right (by omega) (by nlinarith)

private lemma cramer_le_cofactorBound {g t j : ℕ} (ht : t ≤ unknownBound g)
    (hj : j ≤ unknownBound g) : t * (j.factorial * (2 ^ g) ^ j) ≤ cofactorBound g := by
  have hQ : 0 < unknownBound g := by unfold unknownBound; positivity
  have hfac : j.factorial ≤ unknownBound g ^ unknownBound g :=
    (Nat.factorial_le_pow j).trans ((Nat.pow_le_pow_left hj j).trans (Nat.pow_le_pow_right hQ hj))
  have htwo : (2 ^ g) ^ j ≤ 2 ^ (g * unknownBound g) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left g hj)
  calc t * (j.factorial * (2 ^ g) ^ j)
      ≤ unknownBound g * (unknownBound g ^ unknownBound g * 2 ^ (g * unknownBound g)) :=
        Nat.mul_le_mul ht (Nat.mul_le_mul hfac htwo)
    _ = cofactorBound g := by unfold cofactorBound; ring

private lemma unknownBound_le_two_pow (g : ℕ) : unknownBound g ≤ 2 ^ ((g + 2) ^ 3) := by
  unfold unknownBound
  calc (g + 2) ^ (g * (g + 4)) ≤ (2 ^ (g + 2)) ^ (g * (g + 4)) :=
        Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := g + 2)).le _
    _ = 2 ^ ((g + 2) * (g * (g + 4))) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ((g + 2) ^ 3) := Nat.pow_le_pow_right two_pos (by nlinarith)

private lemma cofactorBound_le_two_pow (g : ℕ) :
    cofactorBound g ≤ 2 ^ ((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3)) := by
  have hQ := unknownBound_le_two_pow g
  unfold cofactorBound
  calc unknownBound g ^ (unknownBound g + 1) * 2 ^ (g * unknownBound g)
      ≤ (2 ^ ((g + 2) ^ 3)) ^ (2 ^ ((g + 2) ^ 3) + 1) * 2 ^ (g * 2 ^ ((g + 2) ^ 3)) := by
        refine Nat.mul_le_mul ((Nat.pow_le_pow_left hQ _).trans ?_) ?_
        · exact Nat.pow_le_pow_right (by positivity) (by omega)
        · exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left g hQ)
    _ = 2 ^ ((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3)) := by
        rw [← pow_mul, ← pow_add]

private lemma add_exponent_le (g : ℕ) :
    g + ((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3)) ≤
      2 ^ (10 * (g + 2) ^ 3) := by
  have hgc : g ≤ (g + 2) ^ 3 := (Nat.le_add_right g 2).trans (Nat.le_self_pow (by norm_num) _)
  have hc1 : 1 ≤ (g + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  generalize (g + 2) ^ 3 = c at hgc hc1 ⊢
  have h2c : c < 2 ^ c := Nat.lt_two_pow_self
  have hp : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  calc g + (c * (2 ^ c + 1) + g * 2 ^ c) ≤ 4 * c * 2 ^ c := by
        nlinarith [Nat.mul_le_mul hgc (le_refl (2 ^ c)), Nat.mul_le_mul_left c hp]
    _ ≤ 4 * 2 ^ c * 2 ^ c := by gcongr
    _ = 2 ^ (2 * c + 2) := by rw [show 2 * c + 2 = c + c + 2 by ring, pow_add, pow_add]; ring
    _ ≤ 2 ^ (10 * c) := Nat.pow_le_pow_right two_pos (by omega)

theorem add_log_cofactorBound_le (g : ℕ) :
    (g : ℝ) + Real.log (cofactorBound g) ≤ ((2 ^ (10 * (g + 2) ^ 3) : ℕ) : ℝ) := by
  have hB : 0 < cofactorBound g := by unfold cofactorBound unknownBound; positivity
  have h1 : (cofactorBound g : ℝ) ≤
      ((2 ^ ((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (cofactorBound_le_two_pow g)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have hlog : Real.log (cofactorBound g) ≤
      (((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3) : ℕ) : ℝ) := by
    refine (Real.log_le_log (by exact_mod_cast hB) h1).trans ?_
    rw [Nat.cast_pow, Nat.cast_two, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2
  have hE := Nat.cast_le (α := ℝ) |>.mpr (add_exponent_le g)
  rw [Nat.cast_add] at hE
  linarith

private lemma coeff_sum_monomial_mul {R ι κ : Type} [CommRing R] [Fintype κ] (T : Finset (ι →₀ ℕ))
    (f : κ → MvPolynomial ι R) (c : κ × T → R) (e : ι →₀ ℕ) :
    (∑ k, (∑ s : T, monomial (s : ι →₀ ℕ) (c (k, s))) * f k).coeff e =
      ∑ j : κ × T, (monomial (j.2 : ι →₀ ℕ) 1 * f j.1).coeff e * c j := by
  rw [Fintype.sum_prod_type, coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h : monomial (s : ι →₀ ℕ) (c (k, s)) = C (c (k, s)) * monomial (s : ι →₀ ℕ) 1 := by
    rw [C_mul_monomial, mul_one]
  rw [h, mul_assoc, coeff_C_mul, mul_comm]

private lemma coeff_sum_monomial {R ι : Type} [CommRing R] [DecidableEq ι] (T : Finset (ι →₀ ℕ))
    (c : T → R) (t : ι →₀ ℕ) :
    (∑ s : T, monomial (s : ι →₀ ℕ) (c s)).coeff t = if h : t ∈ T then c ⟨t, h⟩ else 0 := by
  rw [coeff_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t, h⟩]
    · simp
    · intro s _ hs
      rw [ite_eq_right_iff]
      exact fun he ↦ absurd (Subtype.ext he) hs
    · simp
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact absurd s.2 h

private lemma natAbs_coeff_le {ι : Type} (p : MvPolynomial ι ℤ) (t : ι →₀ ℕ) :
    (p.coeff t).natAbs ≤ ∑ a ∈ p.support, (p.coeff a).natAbs := by
  by_cases ht : t ∈ p.support
  · exact Finset.single_le_sum (f := fun a ↦ (p.coeff a).natAbs) (fun _ _ ↦ Nat.zero_le _) ht
  · rw [notMem_support_iff.mp ht]
    simp

private lemma sum_ite_fst {R ι J : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype J]
    (i : ι) (A : J → R) (c : ι × J → R) :
    ∑ p : ι × J, (if p.1 = i then A p.2 else 0) * c p = ∑ j, A j * c (i, j) := by
  rw [Fintype.sum_prod_type]
  simp [ite_mul]

theorem exists_int_identity (hN : Chevalley.Nullstellensatz) {g m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ) (hcard : card ι + card κ + m ≤ g)
    (hι : Nonempty ι) (hf : ∀ k, (f k).IsHomogeneous m ∧ Bounded g (f k))
    (hroot : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) :
    ∃ (R : ℤ) (a : ι → κ → MvPolynomial ι ℤ), R ≠ 0 ∧
      (∀ i k, (a i k).IsHomogeneous (Chevalley.cofactorDegree (card ι) g) ∧
        ∑ s ∈ (a i k).support, ((a i k).coeff s).natAbs ≤ cofactorBound g) ∧
      ∀ i, ∑ k, a i k * f k = C R * X i ^ (Chevalley.cofactorDegree (card ι) g + m) := by
  classical
  set D := Chevalley.cofactorDegree (card ι) g with hD
  set T := monomialsOfDegree ι D with hT
  have hg : 1 ≤ g := by
    have := Fintype.card_pos (α := ι)
    omega
  have hκ : Nonempty κ := by
    by_contra hκ
    have : IsEmpty κ := not_nonempty_iff.mp hκ
    have h1 := congrFun (hroot (fun _ ↦ 1) fun k ↦ isEmptyElim k) (Classical.arbitrary ι)
    simp at h1
  have hTdeg (s : T) : (s : ι →₀ ℕ).degree = D := by
    have hs := s.2
    simp only [hT, monomialsOfDegree, Finset.mem_filter] at hs
    exact hs.2
  choose H hH hHid using
    exists_rat_identity hN f hg (fun k ↦ ⟨(hf k).1, (hf k).2.1⟩) hroot
  set A₀ : (ι →₀ ℕ) → κ × T → ℤ := fun e j ↦ (monomial (j.2 : ι →₀ ℕ) 1 * f j.1).coeff e
    with hA₀
  set A : ι × (ι →₀ ℕ) → ι × (κ × T) → ℤ := fun e j ↦ if j.1 = e.1 then A₀ e.2 j.2 else 0
    with hAdef
  set b : ι × (ι →₀ ℕ) → ℤ := fun e ↦ (X e.1 ^ (D + m) : MvPolynomial ι ℤ).coeff e.2 with hbdef
  have hA (e : ι × (ι →₀ ℕ)) (j : ι × (κ × T)) : (A e j).natAbs ≤ 2 ^ g := by
    simp only [hAdef, hA₀]
    split_ifs
    · rw [coeff_monomial_mul']
      split_ifs
      · rw [one_mul]
        exact (natAbs_coeff_le _ _).trans (hf j.2.1).2.2
      · simp
    · simp
  have hb (e : ι × (ι →₀ ℕ)) : (b e).natAbs ≤ 2 ^ g := by
    simp only [hbdef, X_pow_eq_monomial, coeff_monomial]
    split_ifs
    · exact Nat.one_le_two_pow
    · simp
  have hHT (i : ι) (k : κ) :
      ∑ s : T, monomial (s : ι →₀ ℕ) ((H i k).coeff (s : ι →₀ ℕ)) = H i k := by
    refine MvPolynomial.ext _ _ fun t ↦ ?_
    rw [coeff_sum_monomial]
    split_ifs with ht
    · rfl
    · by_contra hne
      refine ht (mem_monomialsOfDegree ?_)
      have := hH i k (Ne.symm hne)
      rwa [Finsupp.degree_eq_weight_one]
  have hcast (p : MvPolynomial ι ℤ) (t : ι →₀ ℕ) :
      ((p.coeff t : ℤ) : ℚ) = (map (Int.castRingHom ℚ) p).coeff t := by
    rw [coeff_map]
    rfl
  have hsol : ∃ c : ι × (κ × T) → ℚ, ∀ e, ∑ j, (A e j : ℚ) * c j = b e := by
    refine ⟨fun j ↦ (H j.1 j.2.1).coeff (j.2.2 : ι →₀ ℕ), fun e ↦ ?_⟩
    have hsplit : ∑ j, (A e j : ℚ) * (H j.1 j.2.1).coeff (j.2.2 : ι →₀ ℕ) =
        ∑ j : κ × T, (A₀ e.2 j : ℚ) * (H e.1 j.1).coeff (j.2 : ι →₀ ℕ) := by
      rw [← sum_ite_fst e.1 (fun j : κ × T ↦ (A₀ e.2 j : ℚ))
        (fun j ↦ (H j.1 j.2.1).coeff (j.2.2 : ι →₀ ℕ))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hAdef]
      split_ifs <;> simp
    rw [hsplit]
    calc ∑ j : κ × T, (A₀ e.2 j : ℚ) * (H e.1 j.1).coeff (j.2 : ι →₀ ℕ)
        = ∑ j : κ × T, (monomial (j.2 : ι →₀ ℕ) 1 * map (Int.castRingHom ℚ) (f j.1)).coeff e.2 *
            (H e.1 j.1).coeff (j.2 : ι →₀ ℕ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hA₀, hcast, map_mul, map_monomial, map_one]
      _ = (∑ k, (∑ s : T, monomial (s : ι →₀ ℕ) ((H e.1 k).coeff (s : ι →₀ ℕ))) *
            map (Int.castRingHom ℚ) (f k)).coeff e.2 :=
          (coeff_sum_monomial_mul T (fun k ↦ map (Int.castRingHom ℚ) (f k))
            (fun j ↦ (H e.1 j.1).coeff (j.2 : ι →₀ ℕ)) e.2).symm
      _ = b e := by
          simp_rw [hHT]
          rw [hHid, hbdef, hcast, map_pow, map_X]
  obtain ⟨R, c, hR, hc, hcid⟩ := exists_int_solution A b Nat.one_le_two_pow hA hb hsol
  refine ⟨R, fun i k ↦ ∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s)), hR, fun i k ↦ ⟨?_, ?_⟩,
    fun i ↦ ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_monomial _ (hTdeg s)
  · have hun := unknowns_le (n := card ι) (k := card κ) hg (by omega)
    have hpos : 0 < card ι * card κ := Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have hTcard : T.card ≤ unknownBound g :=
      (card_monomialsOfDegree_le ι D).trans ((Nat.le_mul_of_pos_left _ hpos).trans hun)
    have hJcard : card (ι × (κ × T)) ≤ unknownBound g := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, ← mul_assoc]
      exact (Nat.mul_le_mul_left _ (card_monomialsOfDegree_le ι D)).trans hun
    have hsupp : (∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s))).support ⊆ T := by
      intro t ht
      rw [MvPolynomial.mem_support_iff, coeff_sum_monomial] at ht
      by_contra h
      simp [h] at ht
    calc ∑ s ∈ (∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s))).support,
          ((∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s))).coeff s).natAbs
        ≤ ∑ t ∈ T, ((∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s))).coeff t).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦ Nat.zero_le _
      _ ≤ ∑ _t ∈ T, (card (ι × (κ × T))).factorial * (2 ^ g) ^ card (ι × (κ × T)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [coeff_sum_monomial]
          simp only [ht, ↓reduceDIte]
          exact hc _
      _ = T.card * ((card (ι × (κ × T))).factorial * (2 ^ g) ^ card (ι × (κ × T))) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ cofactorBound g := cramer_le_cofactorBound hTcard hJcard
  · refine MvPolynomial.ext _ _ fun e ↦ ?_
    rw [coeff_sum_monomial_mul T f (fun j ↦ c (i, j)) e, coeff_C_mul]
    have := hcid (i, e)
    rw [← sum_ite_fst i (fun j : κ × T ↦ A₀ e j) c] at *
    convert this using 2

end AbcNumberFields.V.Four.NullstellensatzCofactors
