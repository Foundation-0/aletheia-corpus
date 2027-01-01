import Ising.Shared.Lattice.Determinants.Perm

/-!
# Expanding `det (P_q + z • C)` in characteristic two

Let `q` be an involution of a finite type `H`, `P_q` its permutation matrix (`evenDetPermMat`)
and `C` a symmetric matrix with `C (q h) h = 0` for all `h`, over a commutative ring of
characteristic two. Expanding the determinant of the symmetric matrix `P_q + z • C` over the
involutions `σ` of `H` and each factor `P_q (σ h) h + z * C (σ h) h` over the choice of summand
gives a sum over subsets `T ⊆ H` (the set of `h` where the `C`-summand is chosen). Only the
`q`-stable `T` contribute, and for those the inner sum over `σ` is again a determinant, namely
that of the matrix `evenDetMix q C T` which is `C` on `T × T` and `P_q` off `T`:

`det (P_q + z • C) = ∑_{T q-stable} z ^ |T| * det (evenDetMix q C T)`
(`evenDet_det_permMat_add_smul`).

For `C = 1 + D` the mixed matrix is a row permutation of `1 + D|_{T × T}`, so that
`det (evenDetMix q (1 + D) T) = det (1 + D|_{T × T})` (`evenDetMix_one_add_det`).
-/

open Finset

namespace Ising3D

variable {H : Type*} [Fintype H] [DecidableEq H] {A : Type*} [CommRing A]

/-- The permutation matrix of a self-map `q` of `H`: the entry at `(i, j)` is `1` if `i = q j`
and `0` otherwise. -/
def evenDetPermMat (A : Type*) [CommRing A] (q : H → H) : Matrix H H A :=
  Matrix.of fun i j ↦ if i = q j then 1 else 0

/-- The mixed matrix attached to a self-map `q`, a matrix `C` and a set `T` of indices: it is
`C` on `T × T`, the permutation matrix of `q` on `Tᶜ × Tᶜ ∪ T × Tᶜ`, and zero on `Tᶜ × T`. For a
`q`-stable set `T` it is the block sum of `C|_{T × T}` and of the permutation matrix of
`q|_{Tᶜ}`. -/
def evenDetMix (q : H → H) (C : Matrix H H A) (T : Finset H) : Matrix H H A :=
  Matrix.of fun i j ↦ if j ∈ T then (if i ∈ T then C i j else 0) else if i = q j then 1 else 0

omit [Fintype H] in
/-- The permutation matrix of an involution is symmetric. -/
theorem evenDetPermMat_isSymm (q : H → H) (hq : Function.Involutive q) :
    (evenDetPermMat A q).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  have hiff : (j = q i) ↔ (i = q j) :=
    ⟨fun h ↦ (hq i).symm.trans (congrArg q h.symm), fun h ↦ (hq j).symm.trans (congrArg q h.symm)⟩
  simp only [evenDetPermMat, Matrix.of_apply, hiff]

omit [Fintype H] in
/-- The square of the permutation matrix of an involution is the identity matrix. -/
theorem evenDetPermMat_mul_self [Fintype H] (q : H → H) (hq : Function.Involutive q) :
    evenDetPermMat A q * evenDetPermMat A q = 1 := by
  ext i j
  simp only [evenDetPermMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (q j)]
  · by_cases h : i = j
    · simp [h, hq j]
    · have h' : ¬ i = q (q j) := by rw [hq j]; exact h
      simp [h, h']
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype H] in
/-- Left multiplication by the permutation matrix of an involution `q` permutes the rows:
`(P_q * M) i j = M (q i) j`. -/
theorem evenDetPermMat_mul_apply [Fintype H] {m : Type*} (q : H → H)
    (hq : Function.Involutive q) (M : Matrix H m A) (i : H) (j : m) :
    (evenDetPermMat A q * M) i j = M (q i) j := by
  simp only [evenDetPermMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (q i)]
  · simp [hq i]
  · intro k _ hk
    have h' : ¬ i = q k := fun hc ↦ hk (by rw [hc, hq k])
    simp [h']
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype H] in
/-- For a `q`-stable set `T` and a symmetric matrix `C`, the mixed matrix is symmetric. -/
theorem evenDetMix_isSymm (q : H → H) (hq : Function.Involutive q) (C : Matrix H H A)
    (hC : C.IsSymm) (T : Finset H) (hT : ∀ h ∈ T, q h ∈ T) : (evenDetMix q C T).IsSymm := by
  have hT' : ∀ h, h ∉ T → q h ∉ T := fun h hh hc ↦ hh (by simpa [hq h] using hT _ hc)
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [evenDetMix, Matrix.of_apply]
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
  · simp [hi, hj, hC.apply i j]
  · have h' : ¬ i = q j := fun hc ↦ hT' j hj (hc ▸ hi)
    simp [hi, hj, h']
  · have h' : ¬ j = q i := fun hc ↦ hT' i hi (hc ▸ hj)
    simp [hi, hj, h']
  · have hiff : (j = q i) ↔ (i = q j) :=
      ⟨fun h ↦ (hq i).symm.trans (congrArg q h.symm),
        fun h ↦ (hq j).symm.trans (congrArg q h.symm)⟩
    simp [hi, hj, hiff]

/-- **Expansion of `det (P_q + z • C)` in characteristic two.** For an involution `q` of a
finite type and a symmetric matrix `C` with `C (q h) h = 0`,
`det (P_q + z • C) = ∑_{T q-stable} z ^ |T| * det (evenDetMix q C T)`. -/
theorem evenDet_det_permMat_add_smul [CharP A 2] (q : H → H) (hq : Function.Involutive q)
    (C : Matrix H H A) (hC : C.IsSymm) (hCq : ∀ h, C (q h) h = 0) (z : A) :
    (evenDetPermMat A q + z • C).det =
      ∑ T ∈ univ.filter (fun T : Finset H ↦ ∀ h ∈ T, q h ∈ T),
        z ^ T.card * (evenDetMix q C T).det := by
  have hsymm : (evenDetPermMat A q + z • C).IsSymm :=
    (evenDetPermMat_isSymm q hq).add (hC.smul z)
  rw [evenDet_det_eq_sum_invol _ hsymm]
  have hexp : ∀ σ : Equiv.Perm H, ∏ i, (evenDetPermMat A q + z • C) (σ i) i =
      ∑ T : Finset H, (∏ i ∈ T, z * C (σ i) i) *
        ∏ i ∈ univ \ T, (if σ i = q i then (1 : A) else 0) := by
    intro σ
    have h1 : ∀ i, (evenDetPermMat A q + z • C) (σ i) i =
        z * C (σ i) i + (if σ i = q i then (1 : A) else 0) := by
      intro i
      simp [evenDetPermMat, add_comm]
    simp_rw [h1]
    rw [Finset.prod_add, Finset.powerset_univ]
  simp_rw [hexp]
  rw [Finset.sum_comm,
    ← Finset.sum_filter_add_sum_filter_not univ (fun T : Finset H ↦ ∀ h ∈ T, q h ∈ T)]
  have hbad : ∑ T ∈ univ.filter (fun T : Finset H ↦ ¬ ∀ h ∈ T, q h ∈ T),
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm H ↦ σ⁻¹ = σ), (∏ i ∈ T, z * C (σ i) i) *
        ∏ i ∈ univ \ T, (if σ i = q i then (1 : A) else 0) = 0 := by
    refine Finset.sum_eq_zero fun T hT ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hσ
    push Not at hT
    obtain ⟨h, hhT, hqh⟩ := hT
    by_cases hc : σ (q h) = h
    · have h2 : σ h = q h := by
        calc σ h = σ (σ (q h)) := by rw [hc]
          _ = q h := evenDet_perm_apply_apply hσ _
      rw [Finset.prod_eq_zero hhT (by rw [h2, hCq, mul_zero]), zero_mul]
    · have h3 : q h ∈ univ \ T := by simp [hqh]
      rw [Finset.prod_eq_zero h3 (by rw [hq h]; simp [hc]), mul_zero]
  rw [hbad, add_zero]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
  rw [evenDet_det_eq_sum_invol _ (evenDetMix_isSymm q hq C hC T hT), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rw [← Finset.prod_sdiff (Finset.subset_univ T) (f := fun i ↦ evenDetMix q C T (σ i) i)]
  have h1 : ∏ i ∈ univ \ T, evenDetMix q C T (σ i) i =
      ∏ i ∈ univ \ T, (if σ i = q i then (1 : A) else 0) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiT : i ∉ T := by simpa using hi
    simp [evenDetMix, hiT]
  rw [h1]
  by_cases hall : ∀ i, i ∉ T → σ i = q i
  · have hin : ∀ i ∈ T, σ i ∈ T := by
      intro i hi
      by_contra hc
      have h2 := hall (σ i) hc
      rw [evenDet_perm_apply_apply hσ] at h2
      have h3 : q i = σ i := (congrArg q h2).trans (hq (σ i))
      exact hc (h3 ▸ hT i hi)
    have h2 : ∏ i ∈ T, evenDetMix q C T (σ i) i = ∏ i ∈ T, C (σ i) i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [evenDetMix, hi, hin i hi]
    rw [h2, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  · push Not at hall
    obtain ⟨i, hiT, hi⟩ := hall
    have h3 : i ∈ univ \ T := by simp [hiT]
    rw [Finset.prod_eq_zero h3 (by simp [hi])]
    simp

/-- For a `q`-stable set `T`, the mixed matrix of `1 + D` is obtained from `1 + D|_{T × T}` by
permuting the rows with the involution "`q` off `T`, identity on `T`"; in characteristic two
the two determinants agree. -/
theorem evenDetMix_one_add_det [CharP A 2] (q : H → H) (hq : Function.Involutive q)
    (D : Matrix H H A) (T : Finset H) (hT : ∀ h ∈ T, q h ∈ T) :
    (evenDetMix q (1 + D) T).det =
      (1 + Matrix.of fun i j ↦ if i ∈ T ∧ j ∈ T then D i j else 0).det := by
  have hT' : ∀ h, h ∉ T → q h ∉ T := fun h hh hc ↦ hh (by simpa [hq h] using hT _ hc)
  set p : H → H := fun h ↦ if h ∈ T then h else q h with hp
  have hpinv : Function.Involutive p := by
    intro h
    by_cases hh : h ∈ T
    · simp [hp, hh]
    · simp [hp, hh, hT' h hh, hq h]
  have hmix : evenDetMix q (1 + D) T =
      (1 + Matrix.of fun i j ↦ if i ∈ T ∧ j ∈ T then D i j else 0).submatrix
        (hpinv.toPerm p) id := by
    ext i j
    simp only [evenDetMix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.one_apply, id, Function.Involutive.coe_toPerm, hp]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · simp [hi, hj]
    · have h1 : ¬ i = q j := fun hc ↦ hT' j hj (hc ▸ hi)
      have h2 : ¬ i = j := fun hc ↦ hj (hc ▸ hi)
      simp [hi, hj, h1, h2]
    · have h1 : ¬ q i = j := fun hc ↦ hT' i hi (hc ▸ hj)
      simp [hi, hj, h1, hT' i hi]
    · have hiff : (q i = j) ↔ (i = q j) :=
        ⟨fun h ↦ (hq i).symm.trans (congrArg q h), fun h ↦ (congrArg q h).trans (hq j)⟩
      simp [hi, hj, hiff, hT' i hi]
  rw [hmix, Matrix.det_permute, evenDet_sign_cast, one_mul]

end Ising3D
