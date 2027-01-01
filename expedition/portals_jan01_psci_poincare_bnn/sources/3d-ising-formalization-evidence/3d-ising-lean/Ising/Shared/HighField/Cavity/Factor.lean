import Ising.Shared.HighField.Cavity.Gas

/-!
# The cavity equations: factorisation at a cut vertex, truncation, invariance (stage K4a, part 2)

* `blockEq_cav_occ_factor` (step (b)): if `T ∖ o` is the disjoint union of finitely many sets
  `A i` without edges between different ones, and `o` has exactly one neighbour `r i` in each
  `A i`, then the occupation series satisfy
  `occ(T, o) = (1 - occ(T, o)) · X · Π_i (1 + (β - 1) occ(A i, r i))`.
* `blockEq_cav_dvd_rhoSer_sub_occ` (step (c)): if `T` contains the ball of radius `m` around
  `o`, then `occ(T, o)` agrees with the rooted connected series of the whole graph modulo
  `X^{m+2}`.
* `blockEq_cav_occ_image`: the occupation series is invariant under injective maps preserving
  adjacency.
* `blockEq_cav_occ_unique`: `a = (1 - a) X P` determines `a`.
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-! ## Factorisation at a cut vertex -/

/-- `Ξ_{T ∪ o} = Ξ_T + Ξ°_{T ∪ o, o}` for `o ∉ T`. -/
theorem blockEq_cav_xi_insert {V : Type*} (G : SimpleGraph V) (β : ℝ) {o : V} {T : Finset V}
    (ho : o ∉ T) :
    blockEq_cav_xi G β (insert o T) =
      blockEq_cav_xi G β T + blockEq_cav_xiR G β (insert o T) o := by
  unfold blockEq_cav_xi blockEq_cav_xiR
  rw [blockEq_cav_xiF_insert G β _ ho, Finset.erase_insert ho]
  simp only [map_one, one_mul]

/-- A set with exactly one site `r` carrying the site factor `β`:
`Ξ_A[c] = Ξ_A + (β - 1) Ξ°_{A,r}`. -/
theorem blockEq_cav_xiF_single {V : Type*} (G : SimpleGraph V) (β : ℝ) {r : V} {A : Finset V}
    (hr : r ∈ A) {c : V → ℝ} (hc : ∀ v ∈ A, c v = if v = r then β else 1) :
    blockEq_cav_xiF G β c A =
      blockEq_cav_xi G β A + PowerSeries.C (β - 1) * blockEq_cav_xiR G β A r := by
  have hr' : r ∉ A.erase r := Finset.notMem_erase r A
  have hc1 : ∀ v ∈ A.erase r, c v = 1 := by
    intro v hv
    have h := Finset.mem_erase.mp hv
    rw [hc v h.2]
    simp only [h.1, ↓reduceIte]
  have hA : insert r (A.erase r) = A := Finset.insert_erase hr
  have h1 := blockEq_cav_xiF_insert G β c hr'
  have h2 := blockEq_cav_xi_insert G β hr'
  rw [hA] at h1 h2
  have h3 : blockEq_cav_xiF G β c (A.erase r) = blockEq_cav_xi G β (A.erase r) :=
    blockEq_cav_xiF_congr G β hc1
  have h4 : blockEq_cav_xiF G β (fun v ↦ c v * blockEq_cav_field G β r v) (A.erase r) =
      blockEq_cav_xiF G β (blockEq_cav_field G β r) (A.erase r) :=
    blockEq_cav_xiF_congr G β fun v hv ↦ by rw [hc1 v hv, one_mul]
  have h5 : c r = β := by
    rw [hc r hr]
    simp only [↓reduceIte]
  rw [h1, h2, h3, h4, h5]
  unfold blockEq_cav_xiR
  rw [map_sub, map_one]
  ring

/-- Factorisation at a cut vertex, for the set `T = {o} ∪ ⋃_i A i` written with `insert` and
`Finset.biUnion`; see `blockEq_cav_occ_factor`. -/
theorem blockEq_cav_occ_factor_aux {V ι : Type*} [Fintype ι] (G : SimpleGraph V) (β : ℝ) (o : V)
    (A : ι → Finset V) (r : ι → V) (ho : ∀ i, o ∉ A i)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hE : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ¬G.Adj x y)
    (hr : ∀ i, r i ∈ A i) (hadj : ∀ i, ∀ v ∈ A i, G.Adj o v ↔ v = r i) :
    blockEq_cav_occ G β (insert o (Finset.univ.biUnion A)) o =
      (1 - blockEq_cav_occ G β (insert o (Finset.univ.biUnion A)) o) * PowerSeries.X *
        ∏ i, (1 + PowerSeries.C (β - 1) * blockEq_cav_occ G β (A i) (r i)) := by
  set U := Finset.univ.biUnion A with hU
  have hoU : o ∉ U := by
    rw [hU, Finset.mem_biUnion]
    rintro ⟨i, -, hi⟩
    exact ho i hi
  have h1 := blockEq_cav_xi_insert G β hoU
  have h2 : blockEq_cav_xi G β U = ∏ i, blockEq_cav_xi G β (A i) :=
    blockEq_cav_xiF_biUnion G β _ A hd hE Finset.univ
  have h4 : ∀ i, blockEq_cav_xiF G β (blockEq_cav_field G β o) (A i) =
      blockEq_cav_xi G β (A i) *
        (1 + PowerSeries.C (β - 1) * blockEq_cav_occ G β (A i) (r i)) := by
    intro i
    rw [blockEq_cav_xiF_single G β (hr i) (c := blockEq_cav_field G β o),
      ← blockEq_cav_occ_mul_xi]
    · ring
    · intro v hv
      unfold blockEq_cav_field
      simp only [hadj i v hv]
  have h3 : blockEq_cav_xiR G β (insert o U) o = PowerSeries.X * blockEq_cav_xi G β U *
      ∏ i, (1 + PowerSeries.C (β - 1) * blockEq_cav_occ G β (A i) (r i)) := by
    unfold blockEq_cav_xiR
    rw [Finset.erase_insert hoU, hU, blockEq_cav_xiF_biUnion G β _ A hd hE Finset.univ,
      Finset.prod_congr rfl fun i _ ↦ h4 i, Finset.prod_mul_distrib, ← h2, mul_assoc]
  have h5 := blockEq_cav_occ_mul_xi G β (insert o U) o
  rw [h1, h3] at h5
  have hne : blockEq_cav_xi G β U ≠ 0 := blockEq_cav_xiF_ne_zero G β _ U
  refine mul_left_cancel₀ hne ?_
  linear_combination h5

/-- **Step (b): factorisation at a cut vertex.** Let `T ∖ o` be the disjoint union of finitely
many sets `A i` without edges between different ones, such that `o` has exactly one neighbour
`r i` in each `A i`. Then the occupation series of `o` in `T` and of the `r i` in the `A i`
satisfy `occ(T, o) = (1 - occ(T, o)) · X · Π_i (1 + (β - 1) occ(A i, r i))`. -/
theorem blockEq_cav_occ_factor {V ι : Type*} [Fintype ι] (G : SimpleGraph V) (β : ℝ) (o : V)
    (T : Finset V) (A : ι → Finset V) (r : ι → V) (hT : ∀ v, v ∈ T ↔ v = o ∨ ∃ i, v ∈ A i)
    (ho : ∀ i, o ∉ A i) (hd : ∀ i j, i ≠ j → ∀ v ∈ A i, v ∉ A j)
    (hE : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ¬G.Adj x y)
    (hr : ∀ i, r i ∈ A i) (hadj : ∀ i, ∀ v ∈ A i, G.Adj o v ↔ v = r i) :
    blockEq_cav_occ G β T o = (1 - blockEq_cav_occ G β T o) * PowerSeries.X *
      ∏ i, (1 + PowerSeries.C (β - 1) * blockEq_cav_occ G β (A i) (r i)) := by
  have hTeq : T = insert o (Finset.univ.biUnion A) := by
    ext v
    simp only [hT, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [hTeq]
  exact blockEq_cav_occ_factor_aux G β o A r ho
    (fun i j hij ↦ Finset.disjoint_left.mpr (hd i j hij)) hE hr hadj

/-- `a = (1 - a) X P` determines `a`: two solutions coincide. -/
theorem blockEq_cav_occ_unique {a b P : ℝ⟦X⟧} (ha : a = (1 - a) * PowerSeries.X * P)
    (hb : b = (1 - b) * PowerSeries.X * P) : a = b := by
  have hne : (1 + PowerSeries.X * P : ℝ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  refine mul_left_cancel₀ hne ?_
  linear_combination ha - hb

/-! ## Truncation -/

/-- The coefficients of the occupation series in positive degree. -/
theorem blockEq_cav_coeff_occ_succ {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V)
    (o : V) (n : ℕ) :
    PowerSeries.coeff (n + 1) (blockEq_cav_occ G β T o) =
      blockEq_ursellSumRooted (blockRed_mayerF G β) T o n / n.factorial := by
  rw [blockEq_cav_occ, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- The occupation series is divisible by `X`. -/
theorem blockEq_cav_X_dvd_occ {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V) (o : V) :
    (PowerSeries.X : ℝ⟦X⟧) ∣ blockEq_cav_occ G β T o :=
  Dvd.intro _ rfl

/-- If `T` contains the ball of radius `n` around `o`, the rooted connected sum of the whole
graph with `n` non-root labels is the sum over the positions in `T`. -/
theorem blockEq_cav_connSum_eq {V : Type*} (G : SimpleGraph V) (β : ℝ) (o : V) (n : ℕ)
    (T : Finset V) (hT : ∀ v, G.Reachable o v → G.dist o v ≤ n → v ∈ T) :
    blockRed_connSum G o β n = blockEq_ursellSumRooted (blockRed_mayerF G β) T o n :=
  blockEq_bt_tsum_eq_sum G β o n (blockRed_connGraphs (n + 1))
    (fun _ hH ↦ (Finset.mem_filter.mp hH).2) T hT

/-- **Step (c): truncation.** If `T` contains the ball of radius `m` around `o`, the occupation
series of `o` in `T` agrees with the rooted connected series of the whole graph modulo
`X^{m+2}`. -/
theorem blockEq_cav_dvd_rhoSer_sub_occ {V : Type*} (G : SimpleGraph V) (β : ℝ) (o : V) (m : ℕ)
    (T : Finset V) (hT : ∀ v, G.Reachable o v → G.dist o v ≤ m → v ∈ T) :
    (PowerSeries.X : ℝ⟦X⟧) ^ (m + 2) ∣ blockRed_rhoSer G o β - blockEq_cav_occ G β T o := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [map_sub, sub_eq_zero]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, blockEq_constantCoeff_rhoSer,
      blockEq_cav_occ, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [blockEq_coeff_rhoSer_succ, blockEq_cav_coeff_occ_succ,
      blockEq_cav_connSum_eq G β o n T fun v hv hd ↦ hT v hv (by omega)]

/-! ## Invariance -/

/-- The occupation series is invariant under injective maps preserving adjacency. -/
theorem blockEq_cav_occ_image {V V' : Type*} (G : SimpleGraph V) (G' : SimpleGraph V') (β : ℝ)
    (φ : V → V') (hφ : Function.Injective φ) (hadj : ∀ x y, G'.Adj (φ x) (φ y) ↔ G.Adj x y)
    (T : Finset V) (o : V) :
    blockEq_cav_occ G' β (T.image φ) (φ o) = blockEq_cav_occ G β T o := by
  unfold blockEq_cav_occ
  congr 2
  funext n
  congr 1
  unfold blockEq_ursellSumRooted
  rw [Fintype.piFinset_image (fun _ : Fin n ↦ φ) (fun _ ↦ T), Finset.sum_image]
  · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun H _ ↦ ?_
    have hcons : (Fin.cons (φ o) (fun a ↦ φ (y a)) : Fin (n + 1) → V') =
        fun i ↦ φ ((Fin.cons o y : Fin (n + 1) → V) i) := by
      funext i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp
      · simp
    rw [hcons]
    unfold blockEq_gweight blockRed_mayerF
    simp only [hφ.eq_iff, hadj]
  · intro y _ y' _ h
    funext a
    exact hφ (congrFun h a)

/-- The occupation series is invariant under injective maps preserving adjacency; the image
of the set of positions is described by its elements. -/
theorem blockEq_cav_occ_map {V V' : Type*} (G : SimpleGraph V) (G' : SimpleGraph V') (β : ℝ)
    (φ : V → V') (hφ : Function.Injective φ) (hadj : ∀ x y, G'.Adj (φ x) (φ y) ↔ G.Adj x y)
    (T : Finset V) (T' : Finset V') (hT : ∀ v', v' ∈ T' ↔ ∃ v ∈ T, φ v = v') (o : V) :
    blockEq_cav_occ G' β T' (φ o) = blockEq_cav_occ G β T o := by
  have hTeq : T' = T.image φ := by
    ext v'
    simp only [hT, Finset.mem_image]
  rw [hTeq]
  exact blockEq_cav_occ_image G G' β φ hφ hadj T o

end

end Ising3D
