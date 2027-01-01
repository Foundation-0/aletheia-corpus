import Ising.Shared.Criticality.MagnetizationGerm.Poly

/-!
# Low-temperature germ of the magnetization, part 2: the shell and the ray

Geometry of the cube `cube M` inside `cube (M + 1)`.

* `magGermR M`: the bonds of `cube (M + 1)` with at least one end in `cube M` (the bonds that a
  configuration with plus boundary condition can break; `magGerm_cut_subset_R`).
* `magGerm_shell` (**shell lemma**): if the edge boundary of a set `A` of sites consists of bonds
  of `magGermR M`, then `A` contains all of the shell `cube (M + 1) \ cube M` or none of it: any
  shell site is joined to the corner `(-(M+1), -(M+1), -(M+1))` by three straight segments of
  shell sites, and no bond between shell sites belongs to `magGermR M`.
* `magGermRay M`: the bonds of the segment from `0` to `(M + 1) e₀`.
* `magGerm_parity_line`, `magGerm_odd_ray_iff`: a set `A` separates `0` from `(M + 1) e₀` iff
  its edge boundary contains an odd number of bonds of the ray; for `T ⊆ cube M` this means
  `0 ∈ T` (`magGerm_odd_ray_iff_zero_mem`).
-/

open Finset

namespace Ising3D

/-! ### The bonds touching `cube M` -/

/-- The bonds of `cube (M + 1)` with at least one end in `cube M`. -/
def magGermR (M : ℕ) : Finset (Site × Fin 3) :=
  (bonds (cube (M + 1))).filter fun b ↦ b.1 ∈ cube M ∨ b.1 + unitVec b.2 ∈ cube M

/-- Membership in `magGermR`. -/
theorem magGerm_mem_R {M : ℕ} {b : Site × Fin 3} :
    b ∈ magGermR M ↔ b ∈ bonds (cube (M + 1)) ∧ (b.1 ∈ cube M ∨ b.1 + unitVec b.2 ∈ cube M) := by
  simp only [magGermR, Finset.mem_filter]

/-- The bonds touching `cube M` are bonds of `cube (M + 1)`. -/
theorem magGermR_subset_bonds (M : ℕ) : magGermR M ⊆ bonds (cube (M + 1)) :=
  Finset.filter_subset _ _

/-- The edge boundary inside `cube (M + 1)` of a set `T ⊆ cube M` consists of bonds touching
`cube M`. -/
theorem magGerm_cut_subset_R {M : ℕ} {T : Finset Site} (hT : T ⊆ cube M) :
    peierlsCut (cube (M + 1)) T ⊆ magGermR M := by
  intro b hb
  obtain ⟨hb1, hb2⟩ := mem_peierlsCut.1 hb
  refine magGerm_mem_R.2 ⟨hb1, ?_⟩
  by_cases h : b.1 ∈ T
  · exact Or.inl (hT h)
  · exact Or.inr (hT (by tauto))

/-! ### The shell lemma -/

/-- The coordinates of a site moved along the direction `j` from the face `x_j = c`. -/
theorem magGerm_update_add_apply (s : Site) (j : Fin 3) (c : ℤ) (t : ℕ) (l : Fin 3) :
    (Function.update s j c + t • unitVec j) l = if l = j then c + t else s l := by
  by_cases h : l = j
  · subst h
    simp [unitVec]
  · simp [unitVec, h]

/-- Along a straight segment of sites having a coordinate `i` (transverse to the segment) of
absolute value `M + 1`, membership in `A` is constant, as soon as the edge boundary of `A`
consists of bonds touching `cube M`. The segment runs in the direction `j ≠ i` from the face
`x_j = -(M + 1)` to the site `s`. -/
theorem magGerm_shell_line {M : ℕ} {A : Finset Site}
    (hcut : peierlsCut (cube (M + 1)) A ⊆ magGermR M) {s : Site} (hs : s ∈ cube (M + 1))
    {i j : Fin 3} (hij : i ≠ j) (hi : |s i| = (M : ℤ) + 1) :
    (Function.update s j (-((M : ℤ) + 1)) ∈ A ↔ s ∈ A) := by
  have hsj := mem_cube_iff_abs_le.1 hs j
  rw [abs_le] at hsj
  push_cast at hsj
  set m : ℕ := (s j + M + 1).toNat with hm
  have hm' : (m : ℤ) = s j + M + 1 := by omega
  have hend : Function.update s j (-((M : ℤ) + 1)) + m • unitVec j = s := by
    ext l
    rw [magGerm_update_add_apply]
    split_ifs with h
    · subst h
      omega
    · rfl
  have hnot : ∀ t : ℕ, Function.update s j (-((M : ℤ) + 1)) + t • unitVec j ∉ cube M := by
    intro t hmem
    have h := mem_cube_iff_abs_le.1 hmem i
    rw [magGerm_update_add_apply] at h
    simp only [hij, ↓reduceIte, hi] at h
    omega
  have hline := peierls_mem_iff_of_line (Λ := cube (M + 1)) (A := A)
    (Function.update s j (-((M : ℤ) + 1))) j m
    (fun t ht ↦ by
      rw [mem_cube_iff_abs_le]
      intro l
      rw [magGerm_update_add_apply]
      split_ifs with h
      · rw [abs_le]
        push_cast
        constructor <;> omega
      · exact mem_cube_iff_abs_le.1 hs l)
    (fun t _ hmem ↦ by
      rcases (magGerm_mem_R.1 (hcut hmem)).2 with h | h
      · exact hnot t h
      · refine hnot (t + 1) ?_
        rw [succ_nsmul, ← add_assoc]
        exact h)
  rw [hend] at hline
  exact hline

/-- Moving a coordinate of a site of `cube (M + 1)` to `-(M + 1)` stays in `cube (M + 1)`. -/
theorem magGerm_update_mem_cube {M : ℕ} {s : Site} (hs : s ∈ cube (M + 1)) (j : Fin 3) :
    Function.update s j (-((M : ℤ) + 1)) ∈ cube (M + 1) := by
  rw [mem_cube_iff_abs_le] at hs ⊢
  intro l
  by_cases h : l = j
  · subst h
    rw [Function.update_self, abs_neg]
    push_cast
    exact (abs_of_nonneg (by positivity)).le
  · rw [Function.update_of_ne h]
    exact hs l

/-- **Shell lemma.** If the edge boundary inside `cube (M + 1)` of a set `A` of sites consists
of bonds touching `cube M`, then `A` contains no site of the shell `cube (M + 1) \ cube M`, or
all of them. -/
theorem magGerm_shell {M : ℕ} {A : Finset Site}
    (hcut : peierlsCut (cube (M + 1)) A ⊆ magGermR M) :
    (∀ s ∈ cube (M + 1) \ cube M, s ∉ A) ∨ cube (M + 1) \ cube M ⊆ A := by
  have key : ∀ s ∈ cube (M + 1) \ cube M,
      (s ∈ A ↔ (fun _ ↦ -((M : ℤ) + 1) : Site) ∈ A) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_sdiff.1 hs
    have hex : ∃ i, |s i| = (M : ℤ) + 1 := by
      by_contra hno
      push Not at hno
      refine hs2 (mem_cube_iff_abs_le.2 fun d ↦ ?_)
      have h1 := mem_cube_iff_abs_le.1 hs1 d
      have h2 := hno d
      push_cast at h1
      omega
    obtain ⟨i, hi⟩ := hex
    have hfin : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
      decide
    obtain ⟨j, k, hji, hki, hkj, hall⟩ := hfin i
    have hc : |(-((M : ℤ) + 1))| = (M : ℤ) + 1 := by
      rw [abs_neg]
      exact abs_of_nonneg (by positivity)
    have hs₁ := magGerm_update_mem_cube hs1 j
    have hs₂ := magGerm_update_mem_cube hs₁ k
    have h1 := magGerm_shell_line hcut hs1 hji.symm hi
    have h2 := magGerm_shell_line (j := k) hcut hs₁ hki.symm
      (by rw [Function.update_of_ne hji.symm]; exact hi)
    have h3 := magGerm_shell_line (i := j) (j := i) hcut hs₂ hji
      (by rw [Function.update_of_ne hkj.symm, Function.update_self]; exact hc)
    have h4 : Function.update (Function.update (Function.update s j (-((M : ℤ) + 1))) k
        (-((M : ℤ) + 1))) i (-((M : ℤ) + 1)) = fun _ ↦ -((M : ℤ) + 1) := by
      ext l
      rcases hall l with rfl | rfl | rfl
      · rw [Function.update_self]
      · rw [Function.update_of_ne hji, Function.update_of_ne hkj.symm, Function.update_self]
      · rw [Function.update_of_ne hki, Function.update_self]
    rw [← h1, ← h2, ← h3, h4]
  by_cases hc : (fun _ ↦ -((M : ℤ) + 1) : Site) ∈ A
  · exact Or.inr fun s hs ↦ (key s hs).2 hc
  · exact Or.inl fun s hs h ↦ hc ((key s hs).1 h)

/-! ### The ray from the origin to the shell -/

/-- The bonds of the segment from `0` to `(M + 1) e₀`. -/
def magGermRay (M : ℕ) : Finset (Site × Fin 3) :=
  (Finset.range (M + 1)).image fun t ↦ ((t • unitVec 0 : Site), (0 : Fin 3))

/-- **Parity along a line.** Along a straight segment of `Λ`, the two ends are on the same side
of `A` iff the segment contains an even number of bonds of the edge boundary of `A`. -/
theorem magGerm_parity_line {Λ A : Finset Site} (q : Site) (d : Fin 3) (m : ℕ)
    (hΛ : ∀ t ≤ m, q + t • unitVec d ∈ Λ) :
    ((q ∈ A ↔ q + m • unitVec d ∈ A) ↔
      Even ((Finset.range m).filter
        (fun t ↦ (q + t • unitVec d, d) ∈ peierlsCut Λ A)).card) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun t ht ↦ hΛ t (by omega))
    have hend : q + m • unitVec d + unitVec d ∈ Λ := by
      have := hΛ (m + 1) le_rfl
      rwa [succ_nsmul, ← add_assoc] at this
    have hb : (q + m • unitVec d, d) ∈ bonds Λ := mem_bonds_iff.2 ⟨hΛ m (by omega), hend⟩
    have hcut : (q + m • unitVec d, d) ∈ peierlsCut Λ A ↔
        ¬ (q + m • unitVec d ∈ A ↔ q + m • unitVec d + unitVec d ∈ A) := by
      rw [mem_peierlsCut]
      simp only [hb, true_and]
    rw [Finset.range_add_one, Finset.filter_insert]
    have hm : m ∉ (Finset.range m).filter
        (fun t ↦ (q + t • unitVec d, d) ∈ peierlsCut Λ A) := by simp
    rw [succ_nsmul, ← add_assoc]
    by_cases hc : (q + m • unitVec d, d) ∈ peierlsCut Λ A
    · simp only [hc, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hm, Nat.even_add_one, ← ih']
      have := hcut.1 hc
      tauto
    · simp only [hc, ↓reduceIte]
      rw [← ih']
      have := hcut.not.1 hc
      push Not at this
      tauto

/-- The number of bonds of a set on the ray, as a count along the segment. -/
theorem magGerm_card_inter_ray (M : ℕ) (γ : Finset (Site × Fin 3)) :
    (γ ∩ magGermRay M).card = ((Finset.range (M + 1)).filter
      (fun t ↦ ((0 : Site) + t • unitVec 0, (0 : Fin 3)) ∈ γ)).card := by
  have hinj : Function.Injective fun t : ℕ ↦ ((t • unitVec 0 : Site), (0 : Fin 3)) := by
    intro t t' h
    have h0 := congrArg (fun b : Site × Fin 3 ↦ b.1 0) h
    simpa [unitVec] using h0
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, magGermRay, Finset.filter_image,
    Finset.card_image_of_injective _ hinj]
  simp only [zero_add]

/-- **The sign rule.** The edge boundary of `A` inside `cube (M + 1)` contains an odd number
of bonds of the ray iff `A` separates `0` from `(M + 1) e₀`. -/
theorem magGerm_odd_ray_iff {M : ℕ} {A : Finset Site} :
    Odd (peierlsCut (cube (M + 1)) A ∩ magGermRay M).card ↔
      ¬ ((0 : Site) ∈ A ↔ (M + 1) • unitVec 0 ∈ A) := by
  have h := magGerm_parity_line (Λ := cube (M + 1)) (A := A) 0 0 (M + 1) (fun t ht ↦ by
    simpa using peierls_axis_mem_cube (n := M + 1) (a := t) (b := 0) ht (by omega))
  rw [magGerm_card_inter_ray, ← Nat.not_even_iff_odd, ← h, zero_add]

/-- For a set `T ⊆ cube M` of minus spins, the number of broken bonds on the ray is odd iff
the spin at the origin is minus. -/
theorem magGerm_odd_ray_iff_zero_mem {M : ℕ} {T : Finset Site} (hT : T ⊆ cube M) :
    Odd (peierlsCut (cube (M + 1)) T ∩ magGermRay M).card ↔ (0 : Site) ∈ T := by
  have hout : (M + 1) • unitVec 0 ∉ T := by
    intro h
    have h1 := mem_cube_iff_abs_le.1 (hT h) 0
    have e : ((M + 1) • unitVec 0 : Site) 0 = (M : ℤ) + 1 := by simp [unitVec]
    rw [e, abs_of_nonneg (by positivity)] at h1
    omega
  rw [magGerm_odd_ray_iff]
  tauto

end Ising3D
