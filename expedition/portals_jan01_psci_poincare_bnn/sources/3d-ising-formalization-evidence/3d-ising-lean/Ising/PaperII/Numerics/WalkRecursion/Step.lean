import Ising.PaperII.Numerics.WalkRecursion.Xi

/-!
# Stage SawT: one level of the recursion (the fold, congruence, step 4)

The fold of `sawT_step` (`SawTDefs.lean`) is analysed once and for all
(`evidence/compnote_2026_12_03/ANCHOR.md`, steps 4 and 8).

* `sawT_visit child P u` is the function folded by `sawT_step` over the six steps, and
  `sawT_prod child P d u` the product it returns: `sawT_step child P d u = z Y^{d u} ·
  sawT_prod child P d u` holds by definition (`sawT_step_eq`).
* `sawT_fold_fst`: the boosts after the fold over a list `l` of steps: a site `v ∉ P ∪ {u}` has
  received one boost for each occurrence of `v - u` in `l`.
* `sawT_prod_zero`, `sawT_step_zero`: with children that vanish, the product is one.
* `sawT_prod_congr`, `sawT_step_congr`, `sawT_step_congr_all` (step 8): children that agree
  through order `z^r` at the neighbours visited give products that agree through order `z^r`
  and steps that agree through order `z^{r+1}`.
* `sawT_prod_ratio`, `sawT_step_ratio` (**step 4, telescoping**): if the six neighbours of `u`
  lie in `V`, one level of the recursion applied to the exact occupation ratios of the region
  `V ∖ (P ∪ {u})` returns the exact occupation ratio of `u` in `V ∖ P`:
  `𝓡_W(u; d) = z Y^{d u} ∏_i (1 + Y 𝓡_{W∖u}(u_i; d_{i-1}))/(1 + 𝓡_{W∖u}(u_i; d_{i-1}))`,
  `W = V ∖ P`, the neighbours `u_i ∈ W∖u` in the order of `sawT_dirs` and
  `d_i = d + 1_{u_1} + ⋯ + 1_{u_i}`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### The fold -/

/-- The function folded by `sawT_step` over the six lattice steps: a neighbour `u + δ` in
`P ∪ {u}` is skipped; otherwise the product is multiplied by the factor of the child's value
at `u + δ` for the current boosts, and `u + δ` then receives one more boost. -/
def sawT_visit (child : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧) (P : Finset Site)
    (u : Site) (st : (Site → ℕ) × (ℤ[X])⟦X⟧) (δ : Site) : (Site → ℕ) × (ℤ[X])⟦X⟧ :=
  if u + δ ∈ insert u P then st
  else (Function.update st.1 (u + δ) (st.1 (u + δ) + 1),
    st.2 * sawT_factor (child (insert u P) st.1 (u + δ)))

/-- The product `∏_i (1 + Y R_i)/(1 + R_i)` over the visited neighbours computed by one level
of the recursion. -/
def sawT_prod (child : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧) (P : Finset Site)
    (d : Site → ℕ) (u : Site) : (ℤ[X])⟦X⟧ :=
  (sawT_dirs.foldl (sawT_visit child P u) (d, 1)).2

/-- One level of the recursion is the activity of the site times the product over the visited
neighbours (by definition). -/
theorem sawT_step_eq (child : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧) (P : Finset Site)
    (d : Site → ℕ) (u : Site) :
    sawT_step child P d u = sawT_act (d u) * sawT_prod child P d u := rfl

/-- A neighbour in `P ∪ {u}` is skipped. -/
theorem sawT_visit_of_mem (child : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    {P : Finset Site} {u δ : Site} (st : (Site → ℕ) × (ℤ[X])⟦X⟧) (h : u + δ ∈ insert u P) :
    sawT_visit child P u st δ = st := by
  simp only [sawT_visit, h, ↓reduceIte]

/-- A neighbour outside `P ∪ {u}` is visited. -/
theorem sawT_visit_of_notMem (child : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    {P : Finset Site} {u δ : Site} (st : (Site → ℕ) × (ℤ[X])⟦X⟧) (h : u + δ ∉ insert u P) :
    sawT_visit child P u st δ = (Function.update st.1 (u + δ) (st.1 (u + δ) + 1),
      st.2 * sawT_factor (child (insert u P) st.1 (u + δ))) := by
  simp only [sawT_visit, h, ↓reduceIte]

/-- **The boosts after a fold.** After the fold over a list `l` of steps, a site of `P ∪ {u}`
has its initial boost, and a site `v ∉ P ∪ {u}` has received one boost for each occurrence of
`v - u` in `l`. -/
theorem sawT_fold_fst (child : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧) (P : Finset Site)
    (u : Site) : ∀ (l : List Site) (st : (Site → ℕ) × (ℤ[X])⟦X⟧) (v : Site),
      (l.foldl (sawT_visit child P u) st).1 v =
        st.1 v + if v ∈ insert u P then 0 else l.count (v - u)
  | [], st, v => by simp
  | δ :: l, st, v => by
    rw [List.foldl_cons, sawT_fold_fst child P u l _ v, List.count_cons]
    by_cases hmem : u + δ ∈ insert u P
    · rw [sawT_visit_of_mem child st hmem]
      by_cases hv : v ∈ insert u P
      · simp only [hv, ↓reduceIte]
      · have hne : δ ≠ v - u := by
          rintro rfl
          exact hv (by simpa using hmem)
        simp [hv, hne]
    · rw [sawT_visit_of_notMem child st hmem]
      by_cases hv : v ∈ insert u P
      · have hne : v ≠ u + δ := by
          rintro rfl
          exact hmem hv
        simp only [hv, ↓reduceIte, add_zero]
        exact Function.update_of_ne hne _ _
      · by_cases hvδ : v = u + δ
        · subst hvδ
          simp [hv]
          ring
        · have hne : δ ≠ v - u := by
            rintro rfl
            exact hvδ (by simp)
          simp [hv, hne, Function.update_of_ne hvδ]

/-! ### Children that vanish -/

/-- With children that vanish, every factor is one and the product is one. -/
theorem sawT_prod_zero (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_prod (fun _ _ _ ↦ 0) P d u = 1 := by
  rw [sawT_prod]
  refine sawT_foldl_inv (fun st : (Site → ℕ) × (ℤ[X])⟦X⟧ ↦ st.2 = 1) _ sawT_dirs (d, 1) rfl
    fun δ _ st hst ↦ ?_
  by_cases h : u + δ ∈ insert u P
  · rw [sawT_visit_of_mem _ st h]
    exact hst
  · rw [sawT_visit_of_notMem _ st h]
    show st.2 * sawT_factor 0 = 1
    rw [sawT_factor_zero, mul_one, hst]

/-- With children that vanish, one level of the recursion returns the activity `z Y^{d u}` of
the site. -/
theorem sawT_step_zero (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_step (fun _ _ _ ↦ 0) P d u = sawT_act (d u) := by
  rw [sawT_step_eq, sawT_prod_zero, mul_one]

/-! ### Congruence (step 8) -/

/-- **Congruence of the product.** If two children agree through order `z^r` at every visited
neighbour of `u` (for the removed set `P ∪ {u}` and all boosts), the two products agree
through order `z^r`. -/
theorem sawT_prod_congr (r : ℕ) (child child' : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    (P : Finset Site) (d : Site → ℕ) (u : Site)
    (h : ∀ δ ∈ sawT_dirs, u + δ ∉ insert u P → ∀ e : Site → ℕ, ∀ k ≤ r,
      PowerSeries.coeff k (child (insert u P) e (u + δ)) =
        PowerSeries.coeff k (child' (insert u P) e (u + δ))) :
    ∀ k ≤ r, PowerSeries.coeff k (sawT_prod child P d u) =
      PowerSeries.coeff k (sawT_prod child' P d u) := by
  have key := sawT_foldl_rel
    (fun st st' : (Site → ℕ) × (ℤ[X])⟦X⟧ ↦ st.1 = st'.1 ∧
      ∀ k ≤ r, PowerSeries.coeff k st.2 = PowerSeries.coeff k st'.2)
    (sawT_visit child P u) (sawT_visit child' P u) sawT_dirs (d, 1) (d, 1)
    ⟨rfl, fun _ _ ↦ rfl⟩ ?_
  · exact key.2
  · rintro δ hδ ⟨e, p⟩ ⟨e', p'⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1
    by_cases hmem : u + δ ∈ insert u P
    · rw [sawT_visit_of_mem _ _ hmem, sawT_visit_of_mem _ _ hmem]
      exact ⟨rfl, h2⟩
    · rw [sawT_visit_of_notMem _ _ hmem, sawT_visit_of_notMem _ _ hmem]
      exact ⟨rfl, sawT_mul_congr r h2 (sawT_factor_congr r (h δ hδ hmem e))⟩

/-- **Congruence of one level (step 8).** If two children agree through order `z^r` at every
visited neighbour of `u` (for the removed set `P ∪ {u}` and all boosts), the two steps agree
through order `z^{r+1}`. -/
theorem sawT_step_congr (r : ℕ) (child child' : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    (P : Finset Site) (d : Site → ℕ) (u : Site)
    (h : ∀ δ ∈ sawT_dirs, u + δ ∉ insert u P → ∀ e : Site → ℕ, ∀ k ≤ r,
      PowerSeries.coeff k (child (insert u P) e (u + δ)) =
        PowerSeries.coeff k (child' (insert u P) e (u + δ))) :
    ∀ k ≤ r + 1, PowerSeries.coeff k (sawT_step child P d u) =
      PowerSeries.coeff k (sawT_step child' P d u) := by
  rw [sawT_step_eq, sawT_step_eq]
  exact sawT_act_mul_congr (d u) r (sawT_prod_congr r child child' P d u h)

/-- **Congruence of one level, global form (step 8).** Children that agree in all coefficients
of index at most `r` at all arguments give steps that agree in all coefficients of index at
most `r + 1`. -/
theorem sawT_step_congr_all (r : ℕ)
    (child child' : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    (h : ∀ (Q : Finset Site) (e : Site → ℕ) (v : Site), ∀ k ≤ r,
      PowerSeries.coeff k (child Q e v) = PowerSeries.coeff k (child' Q e v))
    (P : Finset Site) (d : Site → ℕ) (u : Site) :
    ∀ k ≤ r + 1, PowerSeries.coeff k (sawT_step child P d u) =
      PowerSeries.coeff k (sawT_step child' P d u) :=
  sawT_step_congr r child child' P d u fun δ _ _ e ↦ h (insert u P) e (u + δ)

/-! ### Step 4: telescoping -/

/-- **Step 4 (telescoping), cleared of the denominator.** If the six neighbours of `u` lie in
`V`, the product computed from the exact occupation ratios of `W' = V ∖ (P ∪ {u})` is
`Ξ_{W'}(d + 1_{N(u)}) / Ξ_{W'}(d)`. -/
theorem sawT_prod_ratio (V P : Finset Site) (d : Site → ℕ) (u : Site)
    (hnb : ∀ δ ∈ sawT_dirs, u + δ ∈ V) :
    sawT_prod (fun Q e v ↦ sawT_ratio (V \ Q) e v) P d u * sawT_Xi (V \ insert u P) d =
      sawT_Xi (V \ insert u P) (sawT_nb u d) := by
  rw [sawT_prod]
  have key := sawT_foldl_inv
    (fun st : (Site → ℕ) × (ℤ[X])⟦X⟧ ↦
      st.2 * sawT_Xi (V \ insert u P) d = sawT_Xi (V \ insert u P) st.1)
    (sawT_visit (fun Q e v ↦ sawT_ratio (V \ Q) e v) P u) sawT_dirs (d, 1) (one_mul _) ?_
  · rw [key]
    refine sawT_Xi_congr fun v hv ↦ ?_
    have hv' : v ∉ insert u P := (Finset.mem_sdiff.1 hv).2
    rw [sawT_fold_fst, sawT_nb_apply]
    simp only [hv', ↓reduceIte]
  · intro δ hδ st hst
    by_cases hmem : u + δ ∈ insert u P
    · rw [sawT_visit_of_mem _ st hmem]
      exact hst
    · rw [sawT_visit_of_notMem _ st hmem]
      have hW : u + δ ∈ V \ insert u P := Finset.mem_sdiff.2 ⟨hnb δ hδ, hmem⟩
      show st.2 * sawT_factor (sawT_ratio (V \ insert u P) st.1 (u + δ)) *
        sawT_Xi (V \ insert u P) d =
          sawT_Xi (V \ insert u P) (Function.update st.1 (u + δ) (st.1 (u + δ) + 1))
      rw [sawT_Xi_boost _ st.1 (u + δ) hW, ← hst]
      ring

/-- **Step 4 (telescoping).** If the six neighbours of `u` lie in `V`, one level of the
recursion applied to the exact occupation ratios `(Q, e, v) ↦ 𝓡_{V∖Q}(v; e)` returns the exact
occupation ratio `𝓡_{V∖P}(u; d)`. -/
theorem sawT_step_ratio (V P : Finset Site) (d : Site → ℕ) (u : Site)
    (hnb : ∀ δ ∈ sawT_dirs, u + δ ∈ V) :
    sawT_step (fun Q e v ↦ sawT_ratio (V \ Q) e v) P d u = sawT_ratio (V \ P) d u := by
  have h := sawT_prod_ratio V P d u hnb
  have hW : (V \ P).erase u = V \ insert u P := (Finset.sdiff_insert V P u).symm
  rw [sawT_step_eq, sawT_ratio, hW, ← h, mul_assoc, mul_assoc, sawT_Xi_mul_inv, mul_one]

end

end Ising3D
