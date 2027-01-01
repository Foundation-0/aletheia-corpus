import Ising.PaperII.Numerics.WalkRecursion.Trunc

/-!
# Stage SawT: the facts that justify a cache (step 9)

`evidence/compnote_2026_12_03/ANCHOR.md`, step 9. A value of the recursion may be reused
whenever the pattern of removed sites and boosts in the ball of radius `r - 1` about the
current site, seen from that site, is the same. Three facts, each for the exact recursion
`sawT_R` and for the recursion as run `sawT_Rt`:

* **locality** (`sawT_R_congr`, `sawT_R_local`, `sawT_Rt_congr`, `sawT_Rt_local`): the value
  with budget `r` at `u` only reads which sites of `ball(u, r - 1)` are removed, the boost of
  `u`, and the boosts of the sites of that ball that are not removed. The statements hold for
  every `r` with the truncated subtraction `r - 1`; at `r = 0` the value is zero whatever the
  arguments, and at `r = 1` it is the activity `z Y^{d u}`, which reads `d u` only.
* **translation** (`sawT_R_translate`, `sawT_Rt_translate`): the value is invariant under a
  common translation of the removed set, the boosts and the site.
* **boost of the site** (`sawT_R_boost`, `sawT_Rt_boost`): the boost of the current site only
  contributes the factor `Y^{d u}`.

They follow from the corresponding facts for one level of the recursion with arbitrary
children (`sawT_prod_local`, `sawT_step_local`, `sawT_prod_translate`, `sawT_step_translate`,
`sawT_step_boost`), by induction on the budget.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### Locality of one level -/

/-- **Locality of the product.** Let `B` be a set of sites containing the six neighbours of
`u`. If `P` and `P'` have the same elements in `B`, the boosts `d` and `d'` agree on
`B ∖ (P ∪ {u})`, and the children agree at the visited neighbours whenever their boosts agree
on `B ∖ (P ∪ {u})`, then the two products are equal. -/
theorem sawT_prod_local (child child' : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    (P P' : Finset Site) (d d' : Site → ℕ) (u : Site) (B : Site → Prop)
    (hB : ∀ δ ∈ sawT_dirs, B (u + δ))
    (hP : ∀ x, B x → (x ∈ P ↔ x ∈ P'))
    (hd : ∀ x, B x → x ∉ insert u P → d x = d' x)
    (hchild : ∀ δ ∈ sawT_dirs, u + δ ∉ insert u P → ∀ e e' : Site → ℕ,
      (∀ x, B x → x ∉ insert u P → e x = e' x) →
      child (insert u P) e (u + δ) = child' (insert u P') e' (u + δ)) :
    sawT_prod child P d u = sawT_prod child' P' d' u := by
  rw [sawT_prod, sawT_prod]
  have key := sawT_foldl_rel
    (fun st st' : (Site → ℕ) × (ℤ[X])⟦X⟧ ↦
      (∀ x, B x → x ∉ insert u P → st.1 x = st'.1 x) ∧ st.2 = st'.2)
    (sawT_visit child P u) (sawT_visit child' P' u) sawT_dirs (d, 1) (d', 1) ⟨hd, rfl⟩ ?_
  · exact key.2
  · rintro δ hδ ⟨e, p⟩ ⟨e', p'⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h2
    have hiff : u + δ ∈ insert u P ↔ u + δ ∈ insert u P' := by
      rw [Finset.mem_insert, Finset.mem_insert, hP _ (hB δ hδ)]
    by_cases hmem : u + δ ∈ insert u P
    · rw [sawT_visit_of_mem _ _ hmem, sawT_visit_of_mem _ _ (hiff.1 hmem)]
      exact ⟨h1, rfl⟩
    · rw [sawT_visit_of_notMem _ _ hmem, sawT_visit_of_notMem _ _ fun h ↦ hmem (hiff.2 h)]
      refine ⟨fun x hx hxP ↦ ?_, ?_⟩
      · show Function.update e (u + δ) (e (u + δ) + 1) x =
          Function.update e' (u + δ) (e' (u + δ) + 1) x
        rw [Function.update_apply, Function.update_apply, h1 x hx hxP,
          h1 (u + δ) (hB δ hδ) hmem]
      · show p * sawT_factor (child (insert u P) e (u + δ)) =
          p * sawT_factor (child' (insert u P') e' (u + δ))
        rw [hchild δ hδ hmem e e' h1]

/-- **Locality of one level.** If the children with budget `s + 1` only read the removed sites
of `ball(v, s)`, the boost of `v` and the boosts of the sites of `ball(v, s)` that are not
removed, then one level of the recursion at `u` only reads the removed sites of
`ball(u, s + 1)`, the boost of `u` and the boosts of the sites of `ball(u, s + 1)` that are
not removed. -/
theorem sawT_step_local (s : ℕ) (child child' : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    (hchild : ∀ (Q Q' : Finset Site) (e e' : Site → ℕ) (v : Site),
      (∀ x ∈ exAH_ball v s, (x ∈ Q ↔ x ∈ Q')) →
      (∀ x ∈ exAH_ball v s, x ∉ Q → e x = e' x) → e v = e' v → child Q e v = child' Q' e' v)
    (P P' : Finset Site) (d d' : Site → ℕ) (u : Site)
    (hP : ∀ x ∈ exAH_ball u (s + 1), (x ∈ P ↔ x ∈ P'))
    (hd : ∀ x ∈ exAH_ball u (s + 1), x ∉ P → d x = d' x) (hu : d u = d' u) :
    sawT_step child P d u = sawT_step child' P' d' u := by
  rw [sawT_step_eq, sawT_step_eq, hu]
  refine congrArg (sawT_act (d' u) * ·) ?_
  refine sawT_prod_local child child' P P' d d' u (fun x ↦ x ∈ exAH_ball u (s + 1))
    (fun δ hδ ↦ sawT_nbr_mem_ball u hδ s) hP
    (fun x hx hxP ↦ hd x hx fun h ↦ hxP (Finset.mem_insert_of_mem h)) ?_
  intro δ hδ hmem e e' he
  have hsub := sawT_ball_step u hδ s
  refine hchild (insert u P) (insert u P') e e' (u + δ) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_insert, hP x (hsub hx)]
  · exact fun x hx hxP ↦ he x (hsub hx) hxP
  · exact he (u + δ) (sawT_nbr_mem_ball u hδ s) hmem

/-! ### Locality of the recursion -/

/-- **Locality, sharp form.** The recursion with budget `r` at `u` only reads which sites of
`ball(u, r - 1)` are removed, the boost of `u`, and the boosts of the sites of that ball that
are not removed. -/
theorem sawT_R_congr (r : ℕ) :
    ∀ (P P' : Finset Site) (d d' : Site → ℕ) (u : Site),
      (∀ x ∈ exAH_ball u (r - 1), (x ∈ P ↔ x ∈ P')) →
      (∀ x ∈ exAH_ball u (r - 1), x ∉ P → d x = d' x) → d u = d' u →
      sawT_R r P d u = sawT_R r P' d' u := by
  induction r with
  | zero =>
    intros
    rfl
  | succ r ih =>
    intro P P' d d' u hP hd hu
    rw [Nat.add_sub_cancel] at hP hd
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      rw [sawT_R_one, sawT_R_one, hu]
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel] at ih
      exact sawT_step_local s _ _ ih P P' d d' u hP hd hu

/-- **Locality (step 9).** If `P` and `P'` have the same elements in `ball(u, r - 1)` and the
boosts `d`, `d'` agree on `ball(u, r - 1)`, then `sawT_R r P d u = sawT_R r P' d' u`. (For
every `r`, with the truncated subtraction: at `r = 0` both sides are zero whatever the
arguments, and at `r = 1` both are the activity of `u`.) -/
theorem sawT_R_local (r : ℕ) (P P' : Finset Site) (d d' : Site → ℕ) (u : Site)
    (hP : ∀ x ∈ exAH_ball u (r - 1), (x ∈ P ↔ x ∈ P'))
    (hd : ∀ x ∈ exAH_ball u (r - 1), d x = d' x) :
    sawT_R r P d u = sawT_R r P' d' u :=
  sawT_R_congr r P P' d d' u hP (fun x hx _ ↦ hd x hx) (hd u (exAH_self_mem_ball u (r - 1)))

/-- **Locality of the recursion as run, sharp form.** The truncated recursion with budget `r`
at `u` only reads which sites of `ball(u, r - 1)` are removed, the boost of `u`, and the
boosts of the sites of that ball that are not removed. -/
theorem sawT_Rt_congr (r : ℕ) :
    ∀ (P P' : Finset Site) (d d' : Site → ℕ) (u : Site),
      (∀ x ∈ exAH_ball u (r - 1), (x ∈ P ↔ x ∈ P')) →
      (∀ x ∈ exAH_ball u (r - 1), x ∉ P → d x = d' x) → d u = d' u →
      sawT_Rt r P d u = sawT_Rt r P' d' u := by
  induction r with
  | zero =>
    intros
    rfl
  | succ r ih =>
    intro P P' d d' u hP hd hu
    rw [Nat.add_sub_cancel] at hP hd
    rw [sawT_Rt_succ, sawT_Rt_succ]
    refine congrArg (sawT_cut (r + 2)) ?_
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h0 : sawT_Rt 0 = fun _ _ _ ↦ 0 := rfl
      rw [h0, sawT_step_zero, sawT_step_zero, hu]
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel] at ih
      exact sawT_step_local s _ _ ih P P' d d' u hP hd hu

/-- **Locality of the recursion as run (step 9).** If `P` and `P'` have the same elements in
`ball(u, r - 1)` and the boosts `d`, `d'` agree on `ball(u, r - 1)`, then
`sawT_Rt r P d u = sawT_Rt r P' d' u`. -/
theorem sawT_Rt_local (r : ℕ) (P P' : Finset Site) (d d' : Site → ℕ) (u : Site)
    (hP : ∀ x ∈ exAH_ball u (r - 1), (x ∈ P ↔ x ∈ P'))
    (hd : ∀ x ∈ exAH_ball u (r - 1), d x = d' x) :
    sawT_Rt r P d u = sawT_Rt r P' d' u :=
  sawT_Rt_congr r P P' d d' u hP (fun x hx _ ↦ hd x hx) (hd u (exAH_self_mem_ball u (r - 1)))

/-! ### Translation -/

/-- **Translation of the product.** If the children are invariant under the translation by
`a`, so is the product computed by one level of the recursion. -/
theorem sawT_prod_translate (child child' : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    (a : Site)
    (hchild : ∀ (Q : Finset Site) (e : Site → ℕ) (v : Site),
      child' (Q.image (· + a)) (fun x ↦ e (x - a)) (v + a) = child Q e v)
    (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_prod child' (P.image (· + a)) (fun x ↦ d (x - a)) (u + a) = sawT_prod child P d u := by
  rw [sawT_prod, sawT_prod]
  have hins : insert (u + a) (P.image (· + a)) = (insert u P).image (· + a) :=
    (Finset.image_insert _ _ _).symm
  have hmemiff : ∀ δ : Site,
      u + a + δ ∈ insert (u + a) (P.image (· + a)) ↔ u + δ ∈ insert u P := by
    intro δ
    rw [hins, add_right_comm]
    exact (add_left_injective a).mem_finset_image
  have key := sawT_foldl_rel
    (fun st' st : (Site → ℕ) × (ℤ[X])⟦X⟧ ↦ st'.1 = (fun x ↦ st.1 (x - a)) ∧ st'.2 = st.2)
    (sawT_visit child' (P.image (· + a)) (u + a)) (sawT_visit child P u) sawT_dirs
    (fun x ↦ d (x - a), 1) (d, 1) ⟨rfl, rfl⟩ ?_
  · exact key.2
  · rintro δ - ⟨e', p'⟩ ⟨e, p⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    by_cases hmem : u + δ ∈ insert u P
    · rw [sawT_visit_of_mem _ _ hmem, sawT_visit_of_mem _ _ ((hmemiff δ).2 hmem)]
      exact ⟨rfl, rfl⟩
    · rw [sawT_visit_of_notMem _ _ hmem,
        sawT_visit_of_notMem _ _ fun h ↦ hmem ((hmemiff δ).1 h)]
      have e1 : u + a + δ - a = u + δ := by abel
      refine ⟨?_, ?_⟩
      · funext x
        have e2 : x = u + a + δ ↔ x - a = u + δ := by
          rw [sub_eq_iff_eq_add, add_right_comm]
        simp only [Function.update_apply, e1, e2]
      · show p' * sawT_factor (child' (insert (u + a) (P.image (· + a))) (fun x ↦ e (x - a))
          (u + a + δ)) = p' * sawT_factor (child (insert u P) e (u + δ))
        rw [hins, add_right_comm u a δ, hchild]

/-- **Translation of one level.** If the children are invariant under the translation by `a`,
so is one level of the recursion. -/
theorem sawT_step_translate (child child' : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    (a : Site)
    (hchild : ∀ (Q : Finset Site) (e : Site → ℕ) (v : Site),
      child' (Q.image (· + a)) (fun x ↦ e (x - a)) (v + a) = child Q e v)
    (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_step child' (P.image (· + a)) (fun x ↦ d (x - a)) (u + a) = sawT_step child P d u := by
  rw [sawT_step_eq, sawT_step_eq, sawT_prod_translate child child' a hchild P d u,
    add_sub_cancel_right]

/-- **Translation invariance (step 9).** Translating the removed set, the boosts and the site
by `a` does not change the value of the recursion. -/
theorem sawT_R_translate (r : ℕ) (a : Site) :
    ∀ (P : Finset Site) (d : Site → ℕ) (u : Site),
      sawT_R r (P.image (· + a)) (fun x ↦ d (x - a)) (u + a) = sawT_R r P d u := by
  induction r with
  | zero =>
    intros
    rfl
  | succ r ih =>
    intro P d u
    rw [sawT_R_succ, sawT_R_succ]
    exact sawT_step_translate _ _ a ih P d u

/-- **Translation invariance of the recursion as run (step 9).** -/
theorem sawT_Rt_translate (r : ℕ) (a : Site) :
    ∀ (P : Finset Site) (d : Site → ℕ) (u : Site),
      sawT_Rt r (P.image (· + a)) (fun x ↦ d (x - a)) (u + a) = sawT_Rt r P d u := by
  induction r with
  | zero =>
    intros
    rfl
  | succ r ih =>
    intro P d u
    rw [sawT_Rt_succ, sawT_Rt_succ, sawT_step_translate _ _ a ih P d u]

/-! ### The boost of the current site -/

/-- **The boost of the site, one level.** If the children at the visited neighbours do not
read the boosts on `P ∪ {u}`, then the boost of `u` only contributes the factor `Y^{d u}`. -/
theorem sawT_step_boost (child : Finset Site → (Site → ℕ) → Site → (ℤ[X])⟦X⟧)
    (P : Finset Site) (d : Site → ℕ) (u : Site)
    (hchild : ∀ δ ∈ sawT_dirs, u + δ ∉ insert u P → ∀ e e' : Site → ℕ,
      (∀ x, x ∉ insert u P → e x = e' x) →
      child (insert u P) e (u + δ) = child (insert u P) e' (u + δ)) :
    sawT_step child P d u =
      PowerSeries.C ((X : ℤ[X]) ^ d u) * sawT_step child P (Function.update d u 0) u := by
  rw [sawT_step_eq, sawT_step_eq, Function.update_self, sawT_act_eq (d u), mul_assoc]
  refine congrArg (fun F ↦ PowerSeries.C ((X : ℤ[X]) ^ d u) * (sawT_act 0 * F)) ?_
  refine sawT_prod_local child child P P d _ u (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun _ _ ↦ Iff.rfl) (fun x _ hx ↦ ?_) fun δ hδ hmem e e' he ↦
      hchild δ hδ hmem e e' fun x hx ↦ he x trivial hx
  have hxu : x ≠ u := fun h ↦ hx (h ▸ Finset.mem_insert_self u P)
  exact (Function.update_of_ne hxu 0 d).symm

/-- **The boost of the site (step 9).** `sawT_R r P d u = Y^{d u} · sawT_R r P d₀ u`, where
`d₀` is `d` with the boost of `u` set to zero. -/
theorem sawT_R_boost (r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_R r P d u =
      PowerSeries.C ((X : ℤ[X]) ^ d u) * sawT_R r P (Function.update d u 0) u := by
  cases r with
  | zero => rw [sawT_R_zero, sawT_R_zero, mul_zero]
  | succ r =>
    rw [sawT_R_succ, sawT_R_succ]
    refine sawT_step_boost _ P d u fun δ _ hmem e e' he ↦ ?_
    exact sawT_R_congr r _ _ e e' (u + δ) (fun _ _ ↦ Iff.rfl) (fun x _ hx ↦ he x hx)
      (he _ hmem)

/-- **The boost of the site, recursion as run (step 9).**
`sawT_Rt r P d u = Y^{d u} · sawT_Rt r P d₀ u`, where `d₀` is `d` with the boost of `u` set to
zero. -/
theorem sawT_Rt_boost (r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_Rt r P d u =
      PowerSeries.C ((X : ℤ[X]) ^ d u) * sawT_Rt r P (Function.update d u 0) u := by
  cases r with
  | zero => rw [sawT_Rt_zero, sawT_Rt_zero, mul_zero]
  | succ r =>
    rw [sawT_Rt_succ, sawT_Rt_succ, ← sawT_cut_C_mul]
    refine congrArg (sawT_cut (r + 2)) ?_
    refine sawT_step_boost _ P d u fun δ _ hmem e e' he ↦ ?_
    exact sawT_Rt_congr r _ _ e e' (u + δ) (fun _ _ ↦ Iff.rfl) (fun x _ hx ↦ he x hx)
      (he _ hmem)

end

end Ising3D
