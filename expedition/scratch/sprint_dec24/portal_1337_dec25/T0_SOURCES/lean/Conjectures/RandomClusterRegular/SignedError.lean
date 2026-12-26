import Conjectures.RandomClusterRegular.SignedForest

/-!
# Section 3 of `signed.md`: the signed reconnection error
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w c z : ℝ} {U S I0 : Finset (Fin n)} {E C D Es : Finset (Sym2 (Fin n))}
  {v : Fin n} {M L : ℕ}

/-- The factor with a general coefficient on the set of marks of a component. -/
def fg (z : ℝ) (I0 : Finset (Fin n)) (γ : Finset (Fin n) → ℝ) (X : Finset (Fin n)) : ℝ :=
  1 + γ (X ∩ I0) * z ^ X.card

noncomputable def Zγ (w z : ℝ) (I0 : Finset (Fin n)) (γ : Finset (Fin n) → ℝ)
    (U : Finset (Fin n)) (E C : Finset (Sym2 (Fin n))) : ℝ := Zg w (fg z I0 γ) U E C

/-- All marks pinned. -/
def pin (z : ℝ) (I0 : Finset (Fin n)) : Fin n → ℝ := tJ z I0 (fun _ => 1) ∅

lemma pin_apply (x : Fin n) : pin z I0 x = if x ∈ I0 then 0 else z := by simp [pin, tJ]

/-- Partial partitions of the marks. -/
noncomputable def PP (I : Finset (Fin n)) : Finset (Finset (Finset (Fin n))) :=
  I.powerset.powerset.filter fun π => (∀ S ∈ π, S.Nonempty) ∧
    ∀ S ∈ π, ∀ T ∈ π, ∀ x ∈ S, x ∈ T → S = T

/-- The components of `D` which contain a mark. -/
noncomputable def mk_comps (D : Finset (Sym2 (Fin n))) (U I0 : Finset (Fin n)) :
    Finset (Finset (Fin n)) := (comps D U).filter fun X => (X ∩ I0).Nonempty

/-- The trace condition. -/
def Good3 (D : Finset (Sym2 (Fin n))) (U I0 : Finset (Fin n)) (π : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ π, ∃ X ∈ comps D U, X ∩ I0 = S

lemma comps_eq_of_mem {D : Finset (Sym2 (Fin n))} {X Y : Finset (Fin n)} (hX : X ∈ comps D U)
    (hY : Y ∈ comps D U) {x : Fin n} (h1 : x ∈ X) (h2 : x ∈ Y) : X = Y := by
  exact (comp_of_mem_comps hX h1).trans (comp_of_mem_comps hY h2).symm

lemma comps_sub {D : Finset (Sym2 (Fin n))} (hw : Wf U D) {X : Finset (Fin n)}
    (hX : X ∈ comps D U) : X ⊆ U := by
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
  exact comp_sub hw.closed hx

/-- Sums over families of marked components are sums over partial partitions. -/
lemma sum_marked {D : Finset (Sym2 (Fin n))} (hw : Wf U D) (F : Finset (Finset (Fin n)) → ℝ) :
    ∑ Q ∈ (mk_comps D U I0).powerset, F (Q.image (· ∩ I0)) * ∏ X ∈ Q, z ^ X.card
      = ∑ π ∈ PP (I0 ∩ U), if Good3 D U I0 π then
          F π * ∏ X ∈ (comps D U).filter (fun X => X ∩ I0 ∈ π), z ^ X.card else 0 := by
  rw [← sum_filter]
  have back : ∀ Q ∈ (mk_comps D U I0).powerset,
      (comps D U).filter (fun X => X ∩ I0 ∈ Q.image (· ∩ I0)) = Q := by
    intro Q hQ
    rw [mem_powerset] at hQ
    ext X
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hX, Y, hY, e⟩
      obtain ⟨hY', ⟨x, hx⟩⟩ := mem_filter.1 (hQ hY)
      have : Y = X := comps_eq_of_mem hY' hX (mem_inter.1 hx).1 (mem_inter.1 (e ▸ hx)).1
      exact this ▸ hY
    · intro hX
      exact ⟨(mem_filter.1 (hQ hX)).1, X, hX, rfl⟩
  have img : ∀ π ∈ (PP (I0 ∩ U)).filter (Good3 D U I0),
      ((comps D U).filter (fun X => X ∩ I0 ∈ π)).image (· ∩ I0) = π := by
    intro π hπ
    obtain ⟨_, good⟩ := mem_filter.1 hπ
    ext S
    rw [mem_image]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact (mem_filter.1 hX).2
    · intro hS
      obtain ⟨X, hX, e⟩ := good S hS
      exact ⟨X, mem_filter.2 ⟨hX, e ▸ hS⟩, e⟩
  refine sum_nbij' (fun Q => Q.image (· ∩ I0))
    (fun π => (comps D U).filter (fun X => X ∩ I0 ∈ π)) ?_ ?_ back img ?_
  · intro Q hQ
    have hQ' := mem_powerset.1 hQ
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 fun S hS => ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨X, hX, rfl⟩ := mem_image.1 hS
      have hX' := (mem_filter.1 (hQ' hX)).1
      exact mem_powerset.2 (subset_inter inter_subset_right
        (inter_subset_left.trans (comps_sub hw hX')))
    · intro S hS
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hS
      exact (mem_filter.1 (hQ' hX)).2
    · intro S hS T hT x xS xT
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hS
      obtain ⟨Y, hY, rfl⟩ := mem_image.1 hT
      rw [comps_eq_of_mem (mem_filter.1 (hQ' hX)).1 (mem_filter.1 (hQ' hY)).1
        (mem_inter.1 xS).1 (mem_inter.1 xT).1]
    · intro S hS
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hS
      exact ⟨X, (mem_filter.1 (hQ' hX)).1, rfl⟩
  · intro π hπ
    obtain ⟨hP, _⟩ := mem_filter.1 hπ
    refine mem_powerset.2 fun X hX => ?_
    obtain ⟨hX, hm⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨hX, (mem_filter.1 hP).2.1 _ hm⟩
  · intro Q hQ
    rw [back Q hQ]

/-- The part of the product from the components without marks. -/
noncomputable def um (c z : ℝ) (D : Finset (Sym2 (Fin n))) (U I0 : Finset (Fin n)) : ℝ :=
  ∏ X ∈ (comps D U).filter (fun X => ¬ (X ∩ I0).Nonempty), (1 + c * z ^ X.card)

/-- The coefficient of a partial partition. -/
noncomputable def Dco (w c z : ℝ) (I0 U : Finset (Fin n)) (E C : Finset (Sym2 (Fin n)))
    (π : Finset (Finset (Fin n))) : ℝ :=
  ∑ A ∈ E.powerset, if Good3 (A ∪ C) U I0 π then
    w ^ A.card * um c z (A ∪ C) U I0 *
      ∏ X ∈ (comps (A ∪ C) U).filter (fun X => X ∩ I0 ∈ π), z ^ X.card else 0

lemma Zγ_expand (hw : Wf U (E ∪ C)) {γ : Finset (Fin n) → ℝ} (g0 : γ ∅ = c) :
    Zγ w z I0 γ U E C
      = ∑ π ∈ PP (I0 ∩ U), (∏ S ∈ π, γ S) * Dco w c z I0 U E C π := by
  unfold Zγ Zg Dco
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  have wA : Wf U (A ∪ C) := hw.mono (union_subset_union (mem_powerset.1 hA) (Subset.refl _))
  have split : ∏ X ∈ comps (A ∪ C) U, fg z I0 γ X
      = um c z (A ∪ C) U I0 * ∏ X ∈ mk_comps (A ∪ C) U I0, (γ (X ∩ I0) * z ^ X.card + 1) := by
    rw [← prod_filter_mul_prod_filter_not (comps (A ∪ C) U) (fun X => (X ∩ I0).Nonempty),
      mul_comm]
    congr 1
    · refine prod_congr rfl fun X hX => ?_
      rw [fg, not_nonempty_iff_eq_empty.1 (mem_filter.1 hX).2, g0]
    · exact prod_congr rfl fun X _ => add_comm _ _
  have prodQ : ∀ Q ∈ (mk_comps (A ∪ C) U I0).powerset,
      ∏ X ∈ Q, γ (X ∩ I0) * z ^ X.card
        = (∏ S ∈ Q.image (· ∩ I0), γ S) * ∏ X ∈ Q, z ^ X.card := by
    intro Q hQ
    rw [prod_mul_distrib, prod_image]
    intro X hX Y hY e
    have h := mem_powerset.1 hQ
    obtain ⟨hX', ⟨x, hx⟩⟩ := mem_filter.1 (h hX)
    have e' : X ∩ I0 = Y ∩ I0 := e
    exact comps_eq_of_mem hX' (mem_filter.1 (h hY)).1 (mem_inter.1 hx).1
      (mem_inter.1 (e' ▸ hx)).1
  rw [split, prod_add_one, sum_congr rfl prodQ,
    sum_marked wA (fun π => ∏ S ∈ π, γ S), mul_sum, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  split_ifs
  · ring
  · ring

/-! ## Separating edges -/

/-- `e` is a free edge whose removal separates `x` from `y`. -/
def Spr (E C : Finset (Sym2 (Fin n))) (x y : Fin n) (e : Sym2 (Fin n)) : Prop :=
  ∃ a b, e = s(a, b) ∧ (gr (E.erase e ∪ C)).Reachable a x ∧ (gr (E.erase e ∪ C)).Reachable b y

/-- Every free edge is a bridge. -/
def Forst (E C : Finset (Sym2 (Fin n))) : Prop :=
  ∀ a b : Fin n, s(a, b) ∈ E → ¬ (gr (E.erase s(a, b) ∪ C)).Reachable a b

lemma erase_union_sub {A : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (h : A ⊆ E) (he : e ∉ A) :
    A ∪ C ⊆ E.erase e ∪ C :=
  union_subset_union (fun _ hf => mem_erase.2 ⟨fun c => he (c ▸ hf), h hf⟩) (Subset.refl _)

/-- A set of free edges joins `x` and `y` if it contains every edge separating them. -/
lemma reach_of_spr {A : Finset (Sym2 (Fin n))} {x y : Fin n} (hA : A ⊆ E)
    (h : (gr (E ∪ C)).Reachable x y) (hs : ∀ e ∈ E, Spr E C x y e → e ∈ A) :
    (gr (A ∪ C)).Reachable x y := by
  have key : ∀ T : Finset (Sym2 (Fin n)), Disjoint T A → (gr ((E \ T) ∪ C)).Reachable x y := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; rwa [sdiff_empty]
    | insert e T he ih =>
      intro d
      rw [disjoint_insert_left] at d
      have h' := ih d.2
      rw [sdiff_insert]
      by_cases heE : e ∈ E \ T
      swap
      · rwa [erase_eq_of_notMem heE]
      induction e using Sym2.ind with | _ a b =>
      have e1 : (E \ T) ∪ C = insert s(a, b) ((E \ T).erase s(a, b) ∪ C) := by
        rw [← insert_union, insert_erase heE]
      rw [e1] at h'
      have mono : (E \ T).erase s(a, b) ∪ C ⊆ E.erase s(a, b) ∪ C :=
        union_subset_union (erase_subset_erase _ sdiff_subset) (Subset.refl _)
      rcases reach_insert h' with h' | ⟨hx, hy⟩
      · exact h'
      have eE := (Finset.mem_sdiff.1 heE).1
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hx.trans hy.symm
      · exact absurd (hs _ eE ⟨a, b, rfl, reach_mono mono hx.symm, reach_mono mono hy.symm⟩) d.1
      · exact absurd (hs _ eE ⟨b, a, Sym2.eq_swap, reach_mono mono hx.symm,
          reach_mono mono hy.symm⟩) d.1
      · exact hx.trans hy.symm
  have := key (E \ A) sdiff_disjoint
  rwa [Finset.sdiff_sdiff_eq_self hA] at this

lemma spr_of_reach {A : Finset (Sym2 (Fin n))} {x y : Fin n} (hf : Forst E C) (hA : A ⊆ E)
    (h : (gr (A ∪ C)).Reachable x y) {e : Sym2 (Fin n)} (he : e ∈ E) (hs : Spr E C x y e) :
    e ∈ A := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hs
  by_contra hc
  exact hf a b he (ha.trans ((reach_mono (erase_union_sub hA hc) h).trans hb.symm))

/-- Contracting separating edges costs no more than the pinned sum. -/
lemma pin_contract (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) {T : Finset (Sym2 (Fin n))} :
    ∀ (E C : Finset (Sym2 (Fin n))), Wf U (E ∪ C) → (∃ r, Cnn U (E ∪ C) r) → Forst E C →
      T ⊆ E → (∀ e ∈ T, ∃ x ∈ I0, ∃ y ∈ I0, Spr E C x y e) →
      w ^ T.card * Zs w c (pin z I0) U (E \ T) (C ∪ T) ≤ Zs w c (pin z I0) U E C := by
  have h01 : Unit01 (pin z I0) := unit_tJ z0.le z1.le I0 ∅
  induction T using Finset.induction_on with
  | empty => intros; simp
  | insert e T he ih =>
    intro E C hw hc hf hT hs
    have eE : e ∈ E := hT (mem_insert_self _ _)
    have un : E.erase e ∪ insert e C = E ∪ C := by
      rw [union_insert, ← insert_union, insert_erase eE]
    have sub : E.erase e ∪ C ⊆ E ∪ C := union_subset_union (erase_subset _ _) (Subset.refl _)
    have un2 : ∀ f ∈ T, (E.erase e).erase f ∪ insert e C = E.erase f ∪ C := by
      intro f hf'
      have ne : e ≠ f := fun c => he (c ▸ hf')
      rw [erase_right_comm, union_insert, ← insert_union,
        insert_erase (mem_erase.2 ⟨ne, eE⟩)]
    have pinned : ∀ x ∈ U, ∃ u ∈ U, (gr (E.erase e ∪ C)).Reachable x u ∧ pin z I0 u = 0 := by
      intro x hx
      obtain ⟨m1, hm1, m2, hm2, a, b, hab, ha, hb⟩ := hs e (mem_insert_self _ _)
      subst hab
      obtain ⟨r, hcr⟩ := hc
      have aU : a ∈ U := (hw _ (mem_union_left _ eE)).1
        (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _))
      have bU : b ∈ U := (hw _ (mem_union_left _ eE)).1
        (Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _))
      have cl := (hw.mono sub).closed
      have m1U : m1 ∈ U := comp_sub cl aU (mem_comp.2 ha)
      have m2U : m2 ∈ U := comp_sub cl bU (mem_comp.2 hb)
      have h : (gr (insert s(a, b) (E.erase s(a, b) ∪ C))).Reachable a x := by
        rw [← insert_union, insert_erase eE]
        exact (hcr.2 a aU).symm.trans (hcr.2 x hx)
      rcases reach_insert h with h | ⟨_, h | h⟩
      · exact ⟨m1, m1U, h.symm.trans ha, by rw [pin_apply, ite_eq_left hm1]⟩
      · exact ⟨m1, m1U, h.trans ha, by rw [pin_apply, ite_eq_left hm1]⟩
      · exact ⟨m2, m2U, h.trans hb, by rw [pin_apply, ite_eq_left hm2]⟩
    have pos : 0 ≤ Zs w c (pin z I0) U (E.erase e) C :=
      (Zs_pos hp (gd_tJ z0.le z1 w c I0 _) h01 _ _ _ (hw.mono sub) pinned).le
    have dc : Zs w c (pin z I0) U E C = Zs w c (pin z I0) U (E.erase e) C
        + w * Zs w c (pin z I0) U (E.erase e) (insert e C) := Zg_dc eE
    have h := ih (E.erase e) (insert e C) (un ▸ hw) (un ▸ hc) ?_ ?_ ?_
    · have set1 : E.erase e \ T = E \ insert e T := by rw [sdiff_insert, erase_sdiff_comm]
      have set2 : insert e C ∪ T = C ∪ insert e T := by rw [insert_union, union_insert]
      rw [set1, set2] at h
      rw [card_insert_of_notMem he, pow_succ, dc]
      have := mul_le_mul_of_nonneg_left h hp.w0.le
      linear_combination this + pos
    · intro a b hab h
      obtain ⟨ne, hab'⟩ := mem_erase.1 hab
      refine hf a b hab' ?_
      have e2 : (E.erase e).erase s(a, b) ∪ insert e C = E.erase s(a, b) ∪ C := by
        rw [erase_right_comm, union_insert, ← insert_union,
          insert_erase (mem_erase.2 ⟨ne.symm, eE⟩)]
      rwa [e2] at h
    · exact fun f hf' => mem_erase.2 ⟨fun c => he (c ▸ hf'), hT (mem_insert_of_mem hf')⟩
    · intro f hf'
      obtain ⟨m1, hm1, m2, hm2, a, b, hab, ha, hb⟩ := hs f (mem_insert_of_mem hf')
      rw [← un2 f hf'] at ha hb
      exact ⟨m1, hm1, m2, hm2, a, b, hab, ha, hb⟩

/-! ## Multipliers with some marks released to `z` -/

/-- `z` on the unmarked vertices and on `J`, zero on the other marks. -/
def tz (z : ℝ) (I0 J : Finset (Fin n)) : Fin n → ℝ := tJ z I0 (fun _ => 1) J

lemma tz_apply (J : Finset (Fin n)) (x : Fin n) :
    tz z I0 J x = if x ∈ I0 then (if x ∈ J then z else 0) else z := by simp [tz, tJ]

lemma tz_le (z0 : 0 ≤ z) (J : Finset (Fin n)) (x : Fin n) : tz z I0 J x ≤ z := by
  rw [tz_apply]; split_ifs <;> linarith

lemma pin_le_tz (z0 : 0 ≤ z) (J : Finset (Fin n)) (x : Fin n) : pin z I0 x ≤ tz z I0 J x := by
  rw [tz_apply, pin_apply]; split_ifs <;> linarith

lemma gd_tz (z0 : 0 ≤ z) (z1 : z < 1) (w c : ℝ) (I0 J : Finset (Fin n)) : Gd w c (tz z I0 J) :=
  Or.inr ⟨z, z1, tz_le z0 J⟩

lemma tz_abs (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) (hw : Wf U (E ∪ C)) {r : Fin n}
    (hc : Cnn U (E ∪ C) r) {m : Fin n} (mI : m ∈ I0) (mU : m ∈ U) (J : Finset (Fin n)) :
    |Zs w c (tz z I0 J) U E C| ≤ (1 + |c|) * Zs w c (pin z I0) U E C := by
  have h01 : Unit01 (tz z I0 J) := unit_tJ z0.le z1.le I0 J
  have cm : Cnn U (E ∪ C) m := ⟨mU, fun x hx => (hc.2 m mU).symm.trans (hc.2 x hx)⟩
  set τ := Function.update (tz z I0 J) m 0 with hτ
  have τ01 : Unit01 τ := unit_update h01 le_rfl zero_le_one
  have e0 : Zs w c τ U E C = W0 w c (tz z I0 J) U E C m := by
    rw [hτ, Zs_update mU, mul_zero, zero_mul, add_zero]
  have anti : Zs w c τ U E C ≤ Zs w c (pin z I0) U E C := by
    refine Zs_anti hp ((gd_tz z0.le z1 w c I0 J).mono fun x => by
      rw [hτ, Function.update_apply]
      split
      · next h => rw [h]; exact (h01 m).1
      · exact le_rfl) τ01 (unit_tJ z0.le z1.le I0 ∅) hw (fun x => ?_) (Or.inl ⟨r, hc⟩)
    rw [hτ, Function.update_apply]
    split
    · next h => rw [h, pin_apply, ite_eq_left mI]
    · exact pin_le_tz z0.le J x
  rw [e0] at anti
  obtain ⟨p, q0, q1⟩ := inv01 hp (gd_tz z0.le z1 w c I0 J) h01 hw cm
  have q2 := q1.trans (mul_le_of_le_one_left p.le (th_le_one h01 _))
  rw [Zs_eq_W mU]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left anti (by positivity))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos p, abs_of_nonneg q0]
  have := mul_le_mul_of_nonneg_left q2 (abs_nonneg c)
  linear_combination this

lemma tz_diff (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) (hw : Wf U (E ∪ C)) {r : Fin n}
    (hc : Cnn U (E ∪ C) r) {m : Fin n} (mI : m ∈ I0) (mU : m ∈ U) {J : Finset (Fin n)}
    (mJ : m ∉ J) (hL : L ≤ (comp C m).card) :
    |Zs w c (tz z I0 (insert m J)) U E C - Zs w c (tz z I0 J) U E C|
      ≤ |c| * z ^ L * Zs w c (pin z I0) U E C := by
  set τ := tz z I0 (insert m J) with hτ
  have h01 : Unit01 τ := unit_tJ z0.le z1.le I0 _
  have cm : Cnn U (E ∪ C) m := ⟨mU, fun x hx => (hc.2 m mU).symm.trans (hc.2 x hx)⟩
  have e : tz z I0 J = Function.update τ m 0 := by
    funext x
    rw [Function.update_apply]
    split
    · next h => rw [h, tz_apply, ite_eq_left mI, ite_eq_right mJ]
    · next h => simp [hτ, tz_apply, h]
  have e0 : Zs w c (tz z I0 J) U E C = W0 w c τ U E C m := by
    rw [e, Zs_update mU, mul_zero, zero_mul, add_zero]
  have anti : W0 w c τ U E C m ≤ Zs w c (pin z I0) U E C := by
    rw [← e0]
    exact Zs_anti hp (gd_tz z0.le z1 w c I0 J) (unit_tJ z0.le z1.le I0 J) (unit_tJ z0.le z1.le I0 ∅) hw
      (fun x => pin_le_tz z0.le J x) (Or.inl ⟨r, hc⟩)
  obtain ⟨p, q0, q1⟩ := inv01 hp (gd_tz z0.le z1 w c I0 (insert m J)) h01 hw cm
  have th_le : th τ (comp C m) ≤ z ^ L := by
    have : th τ (comp C m) ≤ z ^ (comp C m).card := by
      rw [th, ← prod_const]
      exact prod_le_prod₀ (fun x _ => (h01 x).1) fun x _ => tz_le z0.le _ x
    exact this.trans (pow_le_pow_of_le_one z0.le z1.le hL)
  rw [e0, Zs_eq_W mU, add_sub_cancel_left, abs_mul, abs_of_nonneg q0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact q1.trans (mul_le_mul th_le anti p.le (pow_nonneg z0.le _))

/-! ## The inclusion-exclusion identity -/

lemma sum_supersets {I V : Finset (Fin n)} :
    ∑ J ∈ I.powerset, (if V ⊆ J then (-1 : ℝ) ^ (I \ J).card else 0)
      = if V = I then 1 else 0 := by
  rw [← sum_filter]
  by_cases h : V ⊆ I
  swap
  · rw [filter_false_of_mem fun J hJ c => h (c.trans (mem_powerset.1 hJ)), sum_empty,
      ite_eq_right fun c => h (le_of_eq c)]
  have e : ∑ J ∈ I.powerset.filter (V ⊆ ·), (-1 : ℝ) ^ (I \ J).card
      = ∑ K ∈ (I \ V).powerset, (-1 : ℝ) ^ K.card := by
    refine sum_nbij' (I \ ·) (I \ ·) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro J hJ
      exact mem_powerset.2 (sdiff_subset_sdiff (Subset.refl _) (mem_filter.1 hJ).2)
    · intro K hK
      have hK := mem_powerset.1 hK
      refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset, fun x hx => Finset.mem_sdiff.2
        ⟨h hx, fun c => (Finset.mem_sdiff.1 (hK c)).2 hx⟩⟩
    · intro J hJ
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hJ).1)
    · intro K hK
      exact Finset.sdiff_sdiff_eq_self ((mem_powerset.1 hK).trans sdiff_subset)
  have alt : ∑ K ∈ (I \ V).powerset, (-1 : ℝ) ^ K.card = if I \ V = ∅ then 1 else 0 := by
    have := congrArg (fun t : ℤ => (t : ℝ)) (sum_powerset_neg_one_pow_card (x := I \ V))
    simpa using this
  rw [e, alt]
  refine if_congr ?_ rfl rfl
  rw [sdiff_eq_empty_iff_subset]
  exact ⟨fun c => Subset.antisymm h c, fun c => c ▸ Subset.refl _⟩

/-- Each block lies in one component. -/
def Joined (D : Finset (Sym2 (Fin n))) (π : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ π, ∀ x ∈ S, ∀ y ∈ S, (gr D).Reachable x y

noncomputable def Yco (w c z : ℝ) (I0 U : Finset (Fin n)) (E C : Finset (Sym2 (Fin n)))
    (π : Finset (Finset (Fin n))) : ℝ :=
  ∑ A ∈ E.powerset, if Joined (A ∪ C) π then
    w ^ A.card * ∑ J ∈ (π.sup id).powerset,
      (-1) ^ (π.sup id \ J).card * ∏ X ∈ comps (A ∪ C) U, phi c (tz z I0 J) X else 0

/-- The partitions of the same marks which are coarser than `π`. -/
noncomputable def Coarse (I : Finset (Fin n)) (π : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n))) :=
  (PP I).filter fun τ => τ.sup id = π.sup id ∧ ∀ S ∈ π, ∃ T ∈ τ, S ⊆ T

lemma phi_tz (J X : Finset (Fin n)) :
    phi c (tz z I0 J) X = if X ∩ I0 ⊆ J then 1 + c * z ^ X.card else 1 := by
  split_ifs with h
  · have : th (tz z I0 J) X = z ^ X.card := by
      rw [th, ← prod_const]
      refine prod_congr rfl fun x hx => ?_
      rw [tz_apply]
      split_ifs with h1 h2
      · rfl
      · exact absurd (h (mem_inter.2 ⟨hx, h1⟩)) h2
      · rfl
    rw [phi, this]
  · obtain ⟨x, hx, hxJ⟩ := not_subset.1 h
    rw [mem_inter] at hx
    have : th (tz z I0 J) X = 0 :=
      prod_eq_zero hx.1 (by rw [tz_apply, ite_eq_left hx.2, ite_eq_right hxJ])
    rw [phi, this, mul_zero, add_zero]

lemma Yco_expand (hw : Wf U (E ∪ C)) {π : Finset (Finset (Fin n))} (hπ : π ∈ PP (I0 ∩ U)) :
    Yco w c z I0 U E C π
      = ∑ τ ∈ Coarse (I0 ∩ U) π, c ^ τ.card * Dco w c z I0 U E C τ := by
  unfold Yco Dco
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  have wA : Wf U (A ∪ C) := hw.mono (union_subset_union (mem_powerset.1 hA) (Subset.refl _))
  set D := A ∪ C with hD
  set I := π.sup id with hI
  obtain ⟨hPmem, hPne, _⟩ := mem_filter.1 hπ
  have Isub : I ⊆ I0 ∩ U :=
    Finset.sup_le fun S hS => mem_powerset.1 (mem_powerset.1 hPmem hS)
  have good_joined : ∀ τ ∈ Coarse (I0 ∩ U) π, Good3 D U I0 τ → Joined D π := by
    intro τ hτ good S hS x hx y hy
    obtain ⟨T, hT, sub⟩ := (mem_filter.1 hτ).2.2 S hS
    obtain ⟨X, hX, e⟩ := good T hT
    have mx : x ∈ X := (mem_inter.1 (e ▸ sub hx : x ∈ X ∩ I0)).1
    have my : y ∈ X := (mem_inter.1 (e ▸ sub hy : y ∈ X ∩ I0)).1
    rw [comp_of_mem_comps hX mx, mem_comp] at my
    exact my
  by_cases joined : Joined D π
  swap
  · rw [ite_eq_right joined]
    symm
    refine sum_eq_zero fun τ hτ => ?_
    rw [ite_eq_right fun g => joined (good_joined τ hτ g), mul_zero]
  rw [ite_eq_left joined]
  have inner : ∀ J ∈ I.powerset, ∏ X ∈ comps D U, phi c (tz z I0 J) X
      = um c z D U I0 * ∑ Q ∈ (mk_comps D U I0).powerset,
          if Q.sup (· ∩ I0) ⊆ J then c ^ Q.card * ∏ X ∈ Q, z ^ X.card else 0 := by
    intro J _
    rw [← prod_filter_mul_prod_filter_not (comps D U) (fun X => (X ∩ I0).Nonempty), mul_comm]
    congr 1
    · refine prod_congr rfl fun X hX => ?_
      rw [phi_tz, not_nonempty_iff_eq_empty.1 (mem_filter.1 hX).2, ite_eq_left (empty_subset _)]
    have : ∏ X ∈ mk_comps D U I0, phi c (tz z I0 J) X
        = ∏ X ∈ mk_comps D U I0, ((if X ∩ I0 ⊆ J then c * z ^ X.card else 0) + 1) := by
      refine prod_congr rfl fun X _ => ?_
      rw [phi_tz]
      split_ifs <;> ring
    rw [show (comps D U).filter (fun X => (X ∩ I0).Nonempty) = mk_comps D U I0 from rfl, this,
      prod_add_one]
    refine sum_congr rfl fun Q _ => ?_
    rw [prod_ite_zero]
    by_cases h : ∀ X ∈ Q, X ∩ I0 ⊆ J
    · rw [ite_eq_left h, ite_eq_left (Finset.sup_le_iff.2 h), prod_mul_distrib, prod_const]
    · rw [ite_eq_right h, ite_eq_right (fun c => h (Finset.sup_le_iff.1 c))]
  have step : ∑ J ∈ I.powerset, w ^ A.card * ((-1) ^ (I \ J).card *
        ∏ X ∈ comps D U, phi c (tz z I0 J) X)
      = w ^ A.card * um c z D U I0 * ∑ Q ∈ (mk_comps D U I0).powerset,
          (if (Q.image (· ∩ I0)).sup id = I then c ^ (Q.image (· ∩ I0)).card else 0)
            * ∏ X ∈ Q, z ^ X.card := by
    have : ∀ J ∈ I.powerset, w ^ A.card * ((-1) ^ (I \ J).card *
          ∏ X ∈ comps D U, phi c (tz z I0 J) X)
        = ∑ Q ∈ (mk_comps D U I0).powerset, w ^ A.card * um c z D U I0 *
            (c ^ Q.card * (∏ X ∈ Q, z ^ X.card) *
              (if Q.sup (· ∩ I0) ⊆ J then (-1 : ℝ) ^ (I \ J).card else 0)) := by
      intro J hJ
      rw [inner J hJ, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun Q _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl this, sum_comm, mul_sum]
    refine sum_congr rfl fun Q hQ => ?_
    rw [← mul_sum, ← mul_sum, sum_supersets]
    have e1 : (Q.image (· ∩ I0)).sup id = Q.sup (· ∩ I0) := by
      rw [sup_image]; rfl
    have e2 : (Q.image (· ∩ I0)).card = Q.card := by
      refine card_image_of_injOn fun X hX Y hY e => ?_
      have h := mem_powerset.1 hQ
      obtain ⟨hX', ⟨x, hx⟩⟩ := mem_filter.1 (h hX)
      have e' : X ∩ I0 = Y ∩ I0 := e
      exact comps_eq_of_mem hX' (mem_filter.1 (h hY)).1 (mem_inter.1 hx).1
        (mem_inter.1 (e' ▸ hx)).1
    rw [e1, e2]
    split_ifs <;> ring
  rw [step, sum_marked wA (fun τ => if τ.sup id = I then c ^ τ.card else 0), mul_sum]
  have sub : Coarse (I0 ∩ U) π ⊆ PP (I0 ∩ U) := filter_subset _ _
  rw [← sum_subset sub]
  · refine sum_congr rfl fun τ hτ => ?_
    have e : τ.sup id = I := (mem_filter.1 hτ).2.1
    split_ifs
    · ring
    · ring
  · intro τ hτ hn
    by_cases good : Good3 D U I0 τ
    swap
    · rw [ite_eq_right good, mul_zero]
    rw [ite_eq_left good]
    by_cases e : τ.sup id = I
    swap
    · rw [ite_eq_right e, zero_mul, mul_zero]
    refine absurd (mem_filter.2 ⟨hτ, e, fun S hS => ?_⟩) hn
    obtain ⟨x, hx⟩ := hPne S hS
    have xI : x ∈ τ.sup id := by
      rw [e]
      exact (Finset.le_sup (f := id) hS : S ⊆ I) hx
    obtain ⟨T, hT, xT⟩ := Finset.mem_sup.1 xI
    refine ⟨T, hT, fun y hy => ?_⟩
    obtain ⟨X, hX, eX⟩ := good T hT
    have mx : x ∈ X := (mem_inter.1 (eX ▸ xT : x ∈ X ∩ I0)).1
    have my : y ∈ X := by
      rw [comp_of_mem_comps hX mx, mem_comp]
      exact joined S hS x hx y hy
    have yI : y ∈ I := (Finset.le_sup (f := id) hS : S ⊆ I) hy
    rw [← eX]
    exact mem_inter.2 ⟨my, (mem_inter.1 (Isub yI)).1⟩

end RandomClusterRegular
