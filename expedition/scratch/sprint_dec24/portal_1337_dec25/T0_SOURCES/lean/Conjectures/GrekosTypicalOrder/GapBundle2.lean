import Conjectures.GrekosTypicalOrder.GapBundle

/-!
# The label bundle: finite index sets and supports
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

def yc : Y → ℕ
  | Sum.inl o => o
  | Sum.inr p => p

/-- The labels `D` (as elements of `Y`). -/
def Dy (O : Finset ℕ) (b : ℕ) : Finset Y := O.image Sum.inl ∪ (O.erase b).image Sum.inr

/-- Elements `y` of `D∖{b}` outside class `c`, which receive mates. -/
def Ysel (O : Finset ℕ) (b c q : ℕ) : Finset Y :=
  (Dy O b).filter (fun a => a ≠ Sum.inl b ∧ ¬ yc a ≡ c [MOD q])

/-- The labels `G` without auxiliary variables. -/
def Gset (O : Finset ℕ) (b c q : ℕ) : Finset RL :=
  (Dy O b).image RL.y ∪ {RL.z} ∪ (Ysel O b c q).image RL.u ∪ (Ysel O b c q).image RL.v

/-- Number of auxiliary variables. -/
def ell (O : Finset ℕ) (b c q : ℕ) : ℕ :=
  5 + 2 * ((Gset O b c q ×ˢ Gset O b c q).sup (fun P => pcode P.1 P.2))

def Rset (O : Finset ℕ) (b c q : ℕ) : Finset RL :=
  Gset O b c q ∪ (Finset.range (ell O b c q)).image RL.t

/-- All labels that can occur in `F` (the `l`-labels are filtered later). -/
def FIall (O : Finset ℕ) (b c q : ℕ) : Finset FItem :=
  (Rset O b c q).image (fun h => FItem.r (Sum.inl h)) ∪
    (Finset.range (ell O b c q)).image FItem.k ∪
    ((Rset O b c q ×ˢ Rset O b c q).image (fun P =>
      FItem.l P.1 P.2 (QfC (ell O b c q) P.1 P.2).1 (QfC (ell O b c q) P.1 P.2).2))

/-- The variables that occur. -/
def VSet (O : Finset ℕ) (b c q : ℕ) : Finset Var :=
  (O.erase b).image Var.s ∪ {Var.z, Var.n} ∪ (Finset.range (ell O b c q)).image Var.t ∪
    (Ysel O b c q).image Var.u

def Supp (V : Finset Var) (f : Form) : Prop := ∀ v, f.coef v ≠ 0 → v ∈ V

theorem Supp.add {V : Finset Var} {f g : Form} (hf : Supp V f) (hg : Supp V g) :
    Supp V (f + g) := by
  intro v hv
  rw [Form.coef_add] at hv
  by_cases h : f.coef v = 0
  · rw [h, zero_add] at hv; exact hg v hv
  · exact hf v h

theorem Supp.sub {V : Finset Var} {f g : Form} (hf : Supp V f) (hg : Supp V g) :
    Supp V (f - g) := by
  intro v hv
  rw [Form.coef_sub] at hv
  by_cases h : f.coef v = 0
  · rw [h, zero_sub] at hv; exact hg v (fun e => hv (by rw [e]; simp))
  · exact hf v h

theorem Supp.var {V : Finset Var} {w : Var} (hw : w ∈ V) : Supp V (Form.var w) := by
  intro v hv
  rw [Form.coef_var] at hv
  by_cases h : v = w
  · rw [h]; exact hw
  · simp [h] at hv

theorem Supp.const (V : Finset Var) (c : ℤ) : Supp V (Form.const c) := by
  intro v hv; simp at hv

variable {O : Finset ℕ} {b c q : ℕ}

theorem Y_supp {a : Y} (ha : a ∈ Dy O b) : Supp (VSet O b c q) a.form := by
  unfold Dy at ha
  rcases Finset.mem_union.1 ha with h | h
  · obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 h
    exact Supp.const _ _
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    exact Supp.var (by simp only [VSet, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
      (Finset.mem_image.2 ⟨p, hp, rfl⟩))))

theorem Rset_supp {h : RL} (hh : h ∈ Rset O b c q) : Supp (VSet O b c q) (h.form b) := by
  unfold Rset Gset at hh
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hh
  have hn : Var.n ∈ VSet O b c q := by simp [VSet]
  rcases hh with (((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨i, hi, rfl⟩
  · exact Y_supp ha
  · exact Supp.var (by simp [VSet])
  · exact Supp.var (by simp only [VSet, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨a, ha, rfl⟩)
  · have hu : Var.u a ∈ VSet O b c q := by
      simp only [VSet, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨a, ha, rfl⟩
    have haD : a ∈ Dy O b := (Finset.mem_filter.1 ha).1
    show Supp _ (Form.var Var.n - Form.const b - a.form - Form.var (Var.u a))
    exact (((Supp.var hn).sub (Supp.const _ _)).sub (Y_supp haD)).sub (Supp.var hu)
  · exact Supp.var (by simp only [VSet, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨i, hi, rfl⟩))

theorem k_supp {i : ℕ} (hi : i < ell O b c q) : Supp (VSet O b c q) (kForm b i) := by
  have hn : Var.n ∈ VSet O b c q := by simp [VSet]
  have hz : Var.z ∈ VSet O b c q := by simp [VSet]
  have ht : Var.t i ∈ VSet O b c q := by
    simp only [VSet, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨i, Finset.mem_range.2 hi, rfl⟩)
  exact (((Supp.var hn).sub (Supp.const _ _)).sub (Supp.var hz)).sub (Supp.var ht)

theorem ell_ge : 5 ≤ ell O b c q := by unfold ell; omega

theorem Qf_lt {h1 h2 : RL} (h1m : h1 ∈ Rset O b c q) (h2m : h2 ∈ Rset O b c q) :
    (QfC (ell O b c q) h1 h2).1 < ell O b c q ∧ (QfC (ell O b c q) h1 h2).2 < ell O b c q := by
  have hnt : ∀ h : RL, h ∈ Rset O b c q → ¬ IsT h → h ∈ Gset O b c q := by
    intro h hh hn
    unfold Rset at hh
    rcases Finset.mem_union.1 hh with h' | h'
    · exact h'
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h'
      exact absurd (IsT_t i) hn
  have htl : ∀ h : RL, h ∈ Rset O b c q → IsT h → tIdx h < ell O b c q := by
    intro h hh ht
    obtain ⟨i, rfl⟩ := ht
    unfold Rset at hh
    rcases Finset.mem_union.1 hh with h' | h'
    · exfalso
      unfold Gset at h'
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at h'
      rcases h' with ((⟨a, _, e⟩ | e) | ⟨a, _, e⟩) | ⟨a, _, e⟩ <;> cases e
    · obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h'
      have := RL.t.inj e
      simp only [tIdx]; subst this; exact Finset.mem_range.1 hj
  have h5 := ell_ge (O := O) (b := b) (c := c) (q := q)
  by_cases t1 : IsT h1 <;> by_cases t2 : IsT h2
  · by_cases e : tIdx h1 = tIdx h2
    · have := htl h1 h1m t1
      have hs := sig_lt (L := ell O b c q) (by omega) this
      constructor <;> simpa [QfC, t1, t2, e] using hs
    · have := kk_spec (tIdx h1) (tIdx h2)
      simp [QfC, t1, t2, e]; omega
  · have := htl h1 h1m t1
    simp [QfC, t1, t2, this]
  · have := htl h2 h2m t2
    simp [QfC, t1, t2, this]
  · have hp : pcode h1 h2 ≤ (Gset O b c q ×ˢ Gset O b c q).sup (fun P => pcode P.1 P.2) :=
      Finset.le_sup (f := fun P : RL × RL => pcode P.1 P.2) (b := (h1, h2))
        (Finset.mem_product.2 ⟨hnt h1 h1m t1, hnt h2 h2m t2⟩)
    have : ell O b c q = 5 + 2 * ((Gset O b c q ×ˢ Gset O b c q).sup (fun P => pcode P.1 P.2)) := rfl
    simp only [QfC, t1, t2, ite_false]
    omega

theorem FIall_supp {e : FItem} (he : e ∈ FIall O b c q) : Supp (VSet O b c q) (e.form b) := by
  unfold FIall at he
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at he
  rcases he with (⟨h, hh, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨⟨h1, h2⟩, ⟨m1, m2⟩, rfl⟩
  · exact Rset_supp hh
  · exact k_supp (Finset.mem_range.1 hi)
  · obtain ⟨l1, l2⟩ := Qf_lt m1 m2
    have hn : Var.n ∈ VSet O b c q := by simp [VSet]
    have ht : ∀ i, i < ell O b c q → Var.t i ∈ VSet O b c q := fun i hi => by
      simp only [VSet, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨i, Finset.mem_range.2 hi, rfl⟩)
    show Supp _ (lForm b (h1, h2) (Form.var (Var.t (QfC (ell O b c q) h1 h2).1) +
      Form.var (Var.t (QfC (ell O b c q) h1 h2).2)))
    unfold lForm Pr.sum
    exact (((Supp.var hn).add (Supp.const _ _)).sub ((Rset_supp m1).add (Rset_supp m2))).sub
      ((Supp.var (ht _ l1)).add (Supp.var (ht _ l2)))

/-- Items including the constants of `T_J`. -/
def itemsJ (O : Finset ℕ) (b c q : ℕ) (TJ : Finset ℕ) : Finset FItem :=
  FIall O b c q ∪ TJ.image (fun t => FItem.r (Sum.inr t))

theorem itemsJ_supp {TJ : Finset ℕ} {e : FItem} (he : e ∈ itemsJ O b c q TJ) :
    Supp (VSet O b c q) (e.form b) := by
  unfold itemsJ at he
  rcases Finset.mem_union.1 he with h | h
  · exact FIall_supp h
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 h
    exact Supp.const _ _

/-- The finite family of forms whose vanishing must be formal. -/
def FamOf (O C : Finset ℕ) (b c q : ℕ) (TJ : Finset ℕ) : Finset Form :=
  (C ×ˢ (itemsJ O b c q TJ ×ˢ (itemsJ O b c q TJ ×ˢ itemsJ O b c q TJ))).image
    (fun P => Form.const P.1 + P.2.1.form b - P.2.2.1.form b - P.2.2.2.form b) ∪
  ((itemsJ O b c q TJ ×ˢ itemsJ O b c q TJ) ×ˢ (itemsJ O b c q TJ ×ˢ itemsJ O b c q TJ)).image
    (fun P => P.1.1.form b + P.1.2.form b + P.2.1.form b + P.2.2.form b - Form.var Var.n)

theorem FamOf_supp {C : Finset ℕ} {TJ : Finset ℕ} {f : Form} (hf : f ∈ FamOf O C b c q TJ) :
    Supp (VSet O b c q) f := by
  unfold FamOf at hf
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hf
  rcases hf with ⟨⟨x, a, f', g⟩, ⟨_, ha, hf', hg⟩, rfl⟩ | ⟨⟨⟨e1, e2⟩, e3, e4⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
  · exact (((Supp.const _ _).add (itemsJ_supp ha)).sub (itemsJ_supp hf')).sub (itemsJ_supp hg)
  · have hn : Var.n ∈ VSet O b c q := by simp [VSet]
    exact ((((itemsJ_supp h1).add (itemsJ_supp h2)).add (itemsJ_supp h3)).add (itemsJ_supp h4)).sub
      (Supp.var hn)

/-- The small variables. -/
def smallsL (O : Finset ℕ) (b c q : ℕ) : List Var :=
  ((O.erase b).toList.map Var.s) ++ Var.z :: ((List.range (ell O b c q)).map Var.t)

/-- The large variables `u_a`. -/
def usL (O : Finset ℕ) (b c q : ℕ) : List Var := (Ysel O b c q).toList.map Var.u

theorem lists_nodup (O : Finset ℕ) (b c q : ℕ) :
    (smallsL O b c q ++ Var.n :: usL O b c q).Nodup := by
  have hs : Function.Injective Var.s := fun a b h => by cases h; rfl
  have ht : Function.Injective Var.t := fun a b h => by cases h; rfl
  have hu : Function.Injective Var.u := fun a b h => by cases h; rfl
  unfold smallsL usL
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨(Finset.nodup_toList _).map hs, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨by simp, (List.nodup_range).map ht⟩
    · intro a ha a' ha' e
      subst e
      simp only [List.mem_map, List.mem_cons, Finset.mem_toList] at ha ha'
      obtain ⟨p, _, rfl⟩ := ha
      rcases ha' with h | ⟨i, _, h⟩ <;> cases h
  · rw [List.nodup_cons]
    exact ⟨by simp, (Finset.nodup_toList _).map hu⟩
  · intro a ha a' ha' e
    subst e
    simp only [List.mem_append, List.mem_map, List.mem_cons, Finset.mem_toList] at ha ha'
    rcases ha with ⟨p, _, rfl⟩ | h | ⟨i, _, rfl⟩
    · rcases ha' with h | ⟨a2, _, h⟩ <;> cases h
    · subst h; rcases ha' with h | ⟨a2, _, h⟩ <;> cases h
    · rcases ha' with h | ⟨a2, _, h⟩ <;> cases h

theorem VSet_mem {v : Var} (hv : v ∈ VSet O b c q) :
    v ∈ smallsL O b c q ∨ v = Var.n ∨ v ∈ usL O b c q := by
  unfold VSet at hv
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_range] at hv
  unfold smallsL usL
  simp only [List.mem_append, List.mem_map, List.mem_cons, Finset.mem_toList, List.mem_range]
  rcases hv with ((⟨p, hp, rfl⟩ | rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨a, ha, rfl⟩
  · exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)

/-- Application of `realizeVar` to the family of the bundle. -/
theorem bundle_realize (O C : Finset ℕ) (b c q : ℕ) (hq : 0 < q) (TJ : Finset ℕ)
    (res : Var → ℕ) (J B den : ℕ) (num : Var → ℕ) :
    ∃ xv : Var → ℕ, (∀ v ∈ smallsL O b c q ++ Var.n :: usL O b c q, xv v ≡ res v [MOD q]) ∧
      (∀ v ∈ smallsL O b c q, J < xv v ∧ xv v < J + 1 + q * ((FamOf O C b c q TJ).card + 1)) ∧
      B * (1 + ((smallsL O b c q).map xv).sum) ≤ xv Var.n ∧
      (∀ v ∈ usL O b c q, num v * xv Var.n / den ≤ xv v ∧
        xv v < num v * xv Var.n / den + q * ((FamOf O C b c q TJ).card + 1)) ∧
      ∀ f ∈ FamOf O C b c q TJ, evalV xv f = 0 → f = 0 :=
  realizeVar (smallsL O b c q) (usL O b c q) (lists_nodup O b c q) (FamOf O C b c q TJ)
    (fun _ hf v hv => VSet_mem (FamOf_supp hf v hv)) q hq res J B den num

end

end GapForms

end GrekosTypicalOrder
