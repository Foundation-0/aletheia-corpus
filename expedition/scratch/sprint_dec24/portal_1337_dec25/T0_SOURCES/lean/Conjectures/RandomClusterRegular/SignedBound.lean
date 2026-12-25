import Conjectures.RandomClusterRegular.SignedError

/-!
# Section 3 of `signed.md`: the uniform error bound
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w c z Γ : ℝ} {U S I0 : Finset (Fin n)} {E C D Es : Finset (Sym2 (Fin n))}
  {v : Fin n} {M L : ℕ}

lemma sum_superset_powerset {T : Finset (Sym2 (Fin n))} (hT : T ⊆ E)
    (f : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ A ∈ E.powerset, (if T ⊆ A then f A else 0) = ∑ A ∈ (E \ T).powerset, f (A ∪ T) := by
  rw [← sum_filter]
  refine sum_nbij' (· \ T) (· ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hA).1) (Subset.refl _))
  · intro A hA
    exact mem_filter.2 ⟨mem_powerset.2 (union_subset ((mem_powerset.1 hA).trans sdiff_subset) hT),
      subset_union_right⟩
  · intro A hA
    exact sdiff_union_of_subset (mem_filter.1 hA).2
  · intro A hA
    exact union_sdiff_cancel_right (disjoint_of_subset_left (mem_powerset.1 hA) sdiff_disjoint)
  · intro A hA
    rw [sdiff_union_of_subset (mem_filter.1 hA).2]

lemma PP_card {I : Finset (Fin n)} {π : Finset (Finset (Fin n))} (hπ : π ∈ PP I) :
    π.card ≤ I.card := by
  obtain ⟨hm, hne, hd⟩ := mem_filter.1 hπ
  have h1 : π.card ≤ (π.biUnion id).card := by
    rw [card_biUnion]
    · rw [card_eq_sum_ones]
      exact sum_le_sum fun S hS => (hne S hS).card_pos
    · intro S hS T hT ne
      exact Finset.disjoint_left.2 fun x a b => ne (hd S hS T hT x a b)
  refine h1.trans (card_le_card (biUnion_subset.2 fun S hS => ?_))
  exact mem_powerset.1 (mem_powerset.1 hm hS)

lemma coarse_lt {I : Finset (Fin n)} {π τ : Finset (Finset (Fin n))} (hπ : π ∈ PP I)
    (hτ : τ ∈ Coarse I π) (ne : τ ≠ π) : τ.card < π.card := by
  obtain ⟨_, πne, πd⟩ := mem_filter.1 hπ
  obtain ⟨hτP, hsup, hco⟩ := mem_filter.1 hτ
  obtain ⟨_, τne, τd⟩ := mem_filter.1 hτP
  choose! f fm fs using hco
  have surj : ∀ T ∈ τ, ∀ x ∈ T, ∃ S ∈ π, x ∈ S ∧ f S = T := by
    intro T hT x hx
    have : x ∈ π.sup id := hsup ▸ Finset.mem_sup.2 ⟨T, hT, hx⟩
    obtain ⟨S, hS, xS⟩ := Finset.mem_sup.1 this
    exact ⟨S, hS, xS, τd _ (fm S hS) _ hT x (fs S hS xS) hx⟩
  have img : π.image f = τ := by
    refine Subset.antisymm (image_subset_iff.2 fm) fun T hT => ?_
    obtain ⟨x, hx⟩ := τne T hT
    obtain ⟨S, hS, _, e⟩ := surj T hT x hx
    exact mem_image.2 ⟨S, hS, e⟩
  refine lt_of_le_of_ne (img ▸ card_image_le) fun e => ne ?_
  have inj : Set.InjOn f π := card_image_iff.1 (by rw [img, e])
  have fid : ∀ S ∈ π, f S = S := by
    intro S hS
    refine Subset.antisymm (fun x hx => ?_) (fs S hS)
    obtain ⟨S', hS', xS', e'⟩ := surj _ (fm S hS) x hx
    exact inj hS' hS e' ▸ xS'
  rw [← img]
  exact (image_congr fid).trans image_id

lemma self_coarse {I : Finset (Fin n)} {π : Finset (Finset (Fin n))} (hπ : π ∈ PP I) :
    π ∈ Coarse I π := mem_filter.2 ⟨hπ, rfl, fun S hS => ⟨S, hS, Subset.refl _⟩⟩

noncomputable def Bk (w : ℝ) (M : ℕ) : ℝ := 2 ^ M * (2 + w)

noncomputable def Lk (w : ℝ) (M : ℕ) : ℝ := 1 + 2 ^ (2 ^ M) * (1 + w) ^ M

/-- The constant of the error bound. -/
noncomputable def Kc (w Γ : ℝ) (M : ℕ) : ℝ := 2 * 2 ^ (2 ^ M) * Γ ^ M * Bk w M * Lk w M ^ M

lemma Lk_one (hw : 0 ≤ w) (M : ℕ) : 1 ≤ Lk w M := by
  unfold Lk
  have : 0 ≤ (1 + w) ^ M := pow_nonneg (by linarith) _
  have : (0 : ℝ) ≤ 2 ^ (2 ^ M) := by positivity
  nlinarith

lemma Kc_one (hw : 0 ≤ w) (hΓ : 1 ≤ Γ) (M : ℕ) : 1 ≤ Kc w Γ M := by
  unfold Kc Bk
  have h1 : (1 : ℝ) ≤ 2 * 2 ^ (2 ^ M) := by
    have : (1 : ℝ) ≤ 2 ^ (2 ^ M) := one_le_pow₀ (by norm_num)
    linarith
  have h2 : (1 : ℝ) ≤ Γ ^ M := one_le_pow₀ hΓ
  have h3 : (1 : ℝ) ≤ 2 ^ M * (2 + w) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  have h4 : (1 : ℝ) ≤ Lk w M ^ M := one_le_pow₀ (Lk_one hw M)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4

/-- Data of two coefficient functions which agree on single marks. -/
structure Coef (c Γ : ℝ) (γ γ' : Finset (Fin n) → ℝ) : Prop where
  one : 1 ≤ Γ
  e0 : γ ∅ = c
  e0' : γ' ∅ = c
  le : ∀ T, |γ T| ≤ Γ
  le' : ∀ T, |γ' T| ≤ Γ
  single : ∀ x, γ {x} = γ' {x}

/-- The error bound in a connected state whose free edges are all bridges. -/
lemma err_forest (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) {γ γ' : Finset (Fin n) → ℝ}
    (hg : Coef c Γ γ γ') (hsep : Sep Es I0 L) (hI : I0.card ≤ M) (hw : Wf U (E ∪ C))
    {r : Fin n} (hc : Cnn U (E ∪ C) r) (hEs : E ∪ C ⊆ Es) (hf : Forst E C) {m : Fin n}
    (mI : m ∈ I0) (mU : m ∈ U) :
    |Zγ w z I0 γ U E C| ≤ Kc w Γ M * Zs w c (pin z I0) U E C ∧
      |Zγ w z I0 γ' U E C| ≤ Kc w Γ M * Zs w c (pin z I0) U E C ∧
      |Zγ w z I0 γ U E C - Zγ w z I0 γ' U E C|
        ≤ Kc w Γ M * z ^ L * Zs w c (pin z I0) U E C := by
  have w0 := hp.w0
  have cabs : |c| ≤ 1 + w := (av_bounds hp).2.2.2
  have c1 : 1 ≤ |c| := by
    rw [abs_of_neg (by linarith [hp.hi])]; linarith [hp.hi]
  set Z0 := Zs w c (pin z I0) U E C with hZ0
  have Z00 : 0 ≤ Z0 := by
    refine (Zs_pos hp (gd_tJ z0.le z1 w c I0 _) (unit_tJ z0.le z1.le I0 ∅) U E C hw fun x hx => ?_).le
    exact ⟨m, mU, (hc.2 x hx).symm.trans (hc.2 m mU), by
      change pin z I0 m = 0
      rw [pin_apply, ite_eq_left mI]⟩
  set I := I0 ∩ U with hIdef
  have Icard : I.card ≤ M := (card_le_card inter_subset_left).trans hI
  have B0 : 0 ≤ Bk w M := mul_nonneg (by positivity) (by linarith)
  have L1 : 1 ≤ Lk w M := Lk_one w0.le M
  have PPcard : ((PP I).card : ℝ) ≤ 2 ^ (2 ^ M) := by
    have : (PP I).card ≤ 2 ^ (2 ^ M) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powerset, card_powerset]
      exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos Icard)
    exact_mod_cast this
  -- bounds for the inclusion-exclusion sums
  have Ybound : ∀ π ∈ PP I, ∀ ε : ℝ, 0 ≤ ε →
      (ε = 1 ∨ (ε = z ^ L ∧ ∃ S ∈ π, ∃ x ∈ S, ∃ y ∈ S, x ≠ y)) →
      |Yco w c z I0 U E C π| ≤ Bk w M * ε * Z0 := by
    intro π hπ ε ε0 hε
    obtain ⟨hm, hne, _⟩ := mem_filter.1 hπ
    have blockI : ∀ S ∈ π, S ⊆ I := fun S hS => mem_powerset.1 (mem_powerset.1 hm hS)
    set T := E.filter (fun e => ∃ S ∈ π, ∃ x ∈ S, ∃ y ∈ S, Spr E C x y e) with hT
    have TE : T ⊆ E := filter_subset _ _
    have joined : ∀ A ∈ E.powerset, (Joined (A ∪ C) π ↔ T ⊆ A) := by
      intro A hA
      rw [mem_powerset] at hA
      constructor
      · intro j e he
        obtain ⟨eE, S, hS, x, hx, y, hy, sp⟩ := mem_filter.1 he
        exact spr_of_reach hf hA (j S hS x hx y hy) eE sp
      · intro sub S hS x hx y hy
        have xU := (mem_inter.1 (blockI S hS hx)).2
        have yU := (mem_inter.1 (blockI S hS hy)).2
        refine reach_of_spr hA ((hc.2 x xU).symm.trans (hc.2 y yU)) fun e eE sp => sub ?_
        exact mem_filter.2 ⟨eE, S, hS, x, hx, y, hy, sp⟩
    have un : (E \ T) ∪ (C ∪ T) = E ∪ C := by
      rw [union_comm C T, ← union_assoc, sdiff_union_of_subset TE]
    have Yeq : Yco w c z I0 U E C π = w ^ T.card * ∑ J ∈ (π.sup id).powerset,
        (-1) ^ (π.sup id \ J).card * Zs w c (tz z I0 J) U (E \ T) (C ∪ T) := by
      unfold Yco
      rw [sum_congr rfl fun A hA => if_congr (joined A hA) rfl rfl, sum_superset_powerset TE]
      have : ∀ A ∈ (E \ T).powerset,
          w ^ (A ∪ T).card * ∑ J ∈ (π.sup id).powerset, (-1) ^ (π.sup id \ J).card *
              ∏ X ∈ comps (A ∪ T ∪ C) U, phi c (tz z I0 J) X
            = ∑ J ∈ (π.sup id).powerset, w ^ T.card * ((-1) ^ (π.sup id \ J).card *
              (w ^ A.card * ∏ X ∈ comps (A ∪ (C ∪ T)) U, phi c (tz z I0 J) X)) := by
        intro A hA
        have d : Disjoint A T := disjoint_of_subset_left (mem_powerset.1 hA) sdiff_disjoint
        rw [mul_sum, card_union_of_disjoint d, pow_add, union_assoc, union_comm T C]
        exact sum_congr rfl fun J _ => by ring
      rw [sum_congr rfl this, sum_comm, mul_sum]
      refine sum_congr rfl fun J _ => ?_
      unfold Zs Zg
      rw [mul_sum, mul_sum]
    set Z1 := Zs w c (pin z I0) U (E \ T) (C ∪ T) with hZ1
    have contract : w ^ T.card * Z1 ≤ Z0 := by
      refine pin_contract hp z0 z1 E C hw ⟨r, hc⟩ hf TE fun e he => ?_
      obtain ⟨_, S, hS, x, hx, y, hy, sp⟩ := mem_filter.1 he
      exact ⟨x, (mem_inter.1 (blockI S hS hx)).1, y, (mem_inter.1 (blockI S hS hy)).1, sp⟩
    have supI : π.sup id ⊆ I := Finset.sup_le blockI
    have supM : (π.sup id).card ≤ M := (card_le_card supI).trans Icard
    have Z10 : 0 ≤ Z1 := by
      refine (Zs_pos hp (gd_tJ z0.le z1 w c I0 _) (unit_tJ z0.le z1.le I0 ∅) U _ _ (un ▸ hw) fun x hx => ?_).le
      rw [un]
      exact ⟨m, mU, (hc.2 x hx).symm.trans (hc.2 m mU), by
        change pin z I0 m = 0
        rw [pin_apply, ite_eq_left mI]⟩
    have main : |∑ J ∈ (π.sup id).powerset,
        (-1) ^ (π.sup id \ J).card * Zs w c (tz z I0 J) U (E \ T) (C ∪ T)|
          ≤ Bk w M * ε * Z1 := by
      have wT : Wf U ((E \ T) ∪ (C ∪ T)) := un ▸ hw
      have cT : Cnn U ((E \ T) ∪ (C ∪ T)) r := un ▸ hc
      have pw : (2 : ℝ) ^ (π.sup id).card ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) supM
      rcases hε with rfl | ⟨rfl, S, hS, x, hx, y, hy, xy⟩
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ J ∈ (π.sup id).powerset, |(-1) ^ (π.sup id \ J).card *
            Zs w c (tz z I0 J) U (E \ T) (C ∪ T)| ≤ (2 + w) * Z1 := by
          intro J _
          rw [abs_mul, abs_neg_one_pow, one_mul]
          refine (tz_abs hp z0 z1 wT cT mI mU J).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith) Z10
        refine (sum_le_sum this).trans ?_
        rw [sum_const, card_powerset, nsmul_eq_mul, Bk]
        push_cast
        have := mul_le_mul_of_nonneg_right pw (show 0 ≤ (2 + w) * Z1 from
          mul_nonneg (by linarith) Z10)
        linear_combination this
      have xI := blockI S hS hx
      have xsup : x ∈ π.sup id := (Finset.le_sup (f := id) hS : S ⊆ π.sup id) hx
      have big : L ≤ (comp (C ∪ T) x).card := by
        have j : Joined (T ∪ C) π := (joined T (mem_powerset.2 TE)).2 (Subset.refl _)
        have xy' : y ∈ comp (C ∪ T) x := by
          rw [mem_comp, union_comm]
          exact j S hS x hx y hy
        refine hsep _ ((con_comp (C ∪ T) x).mono ?_) x (self_mem_comp _ _) y xy'
          (mem_inter.1 xI).1 (mem_inter.1 (blockI S hS hy)).1 xy
        exact union_subset (subset_union_right.trans hEs) (TE.trans (subset_union_left.trans hEs))
      set I' := (π.sup id).erase x with hI'
      have ins : π.sup id = insert x I' := (insert_erase xsup).symm
      have xI' : x ∉ I' := notMem_erase _ _
      rw [ins, sum_powerset_insert xI', ← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ J ∈ I'.powerset,
          |(-1) ^ (insert x I' \ J).card * Zs w c (tz z I0 J) U (E \ T) (C ∪ T)
            + (-1) ^ (insert x I' \ insert x J).card *
              Zs w c (tz z I0 (insert x J)) U (E \ T) (C ∪ T)|
            ≤ (2 + w) * z ^ L * Z1 := by
        intro J hJ
        have xJ : x ∉ J := fun h => xI' (mem_powerset.1 hJ h)
        have e1 : insert x I' \ J = insert x (I' \ J) := insert_sdiff_of_notMem _ xJ
        have e2 : insert x I' \ insert x J = I' \ J := by
          rw [insert_sdiff_of_mem _ (mem_insert_self _ _), sdiff_insert,
            erase_eq_of_notMem fun h => xI' (mem_sdiff.1 h).1]
        have nm : x ∉ I' \ J := fun h => xI' (mem_sdiff.1 h).1
        rw [e1, e2, card_insert_of_notMem nm, pow_succ]
        have fac : ∀ a P Q : ℝ, a * -1 * P + a * Q = a * (Q - P) := fun a P Q => by ring
        rw [fac, abs_mul, abs_neg_one_pow, one_mul]
        refine (tz_diff hp z0 z1 wT cT (mem_inter.1 xI).1 (mem_inter.1 xI).2 xJ big).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg z0.le _)) Z10
      refine (sum_le_sum this).trans ?_
      rw [sum_const, card_powerset, nsmul_eq_mul, Bk]
      push_cast
      have h2 : (2 : ℝ) ^ I'.card ≤ 2 ^ M :=
        pow_le_pow_right₀ (by norm_num) ((card_le_card (erase_subset _ _)).trans supM)
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (2 + w) * z ^ L * Z1 from
        mul_nonneg (mul_nonneg (by linarith) (pow_nonneg z0.le _)) Z10)
      linear_combination this
    rw [Yeq, abs_mul, abs_of_pos (pow_pos w0 _)]
    refine (mul_le_mul_of_nonneg_left main (pow_nonneg w0.le _)).trans ?_
    have := mul_le_mul_of_nonneg_left contract (mul_nonneg B0 ε0)
    linear_combination this
  -- the coefficients
  have Dbound : ∀ ε : ℝ, 0 ≤ ε → ∀ k, ∀ π ∈ PP I, π.card = k →
      (ε = 1 ∨ (ε = z ^ L ∧ ∃ S ∈ π, ∃ x ∈ S, ∃ y ∈ S, x ≠ y)) →
      |Dco w c z I0 U E C π| ≤ Bk w M * Lk w M ^ k * (ε * Z0) := by
    intro ε ε0 k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro π hπ hk hε
      have id1 := Yco_expand (w := w) (c := c) (z := z) hw hπ
      rw [← hIdef, ← add_sum_erase _ _ (self_coarse hπ)] at id1
      set R := ∑ τ ∈ (Coarse I π).erase π, c ^ τ.card * Dco w c z I0 U E C τ with hR
      have kM : k ≤ M := hk ▸ (PP_card hπ).trans Icard
      rcases Nat.eq_zero_or_pos k with k0 | kpos
      · have π0 : π = ∅ := card_eq_zero.1 (hk.trans k0)
        have R0 : R = 0 := by
          refine sum_eq_zero fun τ hτ => ?_
          obtain ⟨ne, hτ⟩ := mem_erase.1 hτ
          have := coarse_lt hπ hτ ne
          rw [hk, k0] at this
          exact absurd this (Nat.not_lt_zero _)
        have c0 : π.card = 0 := hk.trans k0
        rw [R0, add_zero, c0, pow_zero, one_mul] at id1
        rw [← id1, k0, pow_zero, mul_one, ← mul_assoc]
        exact Ybound π hπ ε ε0 hε
      have Rb : |R| ≤ 2 ^ (2 ^ M) * (1 + w) ^ M * (Bk w M * Lk w M ^ (k - 1) * (ε * Z0)) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ τ ∈ (Coarse I π).erase π, |c ^ τ.card * Dco w c z I0 U E C τ|
            ≤ (1 + w) ^ M * (Bk w M * Lk w M ^ (k - 1) * (ε * Z0)) := by
          intro τ hτ
          obtain ⟨ne, hτ⟩ := mem_erase.1 hτ
          have lt := coarse_lt hπ hτ ne
          rw [hk] at lt
          have τP : τ ∈ PP I := (mem_filter.1 hτ).1
          have τε : ε = 1 ∨ (ε = z ^ L ∧ ∃ S ∈ τ, ∃ x ∈ S, ∃ y ∈ S, x ≠ y) := by
            rcases hε with h | ⟨h, S, hS, x, hx, y, hy, xy⟩
            · exact Or.inl h
            obtain ⟨T, hT, sub⟩ := (mem_filter.1 hτ).2.2 S hS
            exact Or.inr ⟨h, T, hT, x, sub hx, y, sub hy, xy⟩
          have d := ih _ lt τ τP rfl τε
          rw [abs_mul, abs_pow]
          refine mul_le_mul ?_ (d.trans ?_) (abs_nonneg _) (pow_nonneg (by linarith) _)
          · exact (pow_le_pow_left₀ (abs_nonneg _) cabs _).trans
              (pow_le_pow_right₀ (by linarith) ((PP_card τP).trans Icard))
          · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ B0)
              (mul_nonneg ε0 Z00)
            exact pow_le_pow_right₀ L1 (Nat.le_sub_one_of_lt lt)
        refine (sum_le_sum this).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have a1 : (0 : ℝ) ≤ 1 + w := by linarith
        have a2 : (0 : ℝ) ≤ Lk w M := by linarith
        have nn : 0 ≤ (1 + w) ^ M * (Bk w M * Lk w M ^ (k - 1) * (ε * Z0)) :=
          mul_nonneg (pow_nonneg a1 _)
            (mul_nonneg (mul_nonneg B0 (pow_nonneg a2 _)) (mul_nonneg ε0 Z00))
        have h : (((Coarse I π).erase π).card : ℝ) ≤ 2 ^ (2 ^ M) := by
          refine le_trans ?_ PPcard
          exact_mod_cast card_le_card ((erase_subset _ _).trans (filter_subset _ _))
        refine (mul_le_mul_of_nonneg_right h nn).trans_eq ?_
        ring
      have top : |c ^ π.card * Dco w c z I0 U E C π|
          ≤ Bk w M * Lk w M ^ k * (ε * Z0) := by
        have e : c ^ π.card * Dco w c z I0 U E C π = Yco w c z I0 U E C π - R := by
          rw [id1]; ring
        rw [e]
        refine (abs_sub _ _).trans ((add_le_add (Ybound π hπ ε ε0 hε) Rb).trans ?_)
        have p1 : 1 ≤ Lk w M ^ (k - 1) := one_le_pow₀ L1
        have pk : Lk w M ^ k = Lk w M ^ (k - 1) * Lk w M := by
          rw [← pow_succ, Nat.sub_add_cancel kpos]
        have q : 0 ≤ Bk w M * (ε * Z0) := mul_nonneg B0 (mul_nonneg ε0 Z00)
        have := mul_le_mul_of_nonneg_left p1 q
        rw [pk]
        unfold Lk at this ⊢
        linear_combination this
      refine le_trans ?_ top
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ c1)
  have Dle : ∀ ε : ℝ, 0 ≤ ε → ∀ π ∈ PP I,
      (ε = 1 ∨ (ε = z ^ L ∧ ∃ S ∈ π, ∃ x ∈ S, ∃ y ∈ S, x ≠ y)) →
      |Dco w c z I0 U E C π| ≤ Bk w M * Lk w M ^ M * (ε * Z0) := by
    intro ε ε0 π hπ hε
    refine (Dbound ε ε0 _ π hπ rfl hε).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ L1 ((PP_card hπ).trans Icard)) B0) (mul_nonneg ε0 Z00)
  have Γ1 := hg.one
  have prodle : ∀ g : Finset (Fin n) → ℝ, (∀ T, |g T| ≤ Γ) → ∀ π ∈ PP I,
      |∏ S ∈ π, g S| ≤ Γ ^ M := by
    intro g gle π hπ
    rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun S _ => gle S).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ Γ1 ((PP_card hπ).trans Icard)
  set P := Γ ^ M * (Bk w M * Lk w M ^ M) with hP
  have P0 : 0 ≤ P := mul_nonneg (pow_nonneg (by linarith) _)
    (mul_nonneg B0 (pow_nonneg (by linarith) _))
  have Kce : Kc w Γ M = 2 * 2 ^ (2 ^ M) * P := by rw [Kc, hP]; ring
  have total : ∀ (f : Finset (Finset (Fin n)) → ℝ) (b : ℝ), 0 ≤ b → (∀ π ∈ PP I, |f π| ≤ b) →
      |∑ π ∈ PP I, f π| ≤ 2 ^ (2 ^ M) * b := by
    intro f b b0 h
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right PPcard b0
  have single : ∀ g : Finset (Fin n) → ℝ, g ∅ = c → (∀ T, |g T| ≤ Γ) →
      |Zγ w z I0 g U E C| ≤ Kc w Γ M * Z0 := by
    intro g g0 gle
    rw [Zγ_expand hw g0]
    refine (total _ (P * Z0) (mul_nonneg P0 Z00) fun π hπ => ?_).trans ?_
    · rw [abs_mul]
      have d := Dle 1 zero_le_one π hπ (Or.inl rfl)
      rw [one_mul] at d
      rw [hP, mul_assoc (Γ ^ M)]
      exact mul_le_mul (prodle g gle π hπ) d (abs_nonneg _) (pow_nonneg (by linarith) _)
    · rw [Kce]
      have : 0 ≤ (2 : ℝ) ^ (2 ^ M) * (P * Z0) := mul_nonneg (by positivity) (mul_nonneg P0 Z00)
      linear_combination this
  refine ⟨single γ hg.e0 hg.le, single γ' hg.e0' hg.le', ?_⟩
  rw [Zγ_expand hw hg.e0, Zγ_expand hw hg.e0', ← sum_sub_distrib]
  have zL : (0 : ℝ) ≤ z ^ L := pow_nonneg z0.le _
  refine (total _ (2 * P * (z ^ L * Z0)) (mul_nonneg (mul_nonneg zero_le_two P0)
    (mul_nonneg zL Z00)) fun π hπ => ?_).trans (le_of_eq (by rw [Kce]; ring))
  by_cases h : ∃ S ∈ π, ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · rw [← sub_mul, abs_mul]
    have d := Dle _ zL π hπ (Or.inr ⟨rfl, h⟩)
    have p : |∏ S ∈ π, γ S - ∏ S ∈ π, γ' S| ≤ 2 * Γ ^ M := by
      refine (abs_sub _ _).trans ?_
      linarith [prodle γ hg.le π hπ, prodle γ' hg.le' π hπ]
    refine (mul_le_mul p d (abs_nonneg _)
      (mul_nonneg zero_le_two (pow_nonneg (by linarith) _))).trans (le_of_eq ?_)
    rw [hP]; ring
  have eq : ∏ S ∈ π, γ S = ∏ S ∈ π, γ' S := by
    refine prod_congr rfl fun S hS => ?_
    obtain ⟨x, hx⟩ := (mem_filter.1 hπ).2.1 S hS
    have : S = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => by
      by_contra ne
      exact h ⟨S, hS, y, hy, x, hx, ne⟩⟩
    rw [this, hg.single]
  rw [eq, sub_self, abs_zero]
  exact mul_nonneg (mul_nonneg zero_le_two P0) (mul_nonneg zL Z00)

/-- The error bound in every connected state. -/
lemma err_conn (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) {γ γ' : Finset (Fin n) → ℝ}
    (hg : Coef c Γ γ γ') (hsep : Sep Es I0 L) (hI : I0.card ≤ M) {m : Fin n} (mI : m ∈ I0) :
    ∀ (E C : Finset (Sym2 (Fin n))), Wf U (E ∪ C) → (∃ r, Cnn U (E ∪ C) r) → E ∪ C ⊆ Es →
    m ∈ U →
    |Zγ w z I0 γ U E C| ≤ Kc w Γ M * Zs w c (pin z I0) U E C ∧
      |Zγ w z I0 γ' U E C| ≤ Kc w Γ M * Zs w c (pin z I0) U E C ∧
      |Zγ w z I0 γ U E C - Zγ w z I0 γ' U E C|
        ≤ Kc w Γ M * z ^ L * Zs w c (pin z I0) U E C := by
  intro E
  induction E using Finset.strongInduction with
  | _ E ih =>
    intro C hw ⟨r, hc⟩ hEs mU
    by_cases hf : Forst E C
    · exact err_forest hp z0 z1 hg hsep hI hw hc hEs hf mI mU
    unfold Forst at hf
    push Not at hf
    obtain ⟨a, b, he, hr⟩ := hf
    have un : E.erase s(a, b) ∪ insert s(a, b) C = E ∪ C := by
      rw [union_insert, ← insert_union, insert_erase he]
    have sub : E.erase s(a, b) ∪ C ⊆ E ∪ C := union_subset_union (erase_subset _ _) (Subset.refl _)
    have c1 : Cnn U (E.erase s(a, b) ∪ C) r := by
      refine ⟨hc.1, fun x hx => ?_⟩
      have h := hc.2 x hx
      have e : E ∪ C = insert s(a, b) (E.erase s(a, b) ∪ C) := by
        rw [← insert_union, insert_erase he]
      rw [e] at h
      rcases reach_insert h with h | ⟨h1 | h1, h2 | h2⟩
      · exact h
      · exact h1.trans h2.symm
      · exact h1.trans (hr.trans h2.symm)
      · exact h1.trans (hr.symm.trans h2.symm)
      · exact h1.trans h2.symm
    obtain ⟨a1, a2, a3⟩ := ih _ (erase_ssubset he) C (hw.mono sub) ⟨r, c1⟩ (sub.trans hEs) mU
    obtain ⟨b1, b2, b3⟩ := ih _ (erase_ssubset he) (insert s(a, b) C) (un ▸ hw) ⟨r, un ▸ hc⟩
      (un ▸ hEs) mU
    have dc : ∀ F : Finset (Fin n) → ℝ, Zg w F U E C
        = Zg w F U (E.erase s(a, b)) C + w * Zg w F U (E.erase s(a, b)) (insert s(a, b) C) :=
      fun F => Zg_dc he
    have dZ : Zs w c (pin z I0) U E C = Zs w c (pin z I0) U (E.erase s(a, b)) C
        + w * Zs w c (pin z I0) U (E.erase s(a, b)) (insert s(a, b) C) := dc _
    have w0 := hp.w0
    have dg : ∀ g, Zγ w z I0 g U E C = Zγ w z I0 g U (E.erase s(a, b)) C
        + w * Zγ w z I0 g U (E.erase s(a, b)) (insert s(a, b) C) := fun g => dc _
    have comb : ∀ (K P Q X Y : ℝ), |X| ≤ K * P → |Y| ≤ K * Q → |X + w * Y| ≤ K * (P + w * Q) := by
      intro K P Q X Y h1 h2
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos w0]
      have := mul_le_mul_of_nonneg_left h2 w0.le
      linear_combination h1 + this
    refine ⟨?_, ?_, ?_⟩
    · rw [dg, dZ]; exact comb _ _ _ _ _ a1 b1
    · rw [dg, dZ]; exact comb _ _ _ _ _ a2 b2
    · rw [dg γ, dg γ', dZ]
      have e : ∀ a b c d : ℝ, a + w * b - (c + w * d) = (a - c) + w * (b - d) :=
        fun _ _ _ _ => by ring
      rw [e]
      exact comb _ _ _ _ _ a3 b3

/-- **The signed reconnection error** (section 3 of `signed.md`), for states in which every
component contains a mark. -/
theorem err_bound (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) {γ γ' : Finset (Fin n) → ℝ}
    (hg : Coef c Γ γ γ') (hsep : Sep Es I0 L) (hI : I0.card ≤ M) : ∀ (U : Finset (Fin n))
    (E C : Finset (Sym2 (Fin n))), Wf U (E ∪ C) → E ∪ C ⊆ Es →
    (∀ x ∈ U, ∃ u ∈ U, (gr (E ∪ C)).Reachable x u ∧ u ∈ I0) →
    |Zγ w z I0 γ U E C| ≤ Kc w Γ M ^ (I0 ∩ U).card * Zs w c (pin z I0) U E C ∧
      |Zγ w z I0 γ' U E C| ≤ Kc w Γ M ^ (I0 ∩ U).card * Zs w c (pin z I0) U E C ∧
      |Zγ w z I0 γ U E C - Zγ w z I0 γ' U E C|
        ≤ (I0 ∩ U).card * Kc w Γ M ^ (I0 ∩ U).card * z ^ L * Zs w c (pin z I0) U E C := by
  intro U
  induction U using Finset.strongInduction with
  | _ U ih =>
    intro E C hw hEs hm
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have e : ∀ F : Finset (Fin n) → ℝ, Zg w F ∅ E C = ∑ A ∈ E.powerset, w ^ A.card :=
        fun F => by simp [Zg, comps]
      have nn : (0 : ℝ) ≤ ∑ A ∈ E.powerset, w ^ A.card :=
        sum_nonneg fun _ _ => pow_nonneg hp.w0.le _
      simp [Zγ, Zs, e, abs_of_nonneg nn]
    obtain ⟨u, hu, _, hui⟩ := hm x hx
    set R := comp (E ∪ C) u with hR
    have cl : Closed (E ∪ C) R := closed_comp _ _
    obtain ⟨w2, c2, uR⟩ := comp_state hw hu
    rw [← hR] at w2 c2 uR
    have w1 : Wf (U \ R) (inR E Rᶜ ∪ inR C Rᶜ) := by rw [← inR_union]; exact hw.inRc
    have sub1 : inR E Rᶜ ∪ inR C Rᶜ ⊆ Es := by
      rw [← inR_union]; exact (filter_subset _ _).trans hEs
    have sub2 : inR E R ∪ inR C R ⊆ Es := by
      rw [← inR_union]; exact (filter_subset _ _).trans hEs
    have lt : U \ R ⊂ U := (ssubset_iff_of_subset sdiff_subset).2
      ⟨u, hu, fun h => (Finset.mem_sdiff.1 h).2 (mem_inter.1 uR).2⟩
    have m1 : ∀ y ∈ U \ R, ∃ t ∈ U \ R, (gr (inR E Rᶜ ∪ inR C Rᶜ)).Reachable y t ∧ t ∈ I0 := by
      intro y hy
      obtain ⟨hyU, hyR⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨t, ht, hr, tI⟩ := hm y hyU
      have := reach_inR cl.compl (mem_compl.2 hyR) hr
      rw [inR_union] at this
      exact ⟨t, Finset.mem_sdiff.2 ⟨ht, mem_compl.1 this.1⟩, this.2, tI⟩
    obtain ⟨a1, a2, a3⟩ := ih _ lt _ _ w1 sub1 m1
    obtain ⟨b1, b2, b3⟩ := err_conn hp z0 z1 hg hsep hI hui (U := U ∩ R) _ _ w2 ⟨u, c2⟩ sub2 uR
    have cd : (I0 ∩ U).card = (I0 ∩ (U \ R)).card + (I0 ∩ (U ∩ R)).card := by
      rw [← card_union_of_disjoint, ← inter_union_distrib_left, sdiff_union_inter]
      exact Finset.disjoint_left.2 fun y a b =>
        (Finset.mem_sdiff.1 (mem_inter.1 a).2).2 (mem_inter.1 (mem_inter.1 b).2).2
    have m2pos : 0 < (I0 ∩ (U ∩ R)).card := card_pos.2 ⟨u, mem_inter.2 ⟨hui, uR⟩⟩
    set K := Kc w Γ M with hK
    set m1c := (I0 ∩ (U \ R)).card with hm1
    set m2c := (I0 ∩ (U ∩ R)).card with hm2
    have K1 : 1 ≤ K := Kc_one hp.w0.le hg.one M
    have K0 : 0 ≤ K := by linarith
    have KK : K ≤ K ^ m2c := by
      have := pow_le_pow_right₀ K1 m2pos
      rwa [pow_one] at this
    have split : ∀ F : Finset (Fin n) → ℝ, Zg w F U E C
        = Zg w F (U \ R) (inR E Rᶜ) (inR C Rᶜ) * Zg w F (U ∩ R) (inR E R) (inR C R) :=
      fun F => Zg_split cl
    have gs : ∀ g, Zγ w z I0 g U E C
        = Zγ w z I0 g (U \ R) (inR E Rᶜ) (inR C Rᶜ) * Zγ w z I0 g (U ∩ R) (inR E R) (inR C R) :=
      fun g => split _
    have zs : Zs w c (pin z I0) U E C = Zs w c (pin z I0) (U \ R) (inR E Rᶜ) (inR C Rᶜ)
        * Zs w c (pin z I0) (U ∩ R) (inR E R) (inR C R) := split _
    set Z1 := Zs w c (pin z I0) (U \ R) (inR E Rᶜ) (inR C Rᶜ) with hZ1
    set Z2 := Zs w c (pin z I0) (U ∩ R) (inR E R) (inR C R) with hZ2
    have pos : ∀ (V : Finset (Fin n)) (E' C' : Finset (Sym2 (Fin n))), Wf V (E' ∪ C') →
        (∀ y ∈ V, ∃ t ∈ V, (gr (E' ∪ C')).Reachable y t ∧ t ∈ I0) →
        0 ≤ Zs w c (pin z I0) V E' C' := by
      intro V E' C' hV hmV
      refine (Zs_pos hp (gd_tJ z0.le z1 w c I0 _) (unit_tJ z0.le z1.le I0 ∅) V E' C' hV fun y hy => ?_).le
      obtain ⟨t, ht, hr, tI⟩ := hmV y hy
      exact ⟨t, ht, hr, by
        change pin z I0 t = 0
        rw [pin_apply, ite_eq_left tI]⟩
    have Z10 : 0 ≤ Z1 := pos _ _ _ w1 m1
    have Z20 : 0 ≤ Z2 := pos _ _ _ w2 fun y hy => ⟨u, uR, (c2.2 y hy).symm, hui⟩
    have zL : (0 : ℝ) ≤ z ^ L := pow_nonneg z0.le _
    have bk : ∀ P, 0 ≤ P → K * P ≤ K ^ m2c * P := fun P h => mul_le_mul_of_nonneg_right KK h
    have pm : ∀ (X Y : ℝ), |X| ≤ K ^ m1c * Z1 → |Y| ≤ K * Z2 →
        |X * Y| ≤ K ^ (m1c + m2c) * (Z1 * Z2) := by
      intro X Y h1 h2
      rw [abs_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul h1 (h2.trans (bk _ Z20)) (abs_nonneg _)
        (mul_nonneg (pow_nonneg K0 _) Z10)
    rw [gs γ, gs γ', zs, cd]
    refine ⟨pm _ _ a1 b1, pm _ _ a2 b2, ?_⟩
    have e : ∀ a b c d : ℝ, a * b - c * d = (a - c) * b + c * (b - d) := fun _ _ _ _ => by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 := mul_le_mul a3 (b1.trans (bk _ Z20)) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg K0 _)) zL) Z10)
    have t2 := mul_le_mul a2 (b3.trans (show K * z ^ L * Z2 ≤ K ^ m2c * z ^ L * Z2 from
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right KK zL) Z20))
      (abs_nonneg _) (mul_nonneg (pow_nonneg K0 _) Z10)
    have m2c1 : (1 : ℝ) ≤ m2c := by exact_mod_cast m2pos
    have q : 0 ≤ K ^ m1c * K ^ m2c * z ^ L * (Z1 * Z2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg K0 _) (pow_nonneg K0 _)) zL)
        (mul_nonneg Z10 Z20)
    have t3 := mul_le_mul_of_nonneg_left m2c1 q
    refine (add_le_add t1 t2).trans ?_
    rw [pow_add]
    push_cast
    linear_combination t3

end RandomClusterRegular
