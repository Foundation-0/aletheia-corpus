import Ising.Shared.Lattice.Series.LowOrder
import Ising.Shared.Lattice.Coefficients.MixedDifference

/-!
# The coefficient of `q_d² q_{d'}` in the free energy: one `2 × 1` rectangle per site

An even bond set with four bonds in a direction `d`, two bonds in a direction `d' ≠ d` and none
in the third direction is a `2 × 1` rectangle (two plaquettes glued along a `d'`-bond). Hence
the coefficient of `q_d² q_{d'}` in `log Z` of a box counts the rectangles of the box, which are
`∏ i, (L i - e i)` in number (`e = 2 e_d + e_{d'}`), and the coefficient of `q_d² q_{d'}` in
the free energy is `1`.
-/

namespace Ising3D

/-- The `2 × 1` rectangle with lower corner `x` in the `(d, d')` plane: two `d`-bonds on each of
its long sides and one `d'`-bond on each of its short sides. -/
def rectangle (x : Site) (d d' : Fin 3) : Finset Bond :=
  {(x, d), (x + unitVec d, d), (x + unitVec d', d), (x + unitVec d + unitVec d', d), (x, d'),
    (x + unitVec d + unitVec d, d')}

/-- A sum over the six bonds of a rectangle. -/
theorem sum_rectangle {M : Type*} [AddCommMonoid M] (x : Site) {d d' : Fin 3} (h01 : d ≠ d')
    (f : Bond → M) :
    ∑ b ∈ rectangle x d d', f b = f (x, d) + f (x + unitVec d, d) + f (x + unitVec d', d) +
      f (x + unitVec d + unitVec d', d) + f (x, d') + f (x + unitVec d + unitVec d, d') := by
  have hc : ∀ (y z : Site) (i j : Fin 3) (c : Fin 3), y c ≠ z c → (y, i) ≠ (z, j) :=
    fun y z i j c h h' ↦ h (by rw [(Prod.mk.inj h').1])
  rw [rectangle, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_pair]
  · simp only [add_assoc]
  all_goals
    try simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    repeat' constructor
  all_goals first
    | exact fun h ↦ h01 (congrArg Prod.snd h)
    | (apply hc _ _ _ _ d; simp only [unitVec, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne h01]; omega)
    | (apply hc _ _ _ _ d'; simp only [unitVec, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne h01.symm]; omega)

/-- A rectangle is an even bond set: each of its six corners has degree `2`. -/
theorem isEvenSet_rectangle (x : Site) {d d' : Fin 3} (h01 : d ≠ d') :
    IsEvenSet (rectangle x d d') := by
  intro y
  rw [bondDegree_eq_sum, sum_rectangle x h01]
  simp only [add_right_comm _ (unitVec d') (unitVec d)]
  exact ⟨(if x = y then 1 else 0) + (if x + unitVec d = y then 1 else 0) +
    (if x + unitVec d + unitVec d = y then 1 else 0) + (if x + unitVec d' = y then 1 else 0) +
    (if x + unitVec d + unitVec d' = y then 1 else 0) +
    (if x + unitVec d + unitVec d + unitVec d' = y then 1 else 0), by ring⟩

/-- A rectangle in the `(d, d')` plane has half-monomial `q_d² q_{d'}`. -/
theorem halfMonomial_rectangle (x : Site) {d d' : Fin 3} (h01 : d ≠ d') :
    halfMonomial (rectangle x d d') = Finsupp.single d 2 + Finsupp.single d' 1 := by
  ext i
  simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm, dirCount, Finset.card_filter,
    sum_rectangle x h01, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : d = i <;> by_cases h2 : d' = i <;> simp [h1, h2]

/-- Distinct corners give distinct rectangles. -/
theorem rectangle_injective {d d' : Fin 3} (h01 : d ≠ d') :
    Function.Injective fun x : Site ↦ rectangle x d d' := by
  intro x y hxy
  have hxy' : rectangle x d d' = rectangle y d d' := hxy
  have h1 : (x, d') ∈ rectangle y d d' := by rw [← hxy']; simp [rectangle]
  have h2 : (y, d') ∈ rectangle x d d' := by rw [hxy']; simp [rectangle]
  simp [rectangle, h01.symm] at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · have h3 := congrFun h1 d
      have h4 := congrFun h2 d
      simp [unitVec] at h3 h4
      omega

/-- A rectangle lies in the box iff its corner `x` satisfies `0 ≤ x i < L i - e i`, where
`e = 2 e_d + e_{d'}`. -/
theorem rectangle_subset_bonds_box_iff (L : Fin 3 → ℕ) (x : Site) {d d' : Fin 3}
    (h01 : d ≠ d') :
    rectangle x d d' ⊆ bonds (box L) ↔
      ∀ i, 0 ≤ x i ∧ x i < ((L i - if i = d then 2 else if i = d' then 1 else 0 : ℕ) : ℤ) := by
  have hb : ∀ b : Bond, b ∈ bonds (box L) ↔ b.1 ∈ box L ∧ b.1 + unitVec b.2 ∈ box L :=
    fun b ↦ by simp [bonds]
  simp only [rectangle, Finset.insert_subset_iff, Finset.singleton_subset_iff, hb, mem_box,
    ← forall_and]
  refine forall_congr' fun i ↦ ?_
  by_cases hd : i = d
  · subst hd
    simp [unitVec, h01]
    omega
  · by_cases hd' : i = d'
    · subst hd'
      simp [unitVec, hd]
      omega
    · simp [unitVec, hd, hd']

/-- Cut lemma with two candidate crossing bonds: if every bond of the even set `E` crossing the
cut `S` is `b₀` or `b₁`, and `b₁ ∈ E` crosses it, then `b₀ ∈ E` and `b₀` crosses it. -/
theorem mem_of_cross {E : Finset Bond} (hE : IsEvenSet E) (S : Site → Prop) [DecidablePred S]
    {b₀ b₁ : Bond} (hb₁ : b₁ ∈ E) (h₁ : ¬(S b₁.1 ↔ S (b₁.1 + unitVec b₁.2)))
    (hcross : ∀ b ∈ E, ¬(S b.1 ↔ S (b.1 + unitVec b.2)) → b = b₀ ∨ b = b₁) :
    b₀ ∈ E ∧ ¬(S b₀.1 ↔ S (b₀.1 + unitVec b₀.2)) := by
  by_contra hno
  have h : (E.filter fun b ↦ ¬(S b.1 ↔ S (b.1 + unitVec b.2))) = {b₁} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hb₁, h₁⟩, fun b hb ↦ ?_⟩
    obtain ⟨hbE, hbc⟩ := Finset.mem_filter.mp hb
    rcases hcross b hbE hbc with rfl | rfl
    · exact absurd ⟨hbE, hbc⟩ hno
    · rfl
  have h2 := even_card_filter_cross hE S
  rw [h, Finset.card_singleton] at h2
  exact Nat.not_even_one h2

/-- Removing an even subset from an even bond set leaves an even bond set. -/
theorem isEvenSet_sdiff {E X : Finset Bond} (hE : IsEvenSet E) (hX : IsEvenSet X)
    (hXE : X ⊆ E) : IsEvenSet (E \ X) := by
  intro y
  have hsub : X.filter (fun b ↦ b.1 = y ∨ b.1 + unitVec b.2 = y) ⊆
      E.filter (fun b ↦ b.1 = y ∨ b.1 + unitVec b.2 = y) := Finset.filter_subset_filter _ hXE
  have hfs : (E \ X).filter (fun b ↦ b.1 = y ∨ b.1 + unitVec b.2 = y) =
      E.filter (fun b ↦ b.1 = y ∨ b.1 + unitVec b.2 = y) \
        X.filter (fun b ↦ b.1 = y ∨ b.1 + unitVec b.2 = y) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [bondDegree, hfs, Finset.card_sdiff_of_subset hsub, Nat.even_sub (Finset.card_le_card hsub)]
  exact iff_of_true (hE y) (hX y)

/-- An even bond set with four bonds in direction `d`, two bonds in direction `d' ≠ d` and none
in the third direction is a `2 × 1` rectangle. -/
theorem exists_eq_rectangle {E : Finset Bond} (hE : IsEvenSet E) {d d' : Fin 3} (hdd' : d ≠ d')
    (h : halfMonomial E = Finsupp.single d 2 + Finsupp.single d' 1) :
    ∃ x, E = rectangle x d d' := by
  have hthird : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ i, i = a ∨ i = b ∨ i = c := by
    decide
  obtain ⟨d'', h02, h12, hcover⟩ := hthird d d' hdd'
  have hcount : ∀ i, dirCount E i =
      2 * (Finsupp.single d 2 + Finsupp.single d' 1 : Fin 3 →₀ ℕ) i := by
    intro i
    rw [← h]
    simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm]
    exact (Nat.two_mul_div_two_of_even (even_dirCount E hE i)).symm
  have hcd : dirCount E d = 4 := by simpa [Finsupp.single_apply, hdd', hdd'.symm] using hcount d
  have hcd' : dirCount E d' = 2 := by
    simpa [Finsupp.single_apply, hdd', hdd'.symm] using hcount d'
  have hcd'' : dirCount E d'' = 0 := by
    simpa [Finsupp.single_apply, h02, h12, h02.symm, h12.symm] using hcount d''
  obtain ⟨⟨r, k⟩, ⟨s, l⟩, hCD, hfd'⟩ := Finset.card_eq_two.mp hcd'
  have hk : k = d' := (Finset.mem_filter.mp (show (r, k) ∈ E.filter fun b ↦ b.2 = d' by
    rw [hfd']; simp)).2
  have hl : l = d' := (Finset.mem_filter.mp (show (s, l) ∈ E.filter fun b ↦ b.2 = d' by
    rw [hfd']; simp)).2
  rw [hk, hl] at hfd' hCD
  have hr : (r, d') ∈ E := Finset.filter_subset _ E (by rw [hfd']; simp)
  have hs : (s, d') ∈ E := Finset.filter_subset _ E (by rw [hfd']; simp)
  have hmem : ∀ b ∈ E, b.2 = d ∨ b = (r, d') ∨ b = (s, d') := by
    intro b hb
    rcases hcover b.2 with h2 | h2 | h2
    · exact Or.inl h2
    · have h3 : b ∈ E.filter (fun b ↦ b.2 = d') := Finset.mem_filter.mpr ⟨hb, h2⟩
      rw [hfd', Finset.mem_insert, Finset.mem_singleton] at h3
      exact Or.inr h3
    · have h3 : b ∈ E.filter (fun b ↦ b.2 = d'') := Finset.mem_filter.mpr ⟨hb, h2⟩
      rw [Finset.card_eq_zero.mp hcd''] at h3
      simp at h3
  have e1 : ∀ z : Site, (z + unitVec d) d = z d + 1 := fun z ↦ by simp [unitVec]
  have e2 : ∀ z : Site, (z + unitVec d) d' = z d' := fun z ↦ by simp [unitVec, hdd'.symm]
  have e3 : ∀ z : Site, (z + unitVec d') d = z d := fun z ↦ by simp [unitVec, hdd']
  have e4 : ∀ z : Site, (z + unitVec d') d' = z d' + 1 := fun z ↦ by simp [unitVec]
  have e5 : ∀ z : Site, (z + unitVec d) d'' = z d'' := fun z ↦ by simp [unitVec, h02]
  have e6 : ∀ z : Site, (z + unitVec d') d'' = z d'' := fun z ↦ by simp [unitVec, h12]
  have hsite : ∀ y z : Site, y d = z d → y d' = z d' → y d'' = z d'' → y = z :=
    fun y z h0 h1 h2 ↦ funext fun t ↦ by rcases hcover t with rfl | rfl | rfl <;> assumption
  -- the two `d'`-bonds lie on a common line in direction `d`
  have hcr : ∀ b ∈ E, ¬((b.1 d' ≤ r d' ∧ b.1 d'' = r d'') ↔
      ((b.1 + unitVec b.2) d' ≤ r d' ∧ (b.1 + unitVec b.2) d'' = r d'')) →
        b = (s, d') ∨ b = (r, d') := by
    intro b hb hcb
    rcases hmem b hb with hbd | hbd | hbd
    · rw [hbd, e2, e5] at hcb
      exact absurd Iff.rfl hcb
    · exact Or.inr hbd
    · exact Or.inl hbd
  have hc := (mem_of_cross hE (fun y : Site ↦ y d' ≤ r d' ∧ y d'' = r d'') hr
    (by simp [e4, e6]) hcr).2
  simp only [e4, e6] at hc
  have h1 : s d' = r d' := by omega
  have h2 : s d'' = r d'' := by omega
  have hne : r d ≠ s d := fun h0 ↦ hCD (by rw [hsite r s h0 h1.symm h2.symm])
  clear hcr hc hfd' hCD hk hl hcount h hcd' hcd''
  wlog hlt : r d < s d generalizing r s with H
  · exact H s r hs hr (fun b hb ↦ by rcases hmem b hb with h | h | h <;> tauto) h1.symm
      h2.symm hne.symm (by omega)
  -- the `d`-bonds along the segments from `r` to `s` and from `r + e_{d'}` to `s + e_{d'}`
  have hseg : ∀ y : Site, y d'' = r d'' → (y d' = r d' ∨ y d' = r d' + 1) → r d ≤ y d →
      y d < s d → (y, d) ∈ E := by
    intro y hy2 hy1 hy0 hys
    refine (mem_of_cross hE (fun z : Site ↦ z d ≤ y d ∧ z d' = y d' ∧ z d'' = y d'')
      (b₀ := (y, d)) hr (by simp only [e3, e4, e6]; omega) fun b hb hcb ↦ ?_).1
    rcases hmem b hb with hbd | hbd | hbd
    · left
      simp only [hbd, e1, e2, e5] at hcb
      exact Prod.ext (hsite b.1 y (by omega) (by omega) (by omega)) hbd
    · exact Or.inr hbd
    · exfalso
      simp only [hbd, e3, e4, e6] at hcb
      omega
  rcases (show s d = r d + 1 ∨ r d + 2 ≤ s d by omega) with hk | hk
  · -- `s = r + e_d`: `E` contains a plaquette, and the rest of `E` is empty
    exfalso
    have hs' : s = r + unitVec d :=
      hsite _ _ (by rw [e1]; omega) (by rw [e2]; omega) (by rw [e5]; omega)
    have hPE : plaquette r d d' ⊆ E := by
      intro b hb
      simp only [plaquette, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact hseg r rfl (Or.inl rfl) le_rfl (by omega)
      · exact hseg _ (e6 r) (Or.inr (e4 r)) (by rw [e3]) (by rw [e3]; omega)
      · exact hr
      · rw [← hs']
        exact hs
    have hEP : E \ plaquette r d d' = ∅ := by
      refine eq_empty_of_halfMonomial_apply_eq_zero
        (isEvenSet_sdiff hE (isEvenSet_plaquette r hdd') hPE) d fun i hi ↦ ?_
      have h0 : (E \ plaquette r d d').filter (fun b ↦ b.2 = i) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun b hb hbi ↦ ?_
        rw [Finset.mem_sdiff] at hb
        rcases hmem b hb.1 with hbd | rfl | rfl
        · exact hi (hbi.symm.trans hbd)
        · exact hb.2 (by simp [plaquette])
        · exact hb.2 (by rw [hs']; simp [plaquette])
      simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm, dirCount, h0,
        Finset.card_empty, Nat.zero_div]
    have hle : dirCount E d ≤ dirCount (plaquette r d d') d :=
      Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.sdiff_eq_empty_iff_subset.mp hEP))
    have hP := DFunLike.congr_fun (halfMonomial_plaquette r hdd') d
    simp [halfMonomial, hdd'.symm] at hP
    omega
  -- `s d ≥ r d + 2`: the four `d`-bonds of `E` are those of the rectangle with corner `r`
  have hd4 : ∀ b ∈ rectangle r d d', b.2 = d → b ∈ E := by
    intro b hb hbd
    simp only [rectangle, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hseg r rfl (Or.inl rfl) le_rfl (by omega)
    · exact hseg _ (e5 r) (Or.inl (e2 r)) (by rw [e1]; omega) (by rw [e1]; omega)
    · exact hseg _ (e6 r) (Or.inr (e4 r)) (by rw [e3]) (by rw [e3]; omega)
    · exact hseg _ (by rw [e6, e5]) (Or.inr (by rw [e4, e2])) (by rw [e3, e1]; omega)
        (by rw [e3, e1]; omega)
    · exact absurd hbd hdd'.symm
    · exact absurd hbd hdd'.symm
  have hfilt : (rectangle r d d').filter (fun b ↦ b.2 = d) = E.filter (fun b ↦ b.2 = d) := by
    refine Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) ?_
    · obtain ⟨hb, hbd⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hd4 b hb hbd, hbd⟩
    · have hR := DFunLike.congr_fun (halfMonomial_rectangle r hdd') d
      simp [halfMonomial, hdd'.symm] at hR
      change dirCount E d ≤ dirCount (rectangle r d d') d
      omega
  rcases (show s d = r d + 2 ∨ r d + 3 ≤ s d by omega) with hk | hk
  · have hs' : s = r + unitVec d + unitVec d :=
      hsite _ _ (by rw [e1, e1]; omega) (by rw [e2, e2]; omega) (by rw [e5, e5]; omega)
    refine ⟨r, Finset.Subset.antisymm (fun b hb ↦ ?_) (fun b hb ↦ ?_)⟩
    · rcases hmem b hb with hbd | rfl | rfl
      · have hb' : b ∈ E.filter (fun b ↦ b.2 = d) := Finset.mem_filter.mpr ⟨hb, hbd⟩
        rw [← hfilt] at hb'
        exact (Finset.mem_filter.mp hb').1
      · simp [rectangle]
      · rw [hs']
        simp [rectangle]
    · by_cases hbd : b.2 = d
      · exact hd4 b hb hbd
      · simp only [rectangle, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hbd
        · exact absurd rfl hbd
        · exact absurd rfl hbd
        · exact absurd rfl hbd
        · exact hr
        · rw [← hs']
          exact hs
  · -- `s d ≥ r d + 3` is impossible: `E` would have a fifth `d`-bond
    exfalso
    have h3 : (r + unitVec d + unitVec d, d) ∈ E :=
      hseg _ (by rw [e5, e5]) (Or.inl (by rw [e2, e2])) (by rw [e1, e1]; omega)
        (by rw [e1, e1]; omega)
    have h4 : (r + unitVec d + unitVec d, d) ∈ (rectangle r d d').filter (fun b ↦ b.2 = d) := by
      rw [hfilt]
      exact Finset.mem_filter.mpr ⟨h3, rfl⟩
    simp only [Finset.mem_filter, rectangle, Finset.mem_insert, Finset.mem_singleton] at h4
    obtain ⟨h4 | h4 | h4 | h4 | h4 | h4, -⟩ := h4
    all_goals first
      | exact hdd' (congrArg Prod.snd h4)
      | (have h5 := congrArg (fun b : Bond ↦ b.1 d) h4
         simp only [e1, e3] at h5
         omega)

/-- The even sub-bond-sets of a box with half-monomial `q_d² q_{d'}` are its `2 × 1` rectangles
in the `(d, d')` plane: there are `∏ i, (L i - e i)` of them (`e = 2 e_d + e_{d'}`). -/
theorem card_filter_halfMonomial_eq_rectangle (L : Fin 3 → ℕ) {d d' : Fin 3} (hdd' : d ≠ d') :
    ((evenSubsets (bonds (box L))).filter
      (halfMonomial · = Finsupp.single d 2 + Finsupp.single d' 1)).card =
        ∏ i, (L i - if i = d then 2 else if i = d' then 1 else 0) := by
  set T : Finset Site := Fintype.piFinset fun i ↦
    Finset.Ico (0 : ℤ) ((L i - if i = d then 2 else if i = d' then 1 else 0 : ℕ) : ℤ) with hTdef
  have hT : ∀ x, x ∈ T ↔ rectangle x d d' ⊆ bonds (box L) := fun x ↦ by
    rw [rectangle_subset_bonds_box_iff L x hdd', hTdef, Fintype.mem_piFinset]
    simp only [Finset.mem_Ico]
  have hfilter : (evenSubsets (bonds (box L))).filter
      (halfMonomial · = Finsupp.single d 2 + Finsupp.single d' 1) =
        T.image fun x ↦ rectangle x d d' := by
    ext E
    simp only [Finset.mem_filter, mem_evenSubsets, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, hE⟩, hm⟩
      obtain ⟨x, rfl⟩ := exists_eq_rectangle hE hdd' hm
      exact ⟨x, (hT x).2 hsub, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨(hT x).1 hx, isEvenSet_rectangle x hdd'⟩, halfMonomial_rectangle x hdd'⟩
  rw [hfilter, Finset.card_image_of_injective _ (rectangle_injective hdd'), hTdef,
    Fintype.card_piFinset]
  simp

/-- The coefficient of `q_d² q_{d'}` (`d ≠ d'`) in `f` is `1`. -/
theorem coeff_rect_htFreeEnergy {d d' : Fin 3} (hdd' : d ≠ d') :
    MvPowerSeries.coeff (Finsupp.single d 2 + Finsupp.single d' 1) htFreeEnergy = 1 := by
  have hm0 : Finsupp.single d 2 + Finsupp.single d' 1 ≠ 0 := fun h ↦ by
    simpa [Finsupp.single_apply, Ne.symm hdd'] using DFunLike.congr_fun h d
  have hdeg : (Finsupp.single d 2 + Finsupp.single d' 1).degree ≤ 3 := by simp
  rw [coeff_htFreeEnergy_eq_sum _ {fun i ↦ if i = d then 2 else if i = d' then 1 else 0}
    (fun _ ↦ 1) fun L ↦ ?_]
  · simp
  · rw [coeff_logSeries_eq_coeff_halfSeries _ hm0 hdeg, coeff_halfSeries,
      card_filter_halfMonomial_eq_rectangle L hdd', Finset.sum_singleton, one_mul, Nat.cast_prod]

end Ising3D
