import BorsukRigidity

/-!
Push a mod-two cycle through a simplicial coloring. A simplex contributing
a prescribed codimension-one color set twice is counted with multiplicity
two even when its two faces have the same set of colors.
-/

namespace OAI.BorsukNine
open Finset BorsukIncidence

variable {V C : Type} [DecidableEq V] [DecidableEq C] {k : ℕ}

private theorem double_deletion (A : Finset V) (c : V → C) (t : Finset C)
    (ha : A.card = t.card + 1) (hsmall : (A.image c).card ≠ A.card)
    (x : V) (hx : x ∈ A) (hx' : (A.erase x).image c = t) :
    (A.filter fun v => (A.erase v).image c = t).card = 2 := by
  have sub : t ⊆ A.image c := hx' ▸ image_subset_image (erase_subset x A)
  have lim : (A.image c).card ≤ A.card := card_image_le
  have hall := eq_of_subset_of_card_le sub (by omega)
  have hcx : c x ∈ (A.erase x).image c := by
    rw [hx',hall]
    exact mem_image_of_mem c hx
  obtain ⟨y,hy,hcy⟩ := mem_image.mp hcx
  obtain ⟨hne,hyA⟩ := mem_erase.mp hy
  have inj : Set.InjOn c (A.erase x : Set V) := by
    apply injOn_of_card_image_eq
    rw [hx',card_erase_of_mem hx]
    omega
  have hy' : (A.erase y).image c = t := by
    rw [hall]
    apply Subset.antisymm (image_subset_image (erase_subset _ _))
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    by_cases h : z = y
    · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨hne.symm,hx⟩,by rw [h,hcy]⟩
    · exact mem_image_of_mem c (mem_erase.mpr ⟨h,hz⟩)
  refine card_eq_two.mpr ⟨x,y,hne.symm,?_⟩
  ext z
  rw [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz,hz'⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    have hzW : z ∈ A.erase x := mem_erase.mpr ⟨hzx,hz⟩
    have hcz : c z ∈ (A.erase z).image c := by
      rw [hz',hall]
      exact mem_image_of_mem c hz
    obtain ⟨w,hw,hwc⟩ := mem_image.mp hcz
    obtain ⟨hwz,hwA⟩ := mem_erase.mp hw
    by_cases hwx : w = x
    · subst w
      exact Or.inr (inj hzW hy (hwc.symm.trans hcy.symm))
    · exact (hwz (inj (mem_erase.mpr ⟨hwx,hwA⟩) hzW hwc)).elim
  · rintro (rfl | rfl)
    · exact ⟨hx,hx'⟩
    · exact ⟨hyA,hy'⟩

private theorem single_deletion (A : Finset V) (c : V → C) (t : Finset C)
    (ha : A.card = t.card + 1) (hfull : (A.image c).card = A.card)
    (hs : t ⊆ A.image c) :
    (A.filter fun v => (A.erase v).image c = t).card = 1 := by
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card
    (show t.card < (A.image c).card by omega)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  refine card_eq_one.mpr ⟨x,?_⟩
  ext y
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨_,hy⟩
    by_contra hne
    apply hi'
    rw [← hy]
    exact mem_image_of_mem c (mem_erase.mpr ⟨Ne.symm hne,hx⟩)
  · rintro rfl
    refine ⟨hx, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro j hj
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (hs hj)
      have hne : z ≠ y := by rintro rfl; exact hi' hj
      exact mem_image_of_mem c (mem_erase.mpr ⟨hne,hz⟩)
    · exact card_image_le.trans (by rw [card_erase_of_mem hx]; omega)

private theorem deletion_parity (A : Finset V) (c : V → C) (t : Finset C)
    (ha : A.card = k) (ht : t.card + 1 = k) :
    ((A.filter fun v => (A.erase v).image c = t).card : ZMod 2) =
      if (A.image c).card = k ∧ t ⊆ A.image c then 1 else 0 := by
  split
  · next h =>
      rw [single_deletion A c t (ha.trans ht.symm) (h.1.trans ha.symm) h.2, Nat.cast_one]
  · next h =>
      by_cases hne : (A.filter fun v => (A.erase v).image c = t).Nonempty
      · obtain ⟨x,hx⟩ := hne
        obtain ⟨h1,h2⟩ := mem_filter.mp hx
        have hsmall : (A.image c).card ≠ A.card := by
          intro he
          apply h
          refine ⟨he.trans ha,?_⟩
          rw [← h2]
          exact image_subset_image (erase_subset _ _)
        rw [double_deletion A c t (ha.trans ht.symm) hsmall x h1 h2]
        exact ZMod.natCast_self 2
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]

variable [Fintype V]

private theorem face_count (A : Finset V) (c : V → C) (t : Finset C)
    (ha : A.card = t.card + 1) :
    ((univ.filter fun W : Finset V => W.card = t.card ∧ W.image c = t).filter
      (fun W => W ⊆ A)).card =
    (A.filter fun v => (A.erase v).image c = t).card := by
  symm
  apply card_bij (fun v _ => A.erase v)
  · intro v hv
    obtain ⟨hvA,hv'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      by rw [card_erase_of_mem hvA,ha]; omega,hv'⟩, erase_subset _ _⟩
  · intro v hv w _ h
    exact (erase_inj A (mem_filter.mp hv).1).mp h
  · intro W hW
    obtain ⟨hW',hWA⟩ := mem_filter.mp hW
    obtain ⟨_,hsize,hcol⟩ := mem_filter.mp hW'
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
      (show W.card < A.card by omega)
    have he : A.erase x = W := by
      symm
      apply eq_of_subset_of_card_le
      · intro y hy
        exact mem_erase.mpr ⟨by rintro rfl; exact hx' hy,hWA hy⟩
      · rw [card_erase_of_mem hx]
        omega
    exact ⟨x,mem_filter.mpr ⟨hx,by rw [he,hcol]⟩,he⟩

/-- The image facets have even incidence if the domain has even incidence
and each image facet is covered bijectively an odd number of times. -/
theorem even_colored_facets
    (D : Finset (Finset V)) (c : V → C) (F : Finset (Finset C))
    (hd : ∀ A ∈ D, A.card = k)
    (he : ∀ W : Finset V, W.card + 1 = k → Even (D.filter (fun A => W ⊆ A)).card)
    (hf : ∀ B ∈ F, B.card = k)
    (hc : ∀ A ∈ D, (A.image c).card = k → A.image c ∈ F)
    (ho : ∀ B ∈ F, Odd (D.filter (fun A => A.image c = B)).card)
    (t : Finset C) (ht : t.card + 1 = k) :
    Even (F.filter (fun B => t ⊆ B)).card := by
  let R := univ.filter fun W : Finset V => W.card = t.card ∧ W.image c = t
  rw [← ZMod.natCast_eq_zero_iff_even, ← sum_boole]
  calc
    _ = ∑ B ∈ F, ∑ A ∈ D, if A.image c = B then (if t ⊆ B then 1 else 0) else
          (0 : ZMod 2) := by
      apply sum_congr rfl
      intro B hB
      by_cases h : t ⊆ B
      · simp only [ite_eq_left h, sum_boole]
        exact (ZMod.natCast_eq_one_iff_odd.mpr (ho B hB)).symm
      · simp [h]
    _ = ∑ A ∈ D, ((R.filter (fun W => W ⊆ A)).card : ZMod 2) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A hA
      unfold R
      rw [sum_ite_eq, face_count A c t ((hd A hA).trans ht.symm),
        deletion_parity A c t (hd A hA) ht]
      by_cases h : (A.image c).card = k
      · simp [hc A hA h,h]
      · have hn : A.image c ∉ F := fun hb => h (hf _ hb)
        simp [hn,h]
    _ = 0 := by
      simp only [← sum_boole]
      rw [sum_comm]
      apply sum_eq_zero
      intro W hW
      have hsize := (mem_filter.mp hW).2.1
      rw [sum_boole, ZMod.natCast_eq_zero_iff_even]
      exact he W (by omega)

/-- A finite model of a refinement in which each maximal support receives
oddly many nondegenerate top simplices. No purity assumption on the image
or incidence condition on the image faces is required. -/
structure OddFacetRefinement (a : Vector4) (k : ℕ) (P : Block)
    (f g : Vector4 → TenLabel → ℝ) (D : Finset (Finset V)) (c : V → TenLabel) : Prop where
  global : a = 0 → OpenLabels g
  refine : ∀ x, OnSlice a x → ∀ i, 0 < g x i → 0 < f x i
  pairs : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Realized a g {i,j}
  ne : D.Nonempty
  size : ∀ A ∈ D, A.card = k
  closed : ∀ W : Finset V, W.card + 1 = k → Even (D.filter (fun A => W ⊆ A)).card
  realized : ∀ A ∈ D, Realized a g (A.image c)
  odd : ∀ B, Maximal (Realized a g) B →
    Odd (D.filter (fun A => A.image c = B ∧ (A.image c).card = A.card)).card

theorem pure_of_odd_refinement {a : Vector4} {P : Block} {f g : Vector4 → TenLabel → ℝ}
    {D : Finset (Finset V)} {c : V → TenLabel}
    (h : OddFacetRefinement a k P f g D c) : ∃ F, PureLabels a k P f g F := by
  classical
  let F := univ.filter fun B => Maximal (Realized a g) B
  have hmax (B : Block) (hB : B ∈ F) : Maximal (Realized a g) B := (mem_filter.mp hB).2
  have extend (B : Block) (hB : Realized a g B) : ∃ U ∈ F, B ⊆ U := by
    let S := univ.filter (Realized a g)
    obtain ⟨U,hBU,hU⟩ := S.exists_le_maximal
      (show B ∈ S from mem_filter.mpr ⟨mem_univ _,hB⟩)
    refine ⟨U,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hU.1).2,?_⟩,hBU⟩
    exact fun Y hY hUY => hU.2 (mem_filter.mpr ⟨mem_univ _,hY⟩) hUY
  have hsize (B : Block) (hB : B ∈ F) : B.card = k := by
    have ho := h.odd B (hmax B hB)
    obtain ⟨A,hA⟩ := card_pos.mp (Odd.pos ho)
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hA
    exact hb ▸ hc.trans (h.size A ha)
  have hcol (A : Finset V) (hA : A ∈ D) (hf : (A.image c).card = k) :
      A.image c ∈ F := by
    obtain ⟨U,hU,hs⟩ := extend _ (h.realized A hA)
    rw [eq_of_subset_of_card_le hs (by rw [hsize U hU,hf])]
    exact hU
  have hodd (B : Block) (hB : B ∈ F) :
      Odd (D.filter (fun A => A.image c = B)).card := by
    have he : D.filter (fun A => A.image c = B) =
        D.filter (fun A => A.image c = B ∧ (A.image c).card = A.card) := by
      apply filter_congr
      intro A hA
      exact ⟨fun hb => ⟨hb,by rw [hb,hsize B hB,h.size A hA]⟩,And.left⟩
    rw [he]
    exact h.odd B (hmax B hB)
  refine ⟨F,h.global,h.refine,?_,hsize,fun B hB => (hmax B hB).1,extend,h.pairs,
    even_colored_facets D c F h.size h.closed hsize hcol hodd⟩
  obtain ⟨A,hA⟩ := h.ne
  obtain ⟨U,hU,_⟩ := extend _ (h.realized A hA)
  exact ⟨U,hU⟩

/-- The remaining input asks for an odd count on each maximal support
of a finite refinement, on the sphere and on its normal slices. -/
def OddRefinements : Prop :=
  ∀ (a : Vector4) (k : ℕ) (P : Block) (f : Vector4 → TenLabel → ℝ),
    (a = 0 ∧ k = 4 ∨ ‖a‖ = 1 ∧ k = 3) →
    P.card = k * (k + 1) / 2 → OpenLabels f →
    (∀ x, OnSlice a x → ∀ i, 0 < f x i → i ∈ P) →
    ∃ (g : Vector4 → TenLabel → ℝ) (n : ℕ) (D : Finset (Finset (Fin n)))
      (c : Fin n → TenLabel), OddFacetRefinement a k P f g D c

theorem rigidity_of_odd_refinements (h : OddRefinements) : LabelRigidity := by
  intro a k P f ha hp hf hpal
  obtain ⟨g,_,_,_,hg⟩ := h a k P f ha hp hf hpal
  exact ⟨g,pure_of_odd_refinement hg⟩

theorem borsuk_of_odd_refinements (h : OddRefinements) :
    IsCompact projectorSet ∧
    projectorSet ⊆ traceOneSymmetric ∧
    Metric.diam projectorSet = Real.sqrt 2 ∧
    ¬ HasTenSmallCover :=
  borsuk_of_rigidity (rigidity_of_odd_refinements h)

end OAI.BorsukNine
