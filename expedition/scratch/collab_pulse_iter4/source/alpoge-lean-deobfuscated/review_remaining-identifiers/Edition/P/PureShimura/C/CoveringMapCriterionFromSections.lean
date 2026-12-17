/- Reading edition
Proves uniqueness and openness of continuous local sections of a local homeomorphism to
show that a locally compactly fiber-transitive local homeomorphism is a covering map.
-/

import Mathlib
import P.PureShimura.M.ModelValuationInterfaceStatements

set_option autoImplicit false

namespace PureShimura2.ModelValuationsAndHeights

open Topology Filter Set

def IsContinuousSectionOn {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) (V : Set B) (s : B → E) : Prop := ContinuousOn s V ∧ ∀ c ∈ V, p (s c) = c

theorem continuous_section_unique_on {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) (hVc : IsPreconnected V) {s s' : B → E}
    (hs : IsContinuousSectionOn p V s) (hs' : IsContinuousSectionOn p V s') {c₀ : B} (hc₀ : c₀ ∈ V) (h0 : s c₀ = s' c₀) :
    ∀ c ∈ V, s c = s' c := by
  set u := {c | ∀ᶠ c' in 𝓝 c, s c' = s' c'}
  set v := V ∩ (fun c => (s c, s' c)) ⁻¹' (Set.diagonal E)ᶜ
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hvOpen : IsOpen v := (hs.1.prodMk hs'.1).isOpen_inter_preimage hV isClosed_diagonal.isOpen_compl
  have hcover : V ⊆ u ∪ v := by
    intro c hc
    by_cases heq : s c = s' c
    · left
      have hmem : s c ∈ p ⁻¹' U := by
        show p (s c) ∈ U
        rw [hs.2 c hc]; exact hVU hc
      obtain ⟨e, hxe, hpe⟩ := hloc (s c) hmem
      have h1 : ∀ᶠ c' in 𝓝 c, s c' ∈ e.source :=
        (hs.1.continuousAt (hV.mem_nhds hc)).preimage_mem_nhds (e.open_source.mem_nhds hxe)
      have h2 : ∀ᶠ c' in 𝓝 c, s' c' ∈ e.source :=
        (hs'.1.continuousAt (hV.mem_nhds hc)).preimage_mem_nhds (e.open_source.mem_nhds (heq ▸ hxe))
      filter_upwards [h1, h2, hV.mem_nhds hc] with c' h1 h2 h3
      apply e.injOn h1 h2
      rw [← hpe, hs.2 c' h3, hs'.2 c' h3]
    · right; exact ⟨hc, fun h => heq h⟩
  have hdisj : V ∩ (u ∩ v) = ∅ := by
    ext c
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨-, hcu, hSpec⟩
    exact hSpec.2 hcu.self_of_nhds
  rcases (isPreconnected_iff_subset_of_disjoint.1 hVc) u v hu hvOpen hcover hdisj with h | h
  · intro c hc; exact (h hc).self_of_nhds
  · exact absurd h0 (h hc₀).2

theorem isOpen_image_of_section {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hp : Continuous p) (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) {s : B → E} (hs : IsContinuousSectionOn p V s) {W : Set B} (hWV : W ⊆ V)
    (hW : IsOpen W) : IsOpen (s '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨c, hc, rfl⟩
  have hmem : s c ∈ p ⁻¹' U := by
    show p (s c) ∈ U
    rw [hs.2 c (hWV hc)]; exact hVU (hWV hc)
  obtain ⟨e, hxe, hpe⟩ := hloc (s c) hmem
  have hOpenInter : IsOpen (W ∩ (V ∩ s ⁻¹' e.source)) :=
    hW.inter (hs.1.isOpen_inter_preimage hV e.open_source)
  have hO : IsOpen (e.source ∩ p ⁻¹' (W ∩ (V ∩ s ⁻¹' e.source))) :=
    e.open_source.inter (hOpenInter.preimage hp)
  refine Filter.mem_of_superset (hO.mem_nhds ⟨hxe, ?_⟩) ?_
  · show p (s c) ∈ W ∩ (V ∩ s ⁻¹' e.source)
    rw [hs.2 c (hWV hc)]; exact ⟨hc, hWV hc, hxe⟩
  · rintro y ⟨hy, hpyMem, hyV, hMemSource⟩
    refine ⟨p y, hpyMem, ?_⟩
    apply e.injOn hMemSource hy
    rw [← hpe, hs.2 _ hyV]

theorem isCoveringMapOn_of_compact_orbit {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B]
    [LocallyConnectedSpace B]
    (p : E → B) (U : Set B) (G : Set (E → E)) (hp : Continuous p) (hU : IsOpen U)
    (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hG : ∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x)
    (hK : ∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) :
    IsCoveringMapOn p U := by
  intro b hb
  obtain ⟨K, hKc, hKSpec⟩ := hK b hb
  have hFiberSubU : ∀ e ∈ K ∩ p ⁻¹' {b}, e ∈ p ⁻¹' U := fun e he => by
    have h2 : p e = b := he.2
    show p e ∈ U
    rw [h2]; exact hb
  choose ch hSource6 hChartEq using hloc
  have hFc : IsCompact (K ∩ p ⁻¹' {b}) := hKc.inter_right (isClosed_singleton.preimage hp)
  have hDiscrete : IsDiscrete (K ∩ p ⁻¹' {b}) :=
    IsDiscrete.of_openPartialHomeomorph p inter_subset_right
      (fun e he => ⟨ch e (hFiberSubU e he), hSource6 e (hFiberSubU e he), (hChartEq e (hFiberSubU e he)).symm⟩)
  have hFiberFinite : (K ∩ p ⁻¹' {b}).Finite := hFc.finite hDiscrete
  have : Finite ↥(K ∩ p ⁻¹' {b}) := hFiberFinite.to_subtype
  set W := ⋃ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (hFiberSubU k.1 k.2)).source with hCast2
  have hOpenW : IsOpen W := isOpen_iUnion fun k => (ch k.1 (hFiberSubU k.1 k.2)).open_source
  have hC : IsClosed (p '' (K \ W)) := ((hKc.diff hOpenW).image hp).isClosed
  have hbNotMemImg : b ∉ p '' (K \ W) := by
    rintro ⟨k, ⟨hkMemK, hMem59⟩, hpk⟩
    apply hMem59
    exact mem_iUnion.2 ⟨⟨k, hkMemK, hpk⟩, hSource6 k _⟩
  have hbMemTarget : ∀ k : ↥(K ∩ p ⁻¹' {b}), b ∈ (ch k.1 (hFiberSubU k.1 k.2)).target := by
    intro k
    have h1 := (ch k.1 (hFiberSubU k.1 k.2)).map_source (hSource6 k.1 (hFiberSubU k.1 k.2))
    rw [← hChartEq k.1 (hFiberSubU k.1 k.2)] at h1
    have h2 : p k.1 = b := k.2.2
    rwa [h2] at h1
  have hN : U ∩ (p '' (K \ W))ᶜ ∩ (⋂ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (hFiberSubU k.1 k.2)).target) ∩
      {b' | ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k} ∈ 𝓝 b :=
    inter_mem (inter_mem (inter_mem (hU.mem_nhds hb) (hC.isOpen_compl.mem_nhds hbNotMemImg))
      ((Filter.iInter_mem).2 fun k => (ch k.1 (hFiberSubU k.1 k.2)).open_target.mem_nhds (hbMemTarget k))) hKSpec
  obtain ⟨V, ⟨hVo, hbV, hVConn⟩, hVSub⟩ := (LocallyConnectedSpace.open_connected_basis b).mem_iff.1 hN
  have hVU : V ⊆ U := fun c hc => (hVSub hc).1.1.1
  have hLocalHomeoOn : IsLocalHomeomorphOn p (p ⁻¹' U) := fun x hx => ⟨ch x hx, hSource6 x hx, hChartEq x hx⟩
  have hExistsSection : ∀ x, p x ∈ V → ∃ s, IsContinuousSectionOn p V s ∧ s (p x) = x := by
    intro x hx
    obtain ⟨⟨⟨-, hxC⟩, hxInterTarget⟩, hxSpec⟩ := hVSub hx
    obtain ⟨g, hg, k, hk, rfl⟩ := hxSpec x rfl
    have hpk : p k = p (g k) := ((hG g hg).2 k).symm
    have hMem59 : k ∈ W := by
      by_contra hMem59
      exact hxC ⟨k, ⟨hk, hMem59⟩, hpk⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hMem59
    set e := ch j.1 (hFiberSubU j.1 j.2) with he
    have hVSubTarget : V ⊆ e.target := fun c hc => mem_iInter.1 (hVSub hc).1.2 j
    refine ⟨fun c => g (e.symm c), ⟨(hG g hg).1.comp_continuousOn (e.continuousOn_symm.mono hVSubTarget), ?_⟩, ?_⟩
    · intro c hc
      show p (g (e.symm c)) = c
      rw [(hG g hg).2, hChartEq j.1 (hFiberSubU j.1 j.2)]
      exact e.right_inv (hVSubTarget hc)
    · show g (e.symm (p (g k))) = g k
      rw [← hpk, hChartEq j.1 (hFiberSubU j.1 j.2), ← he, e.left_inv hj]
  have hdisc : DiscreteTopology ↥(p ⁻¹' {b}) :=
    (IsDiscrete.of_openPartialHomeomorph p (subset_refl (p ⁻¹' {b}))
      (fun e he => by
        have hmem : e ∈ p ⁻¹' U := by
          have h2 : p e = b := he
          show p e ∈ U
          rw [h2]; exact hb
        exact ⟨ch e hmem, hSource6 e hmem, (hChartEq e hmem).symm⟩)).to_subtype
  rcases isEmpty_or_nonempty ↥(p ⁻¹' {b}) with hemp | hNonzero
  · refine IsEvenlyCovered.of_preimage_eq_empty _ (hVo.mem_nhds hbV) ?_
    ext x
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨s, hs, -⟩ := hExistsSection x hx
    exact hemp.false ⟨s b, hs.2 b hbV⟩
  · have hσ : ∀ i : ↥(p ⁻¹' {b}), ∃ s, IsContinuousSectionOn p V s ∧ s b = i.1 := fun i => by
      have h2 : p i.1 = b := i.2
      obtain ⟨s, hs, hsi⟩ := hExistsSection i.1 (by rw [h2]; exact hbV)
      exact ⟨s, hs, by rw [h2] at hsi; exact hsi⟩
    choose σ hMaps2 hSection8 using hσ
    have : Nonempty (B → E) := ⟨fun _ => (Classical.arbitrary ↥(p ⁻¹' {b})).1⟩
    have hPreimageInterImg : ∀ i {W' : Set B}, W' ⊆ V → p ⁻¹' W' ∩ σ i '' V = σ i '' W' := by
      intro i W' hW'
      ext y
      constructor
      · rintro ⟨hy, c, hc, rfl⟩
        have : p (σ i c) = c := (hMaps2 i).2 c hc
        exact ⟨c, by rw [mem_preimage, this] at hy; exact hy, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, c, hW' hc, rfl⟩
        rw [mem_preimage, (hMaps2 i).2 c (hW' hc)]; exact hc
    have hSheetInj : ∀ i j : ↥(p ⁻¹' {b}), ∀ c ∈ V, ∀ c' ∈ V, σ i c = σ j c' → i = j := by
      intro i j c hc c' hc' h
      have hcc : c = c' := by
        have := congrArg p h
        rwa [(hMaps2 i).2 c hc, (hMaps2 j).2 c' hc'] at this
      subst hcc
      have := continuous_section_unique_on hLocalHomeoOn hVU hVo hVConn.isPreconnected (hMaps2 i) (hMaps2 j) hc h b hbV
      apply Subtype.ext
      rw [← hSection8 i, ← hSection8 j, this]
    let t := hVo.trivializationDiscrete (f := p) (fun i : ↥(p ⁻¹' {b}) => σ i '' V) V
      (fun i W' hW' => by
        rw [hPreimageInterImg i hW']
        constructor
        · intro hWSub2
          exact isOpen_image_of_section hp hLocalHomeoOn hVU hVo (hMaps2 i) hW' hWSub2
        · intro hO
          have h1 := (hMaps2 i).1.isOpen_inter_preimage hVo hO
          convert h1 using 1
          ext c
          constructor
          · intro hc; exact ⟨hW' hc, c, hc, rfl⟩
          · rintro ⟨hc, c', hc', hcc⟩
            have := congrArg p hcc
            rw [(hMaps2 i).2 c' (hW' hc'), (hMaps2 i).2 c hc] at this
            rw [← this]; exact hc'
            )
      (fun i => by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
        have e1 := (hMaps2 i).2 c hc
        have e2 := (hMaps2 i).2 c' hc'
        rw [e1, e2] at h
        rw [h])
      (fun i c hc => ⟨σ i c, ⟨c, hc, rfl⟩, (hMaps2 i).2 c hc⟩)
      (fun i j hij => by
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
        exact hij (hSheetInj j i c' hc' c hc h).symm)
      (fun x hx => by
        obtain ⟨s, hs, hsx⟩ := hExistsSection x hx
        set i : ↥(p ⁻¹' {b}) := ⟨s b, hs.2 b hbV⟩
        have := continuous_section_unique_on hLocalHomeoOn hVU hVo hVConn.isPreconnected hs (hMaps2 i) hbV (hSection8 i).symm (p x) hx
        exact mem_iUnion.2 ⟨i, p x, hx, by rw [← this, hsx]⟩)
    exact IsEvenlyCovered.of_trivialization (t := t) hbV


theorem covering_map_criterion : PeriodRepresentationOfChartBounds := by
  intro E B _ _ _ _ _
  exact isCoveringMapOn_of_compact_orbit

end PureShimura2.ModelValuationsAndHeights
