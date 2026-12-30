import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

namespace SiegelZilberPink.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

private lemma closed_subset {W : Set A} (hW : Closed X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma closed_inter {Y Z : Set A} (hY : Closed X 𝓕 Y) (hZ : Closed X 𝓕 Z) :
    Closed X 𝓕 (Y ∩ Z) := by
  obtain ⟨T, hT, rfl⟩ := hY
  obtain ⟨U, hU, rfl⟩ := hZ
  refine ⟨T ∪ U, Set.union_subset hT hU, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hX, hT⟩, -, hU⟩
    exact ⟨hX, fun f hf => hf.elim (hT f) (hU f)⟩
  · rintro ⟨hX, h⟩
    exact ⟨⟨hX, fun f hf => h f (Or.inl hf)⟩, hX, fun f hf => h f (Or.inr hf)⟩

private lemma closed_sUnion_and_subset_of_finite (hN : Noeth X 𝓕) (𝒞 : Set (Set A))
    (h𝒞 : 𝒞.Finite) (hc : ∀ Y ∈ 𝒞, Closed X 𝓕 Y) :
    Closed X 𝓕 (⋃₀ 𝒞) ∧ ∀ W, Subvariety X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y := by
  obtain ⟨t, rfl⟩ := h𝒞.exists_finset_coe
  clear h𝒞
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hN.empty, fun W hW hsub => ?_⟩
    obtain ⟨x, hx⟩ := hW.2.1
    simpa using hsub hx
  | insert a t ha ih =>
    simp only [Finset.coe_insert, Set.mem_insert_iff, forall_eq_or_imp] at hc ⊢
    obtain ⟨hcl, hsub⟩ := ih hc.2
    rw [Set.sUnion_insert]
    refine ⟨hN.union _ _ hc.1 hcl, fun W hW hWsub => ?_⟩
    rcases hW.2.2 _ _ hc.1 hcl hWsub with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · obtain ⟨Y, hY, hWY⟩ := hsub W hW h
      exact ⟨Y, Or.inr hY, hWY⟩

private lemma exists_finite_subvariety_cover (hN : Noeth X 𝓕) (W : Set A) (hW : Closed X 𝓕 W) :
    ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, Subvariety X 𝓕 D ∧ D ⊆ W) ∧ W = ⋃₀ 𝒟 := by
  by_contra hne
  obtain ⟨Y, ⟨hYc, hY⟩, hmin⟩ := hN.wf
    {Y | Closed X 𝓕 Y ∧ ¬ ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, Subvariety X 𝓕 D ∧ D ⊆ Y) ∧
      Y = ⋃₀ 𝒟} ⟨W, hW, hne⟩ (fun Y hY => hY.1)
  apply hY
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · exact ⟨∅, Set.finite_empty, by simp, by simp⟩
  by_cases hirr : ∀ Y₁ Y₂, Closed X 𝓕 Y₁ → Closed X 𝓕 Y₂ → Y ⊆ Y₁ ∪ Y₂ → Y ⊆ Y₁ ∨ Y ⊆ Y₂
  · refine ⟨{Y}, Set.finite_singleton Y, fun D hD => ?_, (Set.sUnion_singleton Y).symm⟩
    rw [Set.mem_singleton_iff.mp hD]
    exact ⟨⟨hYc, hYne, hirr⟩, le_rfl⟩
  push Not at hirr
  obtain ⟨Y₁, Y₂, h₁, h₂, hsub, hn₁, hn₂⟩ := hirr
  have cover : ∀ Z, Closed X 𝓕 Z → ¬ Y ⊆ Z → ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧
      (∀ D ∈ 𝒟, Subvariety X 𝓕 D ∧ D ⊆ Y ∩ Z) ∧ Y ∩ Z = ⋃₀ 𝒟 := by
    intro Z hZ hYZ
    by_contra hno
    have hle := hmin ⟨closed_inter hYc hZ, hno⟩ Set.inter_subset_left
    exact hYZ fun x hx => (hle hx).2
  obtain ⟨𝒟₁, hf₁, hD₁, he₁⟩ := cover Y₁ h₁ hn₁
  obtain ⟨𝒟₂, hf₂, hD₂, he₂⟩ := cover Y₂ h₂ hn₂
  refine ⟨𝒟₁ ∪ 𝒟₂, hf₁.union hf₂, ?_, ?_⟩
  · rintro D (hD | hD)
    · exact ⟨(hD₁ D hD).1, (hD₁ D hD).2.trans Set.inter_subset_left⟩
    · exact ⟨(hD₂ D hD).1, (hD₂ D hD).2.trans Set.inter_subset_left⟩
  · rw [Set.sUnion_union, ← he₁, ← he₂, ← Set.inter_union_distrib_left,
      Set.inter_eq_left.mpr hsub]

private lemma finite_maximal_and_eq_sUnion (hN : Noeth X 𝓕) (W : Set A) (hW : Closed X 𝓕 W) :
    {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
      W = ⋃₀ {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y} := by
  obtain ⟨𝒟, hf, hD, he⟩ := exists_finite_subvariety_cover hN W hW
  have hcl : ∀ D ∈ 𝒟, Closed X 𝓕 D := fun D hD' => (hD D hD').1.1
  have key : ∀ M, Maximal (· ∈ 𝒟) M → Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) M := by
    intro M hM
    refine ⟨hD M hM.1, fun Y hY hMY => ?_⟩
    obtain ⟨D, hD', hYD⟩ := (closed_sUnion_and_subset_of_finite hN 𝒟 hf hcl).2 Y hY.1
      (he ▸ hY.2)
    exact hYD.trans (hM.2 hD' (hMY.trans hYD))
  refine ⟨hf.subset fun M hM => ?_, ?_⟩
  · obtain ⟨D, hD', hMD⟩ := (closed_sUnion_and_subset_of_finite hN 𝒟 hf hcl).2 M hM.1.1
      (he ▸ hM.1.2)
    have hDM : D ⊆ M := hM.2 (hD D hD') hMD
    exact (Set.Subset.antisymm hMD hDM) ▸ hD'
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun M hM => hM.1.2)
    rw [he] at hx
    obtain ⟨D, hD', hxD⟩ := hx
    obtain ⟨M, hDM, hM⟩ := hf.exists_le_maximal hD'
    exact ⟨M, key M hM, hDM hxD⟩

private lemma bddAbove_chains (hN : Noeth X 𝓕) (W : Set A) : BddAbove (chains X 𝓕 W) :=
by
  refine BddAbove.mono ?_ hN.bdd
  rintro _ ⟨c, hc, hcW⟩
  exact ⟨c, hc, fun i => ⟨(hcW i).1, closed_subset (hcW i).1.1⟩⟩

private lemma dim_mono (hN : Noeth X 𝓕) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le_csSup' (bddAbove_chains hN W') fun _ ⟨c, hc, hcW⟩ =>
    ⟨c, hc, fun i => ⟨(hcW i).1, (hcW i).2.trans h⟩⟩

private lemma isGreatest_chains (hN : Noeth X 𝓕) {W : Set A} (hW : Subvariety X 𝓕 W) :
    IsGreatest (chains X 𝓕 W) (dim X 𝓕 W) := by
  have hne : (chains X 𝓕 W).Nonempty :=
    ⟨0, fun _ => W, fun i j hij => absurd hij (by omega), fun _ => ⟨hW, le_rfl⟩⟩
  exact ⟨Nat.sSup_mem hne (bddAbove_chains hN W), fun _ hm => le_csSup (bddAbove_chains hN W) hm⟩

private lemma succ_mem_chains {W W' : Set A} {n : ℕ} (hn : n ∈ chains X 𝓕 W)
    (hW' : Subvariety X 𝓕 W') (h : W ⊂ W') : n + 1 ∈ chains X 𝓕 W' := by
  obtain ⟨c, hc, hcW⟩ := hn
  let c' : Fin (n + 2) → Set A := Fin.snoc (α := fun _ => Set A) c W'
  refine ⟨c', fun i j hij => ?_, fun i => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast k => simpa [c'] using Set.ssubset_of_subset_of_ssubset (hcW k).2 h
    | cast k =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast l => simpa [c'] using hc (Fin.castSucc_lt_castSucc_iff.mp hij)
  · induction i using Fin.lastCases with
    | last => simpa [c'] using hW'
    | cast k => simpa [c'] using ⟨(hcW k).1, (hcW k).2.trans h.subset⟩

private lemma dim_lt_dim (hN : Noeth X 𝓕) {W W' : Set A} (hW : Subvariety X 𝓕 W)
    (hW' : Subvariety X 𝓕 W') (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' :=
  Nat.lt_of_succ_le
    (le_csSup (bddAbove_chains hN W') (succ_mem_chains (isGreatest_chains hN hW).1 hW' h))

theorem N1_holds : N1 := by
  intro A X 𝓕 hN
  exact ⟨fun _ _ => closed_inter, finite_maximal_and_eq_sUnion hN,
    closed_sUnion_and_subset_of_finite hN, fun _ _ => dim_mono hN,
    fun _ hW => ⟨isGreatest_chains hN hW, fun _ hW' => dim_lt_dim hN hW hW'⟩⟩

end SiegelZilberPink.F
