import Mathlib
import ZilberPink.ModularCurves.LocalCount.Induction
import ZilberPink.ModularCurves.LocalCount.MatrixSize
import ZilberPink.ModularCurves.LocalCount.CuspRelations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.RelationClassCover

open Metric Finset

noncomputable section

variable {n : ℕ}

def matrixPairEntries (g g' : Matrix (Fin 2) (Fin 2) ℤ) : Fin 8 → ℤ :=
  ![g 0 0, g 0 1, g 1 0, g 1 1, g' 0 0, g' 0 1, g' 1 0, g' 1 1]

theorem matrixAtSlot_zero_matrixPairEntries (g g' : Matrix (Fin 2) (Fin 2) ℤ) : matrixAtSlot 0 (matrixPairEntries g g') = g := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem matrixAtSlot_one_matrixPairEntries (g g' : Matrix (Fin 2) (Fin 2) ℤ) : matrixAtSlot 1 (matrixPairEntries g g') = g' := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem entry_eq (x : Fin 8 → ℤ) (j : Fin 8) : ∃ s a b : Fin 2, matrixAtSlot s x a b = x j := by
  have hj := j.isLt
  refine ⟨⟨j.val / 4, by omega⟩, ⟨j.val % 4 / 2, by omega⟩, ⟨j.val % 2, by omega⟩, ?_⟩
  simp only [matrixAtSlot, Matrix.of_apply]
  exact congrArg x (Fin.ext (show 4 * (j.val / 4) + 2 * (j.val % 4 / 2) + j.val % 2 = j.val by omega))

theorem far_bound {P : Piece n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : Setup P S i k i' k' v1 v2) :
    (∀ s ∈ S0 S i k i' k', P.e s = 0) ∨ ∃ CF : ℝ, ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ PieceRelationSet P i k i' k' X ∧ CF * X < u.im}.Finite ∧
      ({u | u ∈ PieceRelationSet P i k i' k' X ∧ CF * X < u.im}.ncard : ℝ) ≤ CF := by
  by_cases h0 : ∀ s ∈ S0 S i k i' k', P.e s = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨s, hs0, hes⟩ := h0
  have hz : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∈ S0 S i k i' k' ∨ P.e a = 0 := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Or.inl (Finset.mem_inter.2 ⟨haS, ha⟩)
    · exact Or.inr (e_zero P a (hs.1 a haS))
  have hpos : 0 < P.e s := Nat.pos_of_ne_zero hes
  have hs4 : s = i ∨ s = k ∨ s = i' ∨ s = k' := by
    have := (Finset.mem_inter.1 hs0).2
    simpa using this
  have hpair : (0 < P.e i ∨ 0 < P.e k) ∨ (0 < P.e i' ∨ 0 < P.e k') := by
    rcases hs4 with h | h | h | h
    · exact Or.inl (Or.inl (h ▸ hpos))
    · exact Or.inl (Or.inr (h ▸ hpos))
    · exact Or.inr (Or.inl (h ▸ hpos))
    · exact Or.inr (Or.inr (h ▸ hpos))
  rcases hpair with hp | hp
  · obtain ⟨C, hC⟩ := ZilberPinkModularCurves.H.cuspRelationCount_holds n P (S0 S i k i' k') i k hs.2.1 (hz i (by simp))
      (hz k (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ PieceRelationSet P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          MobiusRel g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → NotScalar g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g, hm, hd, hn⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩
  · obtain ⟨C, hC⟩ := ZilberPinkModularCurves.H.cuspRelationCount_holds n P (S0 S i k i' k') i' k' hs.2.1 (hz i' (by simp))
      (hz k' (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ PieceRelationSet P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          MobiusRel g (P.β u i') (P.β u k') ∧ (g.det : ℝ) ≤ X ∧ (i' = k' → NotScalar g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g', hm', hd', hn'⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩

theorem main {P : Piece n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : Setup P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (PieceRelationSet P i k i' k' X).Finite ∧ ((PieceRelationSet P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε := by
  classical
  obtain ⟨C8, T1, hcl⟩ := claim hs (ε / 42) (by positivity) 6 le_rfl 1 le_rfl
  obtain ⟨C7, hC7⟩ := ZilberPinkModularCurves.H.matrixSizeBound_holds n P
  obtain ⟨CF, hCF⟩ : ∃ CF : ℝ, (∀ s ∈ S0 S i k i' k', P.e s = 0) ∨ ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ PieceRelationSet P i k i' k' X ∧ CF * X < u.im}.Finite ∧
      ({u | u ∈ PieceRelationSet P i k i' k' X ∧ CF * X < u.im}.ncard : ℝ) ≤ CF := by
    rcases far_bound hs with h | ⟨CF, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨CF, Or.inr h⟩
  have hK0 : 0 ≤ |C7| + |CF| + (T1 : ℝ) + 6 := by positivity
  refine ⟨|CF| + |C8| * (|C7| + |CF| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)), fun X hX => ?_⟩
  have hXpos : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have hxex : ∀ u ∈ PieceRelationSet P i k i' k' X, ∃ x : Fin 8 → ℤ, ((matrixAtSlot 0 x).det : ℝ) ≤ X ∧
      ((matrixAtSlot 1 x).det : ℝ) ≤ X ∧ MobiusRel (matrixAtSlot 0 x) (P.β u i) (P.β u k) ∧
      MobiusRel (matrixAtSlot 1 x) (P.β u i') (P.β u k') ∧ (i = k → NotScalar (matrixAtSlot 0 x)) ∧
      (i' = k' → NotScalar (matrixAtSlot 1 x)) := by
    rintro u ⟨-, g, g', hd, hd', hm, hm', hn, hn'⟩
    refine ⟨matrixPairEntries g g', ?_⟩
    rw [matrixAtSlot_zero_matrixPairEntries, matrixAtSlot_one_matrixPairEntries]
    exact ⟨hd, hd', hm, hm', hn, hn'⟩
  choose! xf hxf using hxex
  have hleMaxThreshold : T1 ≤ max (max ⌈(|C7| + 1) * X ^ 2⌉₊ ⌈(|CF| + 1) * X⌉₊) (max T1 2) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hTn7 : (|C7| + 1) * X ^ 2 ≤
      ((max (max ⌈(|C7| + 1) * X ^ 2⌉₊ ⌈(|CF| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
  have hTnF : (|CF| + 1) * X ≤
      ((max (max ⌈(|C7| + 1) * X ^ 2⌉₊ ⌈(|CF| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have hTnK : ((max (max ⌈(|C7| + 1) * X ^ 2⌉₊ ⌈(|CF| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) ≤
      (|C7| + |CF| + (T1 : ℝ) + 6) * X ^ 2 := by
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ (|C7| + 1) * X ^ 2 by positivity)
    have a2 := Nat.ceil_lt_add_one (show 0 ≤ (|CF| + 1) * X by positivity)
    have b1 := abs_nonneg C7
    have b2 := abs_nonneg CF
    have b3 : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
    push_cast
    apply max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  set Tn : ℕ := max (max ⌈(|C7| + 1) * X ^ 2⌉₊ ⌈(|CF| + 1) * X⌉₊) (max T1 2) with hTn
  have hpow : (Tn : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1)) ≤
      (|C7| + |CF| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
    have e1 : 3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1) = 21 * (ε / 42) := by push_cast; ring
    rw [e1]
    calc (Tn : ℝ) ^ (21 * (ε / 42)) ≤ ((|C7| + |CF| + (T1 : ℝ) + 6) * X ^ 2) ^ (21 * (ε / 42)) :=
          Real.rpow_le_rpow (by positivity) hTnK (by positivity)
      _ = (|C7| + |CF| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * (X ^ 2) ^ (21 * (ε / 42)) :=
          Real.mul_rpow hK0 (by positivity)
      _ = (|C7| + |CF| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
          congr 1
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hXpos.le]
          congr 1
          push_cast
          ring
  have hXe : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hfin8 : ∀ (Sub : Finset ℂ), (C8 * (Tn : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1))) ≤
      |C8| * ((|C7| + |CF| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by
    intro _
    exact (mul_le_mul_of_nonneg_right (le_abs_self C8) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
  have hsplit : (|CF| + |C8| * (|C7| + |CF| + (T1 : ℝ) + 6) ^ (21 * (ε / 42))) * X ^ ε =
      |CF| * X ^ ε + |C8| * ((|C7| + |CF| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by ring
  have hCFX : |CF| ≤ |CF| * X ^ ε := le_mul_of_one_le_right (abs_nonneg _) hXe
  apply fin_of_bound
  intro Sg hSg
  have hbound : ∀ u ∈ Sg, ∀ j, |(xf u j : ℝ)| ≤ (Tn : ℝ) := by
    intro u hu j
    have hu' := hSg hu
    obtain ⟨hd, hd', hm, hm', -, -⟩ := hxf u hu'
    obtain ⟨s, a, b, hab⟩ := entry_eq (xf u) j
    rw [← hab]
    have hsz : |(matrixAtSlot s (xf u) a b : ℝ)| ≤ C7 * X ^ 2 := by
      fin_cases s
      · exact hC7 X u (matrixAtSlot 0 (xf u)) i k hX hu'.1 hm hd a b
      · exact hC7 X u (matrixAtSlot 1 (xf u)) i' k' hX hu'.1 hm' hd' a b
    have : C7 * X ^ 2 ≤ (|C7| + 1) * X ^ 2 := by nlinarith [le_abs_self C7]
    linarith
  have mk : ∀ Sub : Finset ℂ, Sub ⊆ Sg → ((∀ s ∈ S0 S i k i' k', P.e s = 0) ∨
      ∀ u ∈ Sub, u.im ≤ (Tn : ℝ)) → Hyp P S i k i' k' Sub xf Tn := by
    intro Sub hsub hlast
    exact ⟨fun u hu => (hSg (hsub hu)).1, fun u hu => (hxf u (hSg (hsub hu))).2.2.1,
      fun u hu => (hxf u (hSg (hsub hu))).2.2.2.1,
      fun e u hu => (hxf u (hSg (hsub hu))).2.2.2.2.1 e,
      fun e u hu => (hxf u (hSg (hsub hu))).2.2.2.2.2 e,
      fun u hu => hbound u (hsub hu), hlast⟩
  by_cases hz : ∀ s ∈ S0 S i k i' k', P.e s = 0
  · have hc := hcl Tn Sg xf hleMaxThreshold (mk Sg (subset_refl _) (Or.inl hz)) (state_top _ _ (by norm_num) _ _)
    have := hfin8 Sg
    have : 0 ≤ |CF| * X ^ ε := by positivity
    linarith
  · have hF := hCF.resolve_left hz
    obtain ⟨hFfin, hFcard⟩ := hF X hX
    have hl := hcl Tn (Sg.filter (fun u => u.im ≤ (Tn : ℝ))) xf hleMaxThreshold
      (mk _ (Finset.filter_subset _ _) (Or.inr fun u hu => (Finset.mem_filter.1 hu).2))
      (state_top _ _ (by norm_num) _ _)
    have hhsub : ((Sg.filter (fun u => ¬ u.im ≤ (Tn : ℝ)) : Finset ℂ) : Set ℂ) ⊆
        {u | u ∈ PieceRelationSet P i k i' k' X ∧ CF * X < u.im} := by
      intro u hu
      have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      refine ⟨hSg hu'.1, ?_⟩
      have h1 : CF * X ≤ (|CF| + 1) * X := by nlinarith [le_abs_self CF]
      push Not at hu'
      linarith [hu'.2]
    have hh : ((Sg.filter (fun u => ¬ u.im ≤ (Tn : ℝ))).card : ℝ) ≤ CF := by
      have := Set.ncard_le_ncard hhsub hFfin
      rw [Set.ncard_coe_finset] at this
      exact le_trans (by exact_mod_cast this) hFcard
    have hu : Sg ⊆ Sg.filter (fun u => u.im ≤ (Tn : ℝ)) ∪ Sg.filter (fun u => ¬ u.im ≤ (Tn : ℝ)) := by
      intro u hu
      by_cases h : u.im ≤ (Tn : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have hcu := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hcu' : (Sg.card : ℝ) ≤ ((Sg.filter (fun u => u.im ≤ (Tn : ℝ))).card : ℝ) +
        ((Sg.filter (fun u => ¬ u.im ≤ (Tn : ℝ))).card : ℝ) := by exact_mod_cast hcu
    have := hfin8 Sg
    have := le_abs_self CF
    linarith

end

end ZilberPinkModularCurves.H.RelationClassCover

namespace ZilberPinkModularCurves.H

theorem H8_holds : H8 := by
  intro n P S i k i' k' v1 v2 hc hI hv1S hv1 hv1i hv1k hv2S hv2 ε hε
  exact RelationClassCover.main ⟨hc, hI, hv1S, hv1, hv1i, hv1k, hv2S, hv2⟩ ε hε

end ZilberPinkModularCurves.H
