import Mathlib
import ZilberPink.Modular.PointCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.GL.LowerDescent

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.GL

theorem big_nonempty {α : Type} {T : ℕ → ℝ} {S : SeqOf α} (hT : TT T) (hB : Big T S) :
    ∀ᶠ m in Hy, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem subS_trans' {α : Type} {S₁ S₂ S₃ : SeqOf α} (h₁ : IsSubsequenceOfSets S₁ S₂) (h₂ : IsSubsequenceOfSets S₂ S₃) :
    IsSubsequenceOfSets S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem run_sub {D : Dat} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S S' : Seq D.n 0} {g : Chc D.n}
    (h : Run D T N S g) (hs : IsSubsequenceOfSets S' S) : Run D T N S' g :=
  on_sub h hs

theorem hasEntryRelationOfDegreeLe_of_subsequence {n δ : ℕ} {S S' : Seq n 0} {g : Chc n} {J : Finset (Ent n)}
    (h : HasEntryRelationOfDegreeLe δ S g J) (hs : IsSubsequenceOfSets S' S) : HasEntryRelationOfDegreeLe δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem hasEntryRelationOfDegreeLe_mono {n δ δ' : ℕ} {S : Seq n 0} {g : Chc n} {J : Finset (Ent n)}
    (h : HasEntryRelationOfDegreeLe δ S g J) (hd : δ ≤ δ') : HasEntryRelationOfDegreeLe δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem hasEntryRelation_of_subsequence {n : ℕ} {S S' : Seq n 0} {g : Chc n} {J : Finset (Ent n)}
    (h : HasEntryRelation S g J) (hs : IsSubsequenceOfSets S' S) : HasEntryRelation S' g J := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, hasEntryRelationOfDegreeLe_of_subsequence hδ hs⟩

theorem stateK_sub {n k : ℕ} {S S' : Seq n 0} {g : Chc n} (h : StateK S g k)
    (hs : IsSubsequenceOfSets S' S) : StateK S' g k := by
  obtain ⟨δ, hδ, hJ⟩ := h
  exact ⟨δ, hδ, fun J hJc => hasEntryRelationOfDegreeLe_of_subsequence (hJ J hJc) hs⟩

theorem leadingCoeffCondition_of_subsequence {n : ℕ} {S S' : Seq n 0} {g : Chc n}
    {Pm : Ent n → ℕ → MvPolynomial (Ent n) ℂ} {J0 : Finset (Ent n)} (h : LeadingCoeffCondition S g Pm J0)
    (hs : IsSubsequenceOfSets S' S) : LeadingCoeffCondition S' g Pm J0 :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem deep_sub {D : Dat} {T : ℕ → ℝ} {S S' : Seq D.n 0} {g : Chc D.n} {I : Finset (Fin D.n)}
    {aa dd : ℕ → Fin D.n → ℤ} (h : Deep D T S g I aa dd) (hs : IsSubsequenceOfSets S' S) :
    Deep D T S' g I aa dd :=
  ⟨h.1, h.2.1, on_sub h.2.2 hs⟩

theorem not_hasEntryRelation_empty {n : ℕ} {T : ℕ → ℝ} {S : Seq n 0} {g : Chc n} (hT : TT T) (hB : Big T S)
    (h : HasEntryRelation S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, hG0, hGv, -, hGz⟩, ⟨x, hx⟩⟩ := (hδ.and (big_nonempty hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp hGv)
  have hz := hGz x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply hG0
  rw [hC, hz, map_zero]

theorem relationOrConstantChoiceOfTower_holds : ZilberPinkModular.GL.RelationOrConstantChoiceOfTower := by
  intro tw g5 pf pc g1a g1b g1c g1d n1 n3 g3 g3p g3w g4 l1a l1b l1c l2u l3u D T N S g k J0 hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := l1c pf D T N S g J0.card J0 hT hR hB hK rfl
  have hR1 := run_sub hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, hdeg, hvan, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos J0.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact not_hasEntryRelation_empty hT hB1 hrel
    · exact h0
  obtain ⟨S2, Ti, hs2, hB2, hTi, hOn2⟩ := g1b pf D T N S1 g hT hR1 hB1
  have hR2 := run_sub hR1 hs2
  have hc2 := g1c D T N S2 g Ti hT hR2 hTi hOn2
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin D.n), ∀ i, i ∈ I ↔ D.a i ∈ Ti :=
    ⟨Finset.univ.filter (fun i => D.a i ∈ Ti), fun i => by simp⟩
  have hI2 : EventuallyForAllInSeq S2 (fun m x => ∀ i ∈ I,
      g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) :=
    on_mono hc2 fun m x hx i hi => (hx i).1 ((hI i).mp hi)
  obtain ⟨S3, aa, dd, hs3, hB3, hOn3⟩ := g1d pf pc g1a D T N S2 g I hT hR2 hB2 hI2
  have hR3 := run_sub hR2 hs3
  have hDeep3 : Deep D T S3 g I aa dd := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hI, hI, D.haa i]
    · rw [Finset.disjoint_left]
      intro i hiI hiC
      have hiT : D.a i ∈ T0 D := hTi ((hI i).mp hiI)
      obtain ⟨m, hm, ⟨x, hx⟩⟩ := (hR2.and (big_nonempty hT hB2)).exists
      have hz := (hm x hx).1.2.2.2 i
      have hai : D.a i = i := (hz.2.2.2.2.2 hiC).1
      have hn := (Finset.mem_filter.mp hiT).2.2
      rw [hai] at hn
      exact hn hiC
    · refine ((on_sub hc2 hs3).and hOn3).mono fun m hm x hx i => ⟨fun hi => ?_, fun hi => ?_⟩
      · exact ⟨((hm.1 x hx i).1 ((hI i).mp hi)).1, (hm.2 x hx i hi).1, (hm.2 x hx i hi).2⟩
      · exact (hm.1 x hx i).2 (fun h => hi ((hI i).mpr h))
  obtain ⟨S4, hs4, hB4, hM4⟩ := n1 D.n T S3 hB3
  have hR4 := run_sub hR3 hs4
  obtain ⟨S5, hs5, hB5, hL5⟩ := n3 pf D T N S4 g hT hR4 hB4 hM4
  have hR5 := run_sub hR4 hs5
  have hM5 : HasStableLocalForms T S5 := hasStableLocalForms_of_big_subsequence hM4 hs5 hB5
  have hEq5 : Loc T S5 = Loc T S4 := hM4 S5 hs5 hB5
  have hDeep5 := deep_sub hDeep3 (subS_trans' hs5 hs4)
  have hs51 : IsSubsequenceOfSets S5 S1 := subS_trans' hs5 (subS_trans' hs4 (subS_trans' hs3 hs2))
  obtain ⟨S6, Fr, hs6, hB6, hF⟩ := g3 pf pc D T N S5 g I aa dd hT hR5 hB5 hDeep5
    (fun j hj => hL5 j (by rwa [hEq5] at hj)) Pm δ hdeg (fun e => on_sub (hvan e) hs51)
  have hR6 := run_sub hR5 hs6
  have hs61 : IsSubsequenceOfSets S6 S1 := subS_trans' hs6 hs51
  have hs6S : IsSubsequenceOfSets S6 S := subS_trans' hs61 hs1
  let J0e : Fin J0.card → Ent D.n := fun i => ((J0.equivFin.symm i : J0) : Ent D.n)
  have hJi : Function.Injective J0e := Subtype.val_injective.comp J0.equivFin.symm.injective
  have hJim : Finset.univ.image J0e = J0 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (J0.equivFin.symm i).2
    · intro he
      exact ⟨J0.equivFin ⟨e, he⟩, by simp [J0e]⟩
  have hlc6 : LeadingCoeffCondition S6 g Pm (Finset.univ.image J0e) := by
    rw [hJim]
    exact leadingCoeffCondition_of_subsequence hlc hs61
  obtain ⟨hBx, hInt, hpull⟩ := g3p D T N S6 g (Loc T S5) Pm Fr hT hF
  obtain ⟨S', hs', hB', hex⟩ := tw Fr.Nt Fr.ℓ Fr.na Fr.ℓ1 J0.card T hT.1 (Fr.FrameCoordinatePoints S6) (hBx hB6)
    hF.base Fr.f hF.gen_inF hF.gen_zero Fr.h hF.ℓ1_le (Fr.eg ∘ J0e) (hF.indexMap_injective.comp hJi)
    (hInt J0.card J0e)
  obtain ⟨hps, hpB⟩ := hpull S' hs' hB'
  have hpS : IsSubsequenceOfSets (Fr.pull S6 S') S := subS_trans' hps hs6S
  have hmax : ∀ v, v ∈ Loc T (Fr.pull S6 S') → v ∉ Loc T S5 → False := by
    intro v hv hvn
    rw [hM5 _ (subS_trans' hps hs6) hpB] at hv
    exact hvn hv
  rcases hex with hw | ⟨hk1, hrel⟩ | ⟨hl0, hl1, hcl⟩ | h4 | ⟨hk1, h5⟩
  ·
    obtain ⟨v, hvn, hv⟩ := g3w D T N S6 g (Loc T S5) Pm Fr hT hF S' hs' hw
    exact (hmax v hv hvn).elim
  ·
    refine ⟨Fr.pull S6 S', hpS, hpB, hk1, Or.inl ?_⟩
    have h2 := l2u D T N S6 g (Loc T S5) Pm Fr hT hF J0.card J0e hJi S' hs' hrel
    rwa [hJim] at h2
  ·
    obtain ⟨v, hvn, hv⟩ := l3u D T N S6 g (Loc T S5) Pm Fr hT hF hl1.symm hl0 S' hs' hcl
    exact (hmax v hv hvn).elim
  ·
    exact (l1a g4 D T N S6 g (Loc T S5) Pm Fr J0.card J0e hT hR6 hF hlc6 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', hB'', hR'', hC''⟩ := l1b g5 g4 pf D T N S6 g (Loc T S5) Pm Fr J0.card
      J0e δ hk1 hJi hT hR6 hF hlc6 hδ hdeg S' hs' hB' h5
    exact ⟨S'', subS_trans' hs'' hpS, hB'', hk1, Or.inr ⟨g', hR'', hC''⟩⟩

theorem relationOrConstantChoice_of : ZilberPinkModular.GL.RelationOrConstantChoiceOfTower := relationOrConstantChoiceOfTower_holds

theorem L4_holds : ZilberPinkModular.GL.L4 := by
  intro hL D T N S g hT hR hB
  classical
  have h0 : ∀ (S : Seq D.n 0) (g : Chc D.n), Run D T N S g → Big T S → StateK S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL D T N S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : Seq D.n 0) (g : Chc D.n), Run D T N S g → Big T S →
      StateK S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset (Ent D.n)), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : Seq D.n 0) (δ : ℕ), IsSubsequenceOfSets S' S ∧ Big T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, HasEntryRelationOfDegreeLe δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, subS_refl S, hB, le_rfl, by simp⟩
        · intro J 𝒥' _ ih2 hc
          obtain ⟨S1, δ1, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨S2, hs2, hB2, -, hor⟩ := hL D T N S1 g (k + 1) J hT (run_sub hR hs1) hB1
            (stateK_sub hK hs1) (hc J (Finset.mem_insert_self J 𝒥'))
          rcases hor with ⟨δ2, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨S2, max δ1 δ2, subS_trans' hs2 hs1, hB2, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact hasEntryRelationOfDegreeLe_mono hrel (le_max_right _ _)
            · exact hasEntryRelationOfDegreeLe_mono (hasEntryRelationOfDegreeLe_of_subsequence (hr1 J' hJ') hs2) (le_max_left _ _)
          · exact (h0 S2 g' hR' hB2 (constState0_holds _ S2 g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J hJ => (Finset.mem_powersetCard.mp hJ).2)
      exact ih S' g (run_sub hR hs') hB'
        ⟨δ, hδ, fun J hJ => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ⟩)⟩
  exact key (4 * D.n) S g hR hB (stateK_top S g)

end

end ZilberPinkModular.GL.LowerDescent
