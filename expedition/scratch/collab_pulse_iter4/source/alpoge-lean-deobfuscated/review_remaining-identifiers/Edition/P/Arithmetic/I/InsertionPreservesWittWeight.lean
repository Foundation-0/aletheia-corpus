/- Reading edition
Proves finite sums agree under equivalent predicates and uses this with split slope
formulas to show inserting nodes preserves the Witt weight bound
-/

import P.Arithmetic.N.NodeInsertionSkeleton
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open scoped Classical

theorem finsum_congr_of_iff {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (f : α → ℤ) :
    ∑ᶠ (x) (_ : P x), f x = ∑ᶠ (x) (_ : Q x), f x := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

theorem insertion_preserves_witt_weight : InsertionWeightStep := by
  intro G K hCS L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE hCondFirst hCondSecond
  intro β' a e e' h1 h2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [smul_zero, map_zero] at h1
    exact zero_ne_one h1
  have hg : ∀ i f, ∃ d, M.v i f = b.1 d := fun i => ((K.cover2 L Ω F t hB X b).2 S M.toReductionData5 hM.toIsReductionModel i).2.1
  have sc : ∀ i, ∃ d : Ω, M.v i (d • a) = 1 := fun i => by
    obtain ⟨d, -, hd⟩ := hM.toIsReductionModel.exists_smul_valuation_eq_one (hg i) ha0
    exact ⟨d, hd⟩
  have hsym : ∀ x (β'' : Σ i, Place5 L (S.extendedField C i)),
      (M.modelWithSpecializationAndParameters I sp p).Over x β'' ↔ (M.modelWithSpecializationAndParameters I sp p).Over x (I.other4 β'') := by
    intro x β''
    constructor
    · rintro (h | h)
      · exact Or.inr (h.trans (I.mapEq β'').symm)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (h.trans (I.mapEq β''))
  have hMemOfMapMem : ∀ β : S.ComponentPlace, S.other4 β ∈ S.nodeSupport2 → β ∈ S.nodeSupport2 := fun β hb =>
    (mem_branches_iff_partner_ne_self S β).2 (fun h3 => ((mem_branches_iff_partner_ne_self S _).1 hb) (by rw [S.mapEq, h3]))
  rcases hCondSecond.cases β' with ⟨β, rfl⟩ | ⟨e0, l, rfl⟩
  · by_cases h : β ∈ E
    ·
      let e0 : E := ⟨β, h⟩
      have hk : I.other4 (S.includeDirections C β) = S.insertedLinePlace C e0 none := I.head e0
      have hs : ∀ x, (M.modelWithSpecializationAndParameters I sp p).Over x (S.includeDirections C β) ↔ M.Over x β ∧ (C e0).τ x = none :=
        fun x => (hsym x _).trans (by rw [hk]; exact hCondSecond.cut e0 none x)
      have hm : (C e0).m (e' • a) = 1 := by
        have h3 : (M.modelWithSpecializationAndParameters I sp p).v (I.other4 (S.includeDirections C β)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.other4 β).1
      have := hCS L Ω F t hB X b S M hM β (hE β h).1 (c β) (C e0) (hCondFirst e0) none a e' e d hm h1 hd
      have key : I.toSkeleton.other4 (S.includeDirections C β) = S.insertedLinePlace C e0 none := hk
      rw [key, finsum_congr_of_iff hs]
      split_ifs with hc
      swap
      · exact absurd ((hCondSecond.nodes.1 β).2 (hE β h).1) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero, add_comm]
      rfl
    · by_cases h' : S.other4 β ∈ E
      ·
        let e0 : E := ⟨S.other4 β, h'⟩
        have hk : I.other4 (S.includeDirections C β) = S.insertedLinePlace C e0 (some 0) := by
          have t := I.tail e0
          simp only [e0, S.mapEq] at t
          exact t
        have hs : ∀ x, (M.modelWithSpecializationAndParameters I sp p).Over x (S.includeDirections C β) ↔ M.Over x (S.other4 β) ∧ (C e0).τ x = some 0 :=
          fun x => (hsym x _).trans (by rw [hk]; exact hCondSecond.cut e0 (some 0) x)
        have hm : (C e0).m (e' • a) = 1 := by
          have h3 : (M.modelWithSpecializationAndParameters I sp p).v (I.other4 (S.includeDirections C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc (S.other4 β).1
        have hValDoubleEqOne : M.v (S.other4 (S.other4 β)).1 (e • a) = 1 := by rw [S.mapEq]; exact h1
        have := hCS L Ω F t hB X b S M hM (S.other4 β) (hE _ h').1 (c (S.other4 β)) (C e0) (hCondFirst e0) (some 0) a e' d e
          hm hd hValDoubleEqOne
        have key : I.toSkeleton.other4 (S.includeDirections C β) = S.insertedLinePlace C e0 (some 0) := hk
        rw [key, finsum_congr_of_iff hs]
        split_ifs with hc
        swap
        · exact absurd ((hCondSecond.nodes.1 β).2 (hMemOfMapMem β (hE _ h').1)) hc
        rw [this, if_neg (by simp), if_pos rfl, S.mapEq, add_zero, add_comm]
        rfl
      ·
        have hk := I.keep β h h'
        have h2' : M.v (S.other4 β).1 (e' • a) = 1 := by
          have h3 : (M.modelWithSpecializationAndParameters I sp p).v (I.other4 (S.includeDirections C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        have := hM.slope β a e e' h1 h2'
        have key : I.toSkeleton.other4 (S.includeDirections C β) = S.includeDirections C (S.other4 β) := hk
        rw [key, finsum_congr_of_iff (hCondSecond.keep β h h')]
        split_ifs with hc
        · rw [if_pos ((hCondSecond.nodes.1 β).1 hc)] at this
          exact this
        · rw [if_neg (fun h3 => hc ((hCondSecond.nodes.1 β).2 h3))] at this
          exact this
  ·
    rw [finsum_congr_of_iff (hCondSecond.cut e0 l)]
    rcases l with _ | l'
    · have hk : I.other4 (S.insertedLinePlace C e0 none) = S.includeDirections C e0.1 := by rw [← I.head e0, I.mapEq]
      have h2' : M.v e0.1.1 (e' • a) = 1 := by
        have h3 : (M.modelWithSpecializationAndParameters I sp p).v (I.other4 (S.insertedLinePlace C e0 none)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.other4 e0.1).1
      have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c             e0.1) (C e0) (hCondFirst e0) none a e e' d h1 h2' hd
      have key : I.toSkeleton.other4 (S.insertedLinePlace C e0 none) = S.includeDirections C e0.1 := hk
      rw [key]
      split_ifs with hc
      swap
      · exact absurd ((hCondSecond.nodes.2 e0 none).2 (Or.inl rfl)) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero]
      rfl
    · by_cases hl : l' = 0
      · subst hl
        have hk : I.other4 (S.insertedLinePlace C e0 (some 0)) = S.includeDirections C (S.other4 e0.1) := by rw [← I.tail e0, I.mapEq]
        have h2' : M.v (S.other4 e0.1).1 (e' • a) = 1 := by
          have h3 : (M.modelWithSpecializationAndParameters I sp p).v (I.other4 (S.insertedLinePlace C e0 (some 0))).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc e0.1.1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (hCondFirst e0) (some 0) a e d e' h1 hd h2'
        have key : I.toSkeleton.other4 (S.insertedLinePlace C e0 (some 0)) = S.includeDirections C (S.other4 e0.1) := hk
        rw [key]
        split_ifs with hc
        swap
        · exact absurd ((hCondSecond.nodes.2 e0 (some 0)).2 (Or.inr rfl)) hc
        rw [this, if_neg (by simp), if_pos rfl, add_zero]
        rfl
      · have hnn : S.insertedLinePlace C e0 (some l') ∉ I.toSkeleton.nodeSupport2 := fun hn => by
          rcases (hCondSecond.nodes.2 e0 (some l')).1 hn with h3 | h3 <;> simp_all
        obtain ⟨d, hd⟩ := sc e0.1.1
        obtain ⟨d', hd'⟩ := sc (S.other4 e0.1).1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (hCondFirst e0) (some l') a e d d' h1 hd hd'
        split_ifs with hc
        · exact absurd hc hnn
        rw [this, if_neg (by simp), if_neg (by simpa using hl)]
        simp only [add_zero]
        rfl

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
