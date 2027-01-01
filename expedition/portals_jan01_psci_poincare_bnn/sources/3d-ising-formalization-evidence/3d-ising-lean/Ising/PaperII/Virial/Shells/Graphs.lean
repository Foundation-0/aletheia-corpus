import Ising.PaperII.Virial.Shells.Glue

set_option autoImplicit false

/-!
# The virial shell identity and the central-inversion join, part 5 of 9: `VirSGraphs`

Statements designed on 17 December 2026 for the order-34 pipeline of the hand-off repository
(lemmas L1 and L6 of the research note `report/supporting/numerics_2026_12_17`); the plan is in the
evidence folder `paper2_2026_12_17/design_virial`. Conventions (from the first part):
see `VirSFix`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ## §2 Graphs: the lattice-gas weight and 2-connectivity (L1.10) -/

section graphs

variable {W : Type*} [DecidableEq W] {R : Type*} [CommRing R]

/-- The lattice-gas weight `q^{e_G(S)}` (code convention, `q = 1/y`). -/
def virS_wt (G : SimpleGraph W) [DecidableRel G.Adj] (q : R) (S : Finset W) : R :=
  q ^ p2B_edgesIn G S

/-- The finite vertex set `A` is 2-connected in `G`: the induced graph is connected and, when
`|A| ≥ 3`, stays connected after the removal of any vertex (a single vertex and a single edge
count as 2-connected). -/
def virS_biconn (G : SimpleGraph W) (A : Finset W) : Prop :=
  p2J_conn G A ∧ (3 ≤ A.card → ∀ v ∈ A, p2J_conn G (A.erase v))

/-- The lattice-gas weight is normalised. -/
theorem virS_wt_empty (G : SimpleGraph W) [DecidableRel G.Adj] (q : R) :
    virS_wt G q ∅ = 1 := by
  simp [virS_wt, p2B_edgesIn]

/-- The lattice-gas weight of a single site is one. -/
theorem virS_wt_single (G : SimpleGraph W) [DecidableRel G.Adj] (q : R) (i : W) :
    virS_wt G q {i} = 1 := by
  rw [virS_wt, p2V_edgesIn_single, pow_zero]

omit [DecidableEq W] in
/-- A set of at most one vertex carries no edge. -/
private theorem virS_aux_gr_not_adj_of_card_le_one (G : SimpleGraph W) (I : Finset W)
    (hI : I.card ≤ 1) {a b : W} (ha : a ∈ I) (hb : b ∈ I) : ¬G.Adj a b := by
  rw [Finset.card_le_one] at hI
  rw [hI a ha b hb]
  exact G.irrefl

/-- `e(S) = e(S ∩ A₁) + e(S ∩ A₂)` for `S ⊆ A₁ ∪ A₂` when `|A₁ ∩ A₂| ≤ 1` and no edge joins
`A₁ \ A₂` to `A₂ \ A₁`. -/
private theorem virS_aux_gr_edgesIn_inter (G : SimpleGraph W) [DecidableRel G.Adj]
    (A₁ A₂ : Finset W) (hI : (A₁ ∩ A₂).card ≤ 1)
    (hsep : ∀ a ∈ A₁ \ A₂, ∀ b ∈ A₂ \ A₁, ¬G.Adj a b) (S : Finset W) (hS : S ⊆ A₁ ∪ A₂) :
    p2B_edgesIn G S = p2B_edgesIn G (S ∩ A₁) + p2B_edgesIn G (S ∩ A₂) := by
  have hU : S.sym2.filter (fun e ↦ e ∈ G.edgeSet) =
      (S ∩ A₁).sym2.filter (fun e ↦ e ∈ G.edgeSet) ∪
        (S ∩ A₂).sym2.filter (fun e ↦ e ∈ G.edgeSet) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_union,
        Finset.mem_inter, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨⟨hu, hv⟩, h⟩
        rcases Finset.mem_union.1 (hS hu) with hu1 | hu2 <;>
          rcases Finset.mem_union.1 (hS hv) with hv1 | hv2
        · exact Or.inl ⟨⟨⟨hu, hu1⟩, hv, hv1⟩, h⟩
        · by_cases hu2 : u ∈ A₂
          · exact Or.inr ⟨⟨⟨hu, hu2⟩, hv, hv2⟩, h⟩
          by_cases hv1 : v ∈ A₁
          · exact Or.inl ⟨⟨⟨hu, hu1⟩, hv, hv1⟩, h⟩
          exact absurd h (hsep u (Finset.mem_sdiff.2 ⟨hu1, hu2⟩) v
            (Finset.mem_sdiff.2 ⟨hv2, hv1⟩))
        · by_cases hu1 : u ∈ A₁
          · exact Or.inl ⟨⟨⟨hu, hu1⟩, hv, hv1⟩, h⟩
          by_cases hv2 : v ∈ A₂
          · exact Or.inr ⟨⟨⟨hu, hu2⟩, hv, hv2⟩, h⟩
          exact absurd h.symm (hsep v (Finset.mem_sdiff.2 ⟨hv1, hv2⟩) u
            (Finset.mem_sdiff.2 ⟨hu2, hu1⟩))
        · exact Or.inr ⟨⟨⟨hu, hu2⟩, hv, hv2⟩, h⟩
      · rintro (⟨⟨⟨hu, -⟩, hv, -⟩, h⟩ | ⟨⟨⟨hu, -⟩, hv, -⟩, h⟩)
        · exact ⟨⟨hu, hv⟩, h⟩
        · exact ⟨⟨hu, hv⟩, h⟩
  have hdis : Disjoint ((S ∩ A₁).sym2.filter (fun e ↦ e ∈ G.edgeSet))
      ((S ∩ A₂).sym2.filter (fun e ↦ e ∈ G.edgeSet)) := by
    refine Finset.disjoint_left.2 fun e h₁ h₂ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_inter,
        SimpleGraph.mem_edgeSet] at h₁ h₂
      exact virS_aux_gr_not_adj_of_card_le_one G _ hI
        (Finset.mem_inter.2 ⟨h₁.1.1.2, h₂.1.1.2⟩) (Finset.mem_inter.2 ⟨h₁.1.2.2, h₂.1.2.2⟩) h₁.2
  rw [p2B_edgesIn, hU, Finset.card_union_of_disjoint hdis, p2B_edgesIn, p2B_edgesIn]

/-- The lattice-gas weight factorises across two parts that share at most one vertex and are
joined by no edge outside it (hypothesis of `virS_F_union`, `virS_F_glue`). -/
theorem virS_wt_mul (G : SimpleGraph W) [DecidableRel G.Adj] (q : R) (A₁ A₂ : Finset W)
    (hI : (A₁ ∩ A₂).card ≤ 1) (hsep : ∀ a ∈ A₁ \ A₂, ∀ b ∈ A₂ \ A₁, ¬G.Adj a b) :
    ∀ S ⊆ A₁ ∪ A₂, virS_wt G q S = virS_wt G q (S ∩ A₁) * virS_wt G q (S ∩ A₂) := by
  intro S hS
  rw [virS_wt, virS_wt, virS_wt, ← pow_add, virS_aux_gr_edgesIn_inter G A₁ A₂ hI hsep S hS]

/-- The Möbius transform over `A` of a function of `B ∩ A'` vanishes when `A ⊄ A'`. -/
private theorem virS_aux_gr_moebius_inter {M : Type*} [AddCommGroup M] (g : Finset W → M)
    (A A' : Finset W) (x : W) (hx : x ∈ A) (hx' : x ∉ A') :
    ∑ B ∈ A.powerset, (-1 : ℤ) ^ (A \ B).card • g (B ∩ A') = 0 := by
  obtain ⟨A₀, hA₀, rfl⟩ : ∃ A₀, x ∉ A₀ ∧ A = insert x A₀ :=
    ⟨A.erase x, Finset.notMem_erase x A, (Finset.insert_erase hx).symm⟩
  rw [Finset.sum_powerset_insert hA₀, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  have hxB : x ∉ B := fun h ↦ hA₀ (Finset.mem_powerset.1 hB h)
  have h1 : insert x A₀ \ B = insert x (A₀ \ B) := Finset.insert_sdiff_of_notMem _ hxB
  have h2 : insert x A₀ \ insert x B = A₀ \ B := by
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem]
    simp [hA₀]
  rw [Finset.insert_inter_of_notMem hx', h1, h2,
    Finset.card_insert_of_notMem (fun h ↦ hA₀ (Finset.mem_sdiff.1 h).1), pow_succ, mul_neg_one,
    neg_smul, neg_add_cancel]

/-- A set that is not 2-connected splits as `A₁ ∪ A₂` with `|A₁ ∩ A₂| ≤ 1`, no edge between
`A₁ \ A₂` and `A₂ \ A₁`, and `A₁`, `A₂`, `A₁ ∩ A₂` all proper subsets of `A`. -/
private theorem virS_aux_gr_split (G : SimpleGraph W) (A : Finset W) (hne : A.Nonempty)
    (hA : ¬virS_biconn G A) :
    ∃ A₁ A₂ : Finset W, A₁ ∪ A₂ = A ∧ (A₁ ∩ A₂).card ≤ 1 ∧ (∃ x ∈ A, x ∉ A₁) ∧
      (∃ x ∈ A, x ∉ A₂) ∧ (∃ x ∈ A, x ∉ A₁ ∩ A₂) ∧
      ∀ a ∈ A₁ \ A₂, ∀ b ∈ A₂ \ A₁, ¬G.Adj a b := by
  by_cases hc : p2J_conn G A
  · have h2 : ¬∀ v ∈ A, p2J_conn G (A.erase v) := fun h ↦ hA ⟨hc, fun _ ↦ h⟩
    have h3 : 3 ≤ A.card := by
      by_contra h3
      exact hA ⟨hc, fun h ↦ absurd h h3⟩
    push Not at h2
    obtain ⟨v, hv, hnc⟩ := h2
    have hne' : (A.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      omega
    obtain ⟨T₁, T₂, h₁, h₂, hd, hU, hsep⟩ := p2J_not_conn_split G (A.erase v) hne' hnc
    have hT₁ : ∀ a ∈ T₁, a ∈ A.erase v := fun a ha ↦ hU ▸ Finset.mem_union_left _ ha
    have hT₂ : ∀ a ∈ T₂, a ∈ A.erase v := fun a ha ↦ hU ▸ Finset.mem_union_right _ ha
    have hI : insert v T₁ ∩ insert v T₂ = {v} := by
      rw [← Finset.insert_inter_distrib, Finset.disjoint_iff_inter_eq_empty.1 hd]
      rfl
    obtain ⟨a₁, ha₁⟩ := h₁
    obtain ⟨a₂, ha₂⟩ := h₂
    have ha₁v := (Finset.mem_erase.1 (hT₁ a₁ ha₁)).1
    have ha₂v := (Finset.mem_erase.1 (hT₂ a₂ ha₂)).1
    refine ⟨insert v T₁, insert v T₂, ?_, ?_, ⟨a₂, ?_, ?_⟩, ⟨a₁, ?_, ?_⟩, ⟨a₁, ?_, ?_⟩, ?_⟩
    · rw [← Finset.insert_union_distrib, hU, Finset.insert_erase hv]
    · rw [hI, Finset.card_singleton]
    · exact Finset.mem_of_mem_erase (hT₂ a₂ ha₂)
    · rw [Finset.mem_insert, not_or]
      exact ⟨ha₂v, Finset.disjoint_right.1 hd ha₂⟩
    · exact Finset.mem_of_mem_erase (hT₁ a₁ ha₁)
    · rw [Finset.mem_insert, not_or]
      exact ⟨ha₁v, Finset.disjoint_left.1 hd ha₁⟩
    · exact Finset.mem_of_mem_erase (hT₁ a₁ ha₁)
    · rw [hI, Finset.mem_singleton]
      exact ha₁v
    · intro a ha b hb
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, not_or] at ha hb
      have ha' : a ∈ T₁ := ha.1.resolve_left ha.2.1
      have hb' : b ∈ T₂ := hb.1.resolve_left hb.2.1
      exact hsep a ha' b hb'
  · obtain ⟨T₁, T₂, h₁, h₂, hd, hU, hsep⟩ := p2J_not_conn_split G A hne hc
    obtain ⟨a₁, ha₁⟩ := h₁
    obtain ⟨a₂, ha₂⟩ := h₂
    refine ⟨T₁, T₂, hU, ?_, ⟨a₂, hU ▸ Finset.mem_union_right _ ha₂,
      Finset.disjoint_right.1 hd ha₂⟩, ⟨a₁, hU ▸ Finset.mem_union_left _ ha₁,
      Finset.disjoint_left.1 hd ha₁⟩, ⟨a₁, hU ▸ Finset.mem_union_left _ ha₁, ?_⟩, ?_⟩
    · rw [Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.card_empty]
      exact Nat.zero_le _
    · rw [Finset.disjoint_iff_inter_eq_empty.1 hd]
      exact Finset.notMem_empty a₁
    · intro a ha b hb
      exact hsep a (Finset.mem_sdiff.1 ha).1 b (Finset.mem_sdiff.1 hb).1

/-- For `B ⊆ A₁ ∪ A₂` (with `|A₁ ∩ A₂| ≤ 1` and no edge across), the pieces `B ∩ A₁`,
`B ∩ A₂` cover `B`, meet in `B ∩ (A₁ ∩ A₂)` and the weight factorises across them. -/
private theorem virS_aux_gr_restrict_split (G : SimpleGraph W) [DecidableRel G.Adj] (q : R)
    (A₁ A₂ : Finset W) (hI : (A₁ ∩ A₂).card ≤ 1)
    (hsep : ∀ a ∈ A₁ \ A₂, ∀ b ∈ A₂ \ A₁, ¬G.Adj a b) (B : Finset W) (hB : B ⊆ A₁ ∪ A₂) :
    B ∩ A₁ ∪ B ∩ A₂ = B ∧ B ∩ A₁ ∩ (B ∩ A₂) = B ∩ (A₁ ∩ A₂) ∧
      (B ∩ A₁ ∩ (B ∩ A₂)).card ≤ 1 ∧
      ∀ S ⊆ B ∩ A₁ ∪ B ∩ A₂,
        virS_wt G q S = virS_wt G q (S ∩ (B ∩ A₁)) * virS_wt G q (S ∩ (B ∩ A₂)) := by
  have hII : B ∩ A₁ ∩ (B ∩ A₂) = B ∩ (A₁ ∩ A₂) := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have hI' : (B ∩ A₁ ∩ (B ∩ A₂)).card ≤ 1 :=
    hII ▸ (Finset.card_le_card Finset.inter_subset_right).trans hI
  have hsep' : ∀ a ∈ (B ∩ A₁) \ (B ∩ A₂), ∀ b ∈ (B ∩ A₂) \ (B ∩ A₁), ¬G.Adj a b := by
    intro a ha b hb
    simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at ha hb
    exact hsep a (Finset.mem_sdiff.2 ⟨ha.1.2, ha.2 ha.1.1⟩) b
      (Finset.mem_sdiff.2 ⟨hb.1.2, hb.2 hb.1.1⟩)
  refine ⟨?_, hII, hI', virS_wt_mul G q (B ∩ A₁) (B ∩ A₂) hI' hsep'⟩
  rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hB]

variable [Algebra ℚ R]

/-- `F_Λ` of the lattice gas at uniform density. -/
abbrev virS_Fg (G : SimpleGraph W) [DecidableRel G.Adj] (q : R) (Λ : Finset W) :
    PowerSeries R :=
  virS_F (virS_wt G q) (fun _ ↦ 1) Λ

/-- `V(A)` of the lattice gas at uniform density. -/
abbrev virS_Vg (G : SimpleGraph W) [DecidableRel G.Adj] (q : R) (A : Finset W) :
    PowerSeries R :=
  virS_V (virS_wt G q) (fun _ ↦ 1) A

/-- `e_k(Λ) = [ρ^k] F_Λ`. -/
def virS_e (G : SimpleGraph W) [DecidableRel G.Adj] (q : R) (Λ : Finset W) (k : ℕ) : R :=
  PowerSeries.coeff k (virS_Fg G q Λ)

/-- Across a split of `A` as in `virS_aux_gr_split`, `F_B = F_{B ∩ A₁} + F_{B ∩ A₂} -
F_{B ∩ A₁ ∩ A₂}` for every `B ⊆ A` (from `virS_F_union` and `virS_F_glue`). -/
private theorem virS_aux_gr_F_split (G : SimpleGraph W) [DecidableRel G.Adj] (q : R)
    (A₁ A₂ : Finset W) (hI : (A₁ ∩ A₂).card ≤ 1)
    (hsep : ∀ a ∈ A₁ \ A₂, ∀ b ∈ A₂ \ A₁, ¬G.Adj a b) (B : Finset W) (hB : B ⊆ A₁ ∪ A₂) :
    virS_Fg G q B = virS_Fg G q (B ∩ A₁) + virS_Fg G q (B ∩ A₂) -
      virS_Fg G q (B ∩ (A₁ ∩ A₂)) := by
  have hω0 := virS_wt_empty G q
  have hω1 := virS_wt_single G q
  obtain ⟨hBU, hII, hI', hmul⟩ := virS_aux_gr_restrict_split G q A₁ A₂ hI hsep B hB
  simp only [virS_Fg]
  rcases (B ∩ A₁ ∩ (B ∩ A₂)).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · have hd : Disjoint (B ∩ A₁) (B ∩ A₂) := Finset.disjoint_iff_inter_eq_empty.2 h0
    have h := virS_F_union (virS_wt G q) hω0 hω1 (fun _ ↦ 1) _ _ hd hmul
    rw [hBU] at h
    rw [← hII, h0, virS_F_empty (virS_wt G q) hω0, sub_zero]
    exact h
  · have h1 : B ∩ A₁ ∩ (B ∩ A₂) = {v} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw ↦ Finset.card_le_one.1 hI' w hw v hv⟩
    have h := virS_F_glue (virS_wt G q) hω0 hω1 (fun _ ↦ 1) _ _ v h1 hmul
    rw [hBU] at h
    rw [← hII, h1]
    exact h

/-- **L1.10.** `V(A) = 0` unless `A` is 2-connected: if `A` is disconnected use
`virS_F_union`, if `A` has a cut vertex `v` use `virS_F_glue`; in both cases `B ↦ F_B` is a
sum of functions of `B ∩ A'` with `A' ⊊ A`, whose Möbius transform over `A` vanishes. -/
theorem virS_V_eq_zero_of_not_biconn (G : SimpleGraph W) [DecidableRel G.Adj] (q : R)
    (A : Finset W) (hA : ¬virS_biconn G A) : virS_Vg G q A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [virS_Vg, virS_V, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self,
      Finset.card_empty, pow_zero, one_smul, virS_F_empty _ (virS_wt_empty G q)]
  obtain ⟨A₁, A₂, hU, hI, ⟨x₁, hx₁, hx₁'⟩, ⟨x₂, hx₂, hx₂'⟩, ⟨x₃, hx₃, hx₃'⟩, hsep⟩ :=
    virS_aux_gr_split G A hne hA
  have h : ∀ B ∈ A.powerset, (-1 : ℤ) ^ (A \ B).card • virS_Fg G q B =
      (-1 : ℤ) ^ (A \ B).card • virS_Fg G q (B ∩ A₁) +
        (-1 : ℤ) ^ (A \ B).card • virS_Fg G q (B ∩ A₂) -
          (-1 : ℤ) ^ (A \ B).card • virS_Fg G q (B ∩ (A₁ ∩ A₂)) := by
    intro B hB
    rw [virS_aux_gr_F_split G q A₁ A₂ hI hsep B (hU ▸ Finset.mem_powerset.1 hB), smul_sub,
      smul_add]
  rw [virS_Vg, virS_V, Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    virS_aux_gr_moebius_inter _ A A₁ x₁ hx₁ hx₁', virS_aux_gr_moebius_inter _ A A₂ x₂ hx₂ hx₂',
    virS_aux_gr_moebius_inter _ A _ x₃ hx₃ hx₃', add_zero, sub_zero]

/-- The activity-level gluing facts (disjoint union, cut vertex off the cut, and the logarithm
at the cut vertex) for a weight `ω` and a profile `τ`: the hypotheses of the reduction of
L1.r (c) below (`virS_aux_gr_ell_zero`). -/
private def virS_aux_gr_ActGlue (ω : Finset W → R) (τ : W → R) : Prop :=
  (∀ A₁ A₂ : Finset W, Disjoint A₁ A₂ → (∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) →
      ∀ i ∈ A₁, virS_act ω τ (A₁ ∪ A₂) i = virS_act ω τ A₁ i) ∧
    (∀ (A₁ A₂ : Finset W) (v : W), A₁ ∩ A₂ = {v} →
      (∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) →
      ∀ i ∈ A₁, i ≠ v → virS_act ω τ (A₁ ∪ A₂) i = virS_act ω τ A₁ i) ∧
    ∀ (A₁ A₂ : Finset W) (v : W), A₁ ∩ A₂ = {v} →
      (∀ S ⊆ A₁ ∪ A₂, ω S = ω (S ∩ A₁) * ω (S ∩ A₂)) →
      PowerSeries.logOf (virS_act ω τ (A₁ ∪ A₂) v) = PowerSeries.logOf (virS_act ω τ A₁ v) +
        PowerSeries.logOf (virS_act ω τ A₂ v) - PowerSeries.logOf (virS_act ω τ {v} v)

/-- The rooted log-activity `[i ∈ B] log u_i^B`. -/
private def virS_aux_gr_hl (ω : Finset W → R) (τ : W → R) (i : W) (B : Finset W) :
    PowerSeries R :=
  if i ∈ B then PowerSeries.logOf (virS_act ω τ B i) else 0

/-- Off the cut, the rooted log-activity of `i ∈ A₁ \ A₂` only sees `B ∩ A₁`. -/
private theorem virS_aux_gr_hl_one (G : SimpleGraph W) [DecidableRel G.Adj] (q : R)
    (hgl : virS_aux_gr_ActGlue (virS_wt G q) (fun _ ↦ (1 : R))) (A₁ A₂ : Finset W)
    (hI : (A₁ ∩ A₂).card ≤ 1) (hsep : ∀ a ∈ A₁ \ A₂, ∀ b ∈ A₂ \ A₁, ¬G.Adj a b) (i : W)
    (hi₁ : i ∈ A₁) (hi₂ : i ∉ A₂) (B : Finset W) (hB : B ⊆ A₁ ∪ A₂) :
    virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i B =
      virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i (B ∩ A₁) := by
  obtain ⟨hBU, -, hI', hmul⟩ := virS_aux_gr_restrict_split G q A₁ A₂ hI hsep B hB
  unfold virS_aux_gr_hl
  by_cases hiB : i ∈ B
  · have hiB₁ : i ∈ B ∩ A₁ := Finset.mem_inter.2 ⟨hiB, hi₁⟩
    rw [ite_eq_left hiB, ite_eq_left hiB₁]
    congr 1
    rcases (B ∩ A₁ ∩ (B ∩ A₂)).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
    · have h := hgl.1 _ _ (Finset.disjoint_iff_inter_eq_empty.2 h0) hmul i hiB₁
      rwa [hBU] at h
    · have h1 : B ∩ A₁ ∩ (B ∩ A₂) = {v} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw ↦ Finset.card_le_one.1 hI' w hw v hv⟩
      have hiv : i ≠ v := by
        rintro rfl
        exact hi₂ (Finset.mem_inter.1 (Finset.mem_inter.1 hv).2).2
      have h := hgl.2.1 _ _ v h1 hmul i hiB₁ hiv
      rwa [hBU] at h
  · rw [ite_eq_right hiB, ite_eq_right fun h ↦ hiB (Finset.mem_inter.1 h).1]

/-- At the cut vertex `i ∈ A₁ ∩ A₂` the rooted log-activity splits as
`h(B ∩ A₁) + h(B ∩ A₂) - h(B ∩ A₁ ∩ A₂)`. -/
private theorem virS_aux_gr_hl_two (G : SimpleGraph W) [DecidableRel G.Adj] (q : R)
    (hgl : virS_aux_gr_ActGlue (virS_wt G q) (fun _ ↦ (1 : R))) (A₁ A₂ : Finset W)
    (hI : (A₁ ∩ A₂).card ≤ 1) (hsep : ∀ a ∈ A₁ \ A₂, ∀ b ∈ A₂ \ A₁, ¬G.Adj a b) (i : W)
    (hi₁ : i ∈ A₁) (hi₂ : i ∈ A₂) (B : Finset W) (hB : B ⊆ A₁ ∪ A₂) :
    virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i B =
      virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i (B ∩ A₁) +
        virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i (B ∩ A₂) -
          virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i (B ∩ (A₁ ∩ A₂)) := by
  obtain ⟨hBU, hII, hI', hmul⟩ := virS_aux_gr_restrict_split G q A₁ A₂ hI hsep B hB
  unfold virS_aux_gr_hl
  by_cases hiB : i ∈ B
  · have hi : i ∈ B ∩ A₁ ∩ (B ∩ A₂) := by simp [hiB, hi₁, hi₂]
    have h1 : B ∩ A₁ ∩ (B ∩ A₂) = {i} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun w hw ↦ Finset.card_le_one.1 hI' w hw i hi⟩
    have h := hgl.2.2 _ _ i h1 hmul
    rw [hBU] at h
    rw [← hII, h1, ite_eq_left hiB, ite_eq_left (Finset.mem_inter.2 ⟨hiB, hi₁⟩),
      ite_eq_left (Finset.mem_inter.2 ⟨hiB, hi₂⟩), ite_eq_left (Finset.mem_singleton_self i), h]
  · have hn : ∀ C : Finset W, i ∉ B ∩ C := fun C h ↦ hiB (Finset.mem_inter.1 h).1
    rw [ite_eq_right hiB, ite_eq_right (hn _), ite_eq_right (hn _), ite_eq_right (hn _),
      add_zero, sub_zero]

/-- **Reduction of L1.r (c) to activity gluing.** Given the activity-level gluing facts, the
Möbius argument of L1.10 applies to the rooted log-activities. -/
private theorem virS_aux_gr_ell_zero (G : SimpleGraph W) [DecidableRel G.Adj] (q : R)
    (hgl : virS_aux_gr_ActGlue (virS_wt G q) (fun _ ↦ (1 : R))) (i : W) (A : Finset W)
    (hA : ¬virS_biconn G A) : virS_ell (virS_wt G q) (fun _ ↦ 1) i A = 0 := by
  have hsum : virS_ell (virS_wt G q) (fun _ ↦ 1) i A = ∑ B ∈ A.powerset,
      (-1 : ℤ) ^ (A \ B).card • virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i B := by
    rw [virS_ell, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    unfold virS_aux_gr_hl
    split_ifs <;> simp
  rw [hsum]
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [virS_aux_gr_hl]
  obtain ⟨A₁, A₂, hU, hI, ⟨x₁, hx₁, hx₁'⟩, ⟨x₂, hx₂, hx₂'⟩, ⟨x₃, hx₃, hx₃'⟩, hsep⟩ :=
    virS_aux_gr_split G A hne hA
  have hB : ∀ B ∈ A.powerset, B ⊆ A₁ ∪ A₂ := fun B hB ↦ hU ▸ Finset.mem_powerset.1 hB
  have hI' : (A₂ ∩ A₁).card ≤ 1 := by rwa [Finset.inter_comm]
  have hsep' : ∀ a ∈ A₂ \ A₁, ∀ b ∈ A₁ \ A₂, ¬G.Adj a b := fun a ha b hb h ↦
    hsep b hb a ha h.symm
  by_cases hi₁ : i ∈ A₁ <;> by_cases hi₂ : i ∈ A₂
  · have h : ∀ B ∈ A.powerset,
        (-1 : ℤ) ^ (A \ B).card • virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i B =
          (-1 : ℤ) ^ (A \ B).card • virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i (B ∩ A₁) +
          (-1 : ℤ) ^ (A \ B).card • virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i (B ∩ A₂) -
          (-1 : ℤ) ^ (A \ B).card •
            virS_aux_gr_hl (virS_wt G q) (fun _ ↦ 1) i (B ∩ (A₁ ∩ A₂)) := fun B hB' ↦ by
      rw [virS_aux_gr_hl_two G q hgl A₁ A₂ hI hsep i hi₁ hi₂ B (hB B hB'), smul_sub, smul_add]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      virS_aux_gr_moebius_inter _ A A₁ x₁ hx₁ hx₁', virS_aux_gr_moebius_inter _ A A₂ x₂ hx₂ hx₂',
      virS_aux_gr_moebius_inter _ A _ x₃ hx₃ hx₃', add_zero, sub_zero]
  · rw [Finset.sum_congr rfl fun B hB' ↦ by
      rw [virS_aux_gr_hl_one G q hgl A₁ A₂ hI hsep i hi₁ hi₂ B (hB B hB')]]
    exact virS_aux_gr_moebius_inter _ A A₁ x₁ hx₁ hx₁'
  · rw [Finset.sum_congr rfl fun B hB' ↦ by
      rw [virS_aux_gr_hl_one G q hgl A₂ A₁ hI' hsep' i hi₂ hi₁ B
        (Finset.union_comm A₁ A₂ ▸ hB B hB')]]
    exact virS_aux_gr_moebius_inter _ A A₂ x₂ hx₂ hx₂'
  · refine Finset.sum_eq_zero fun B hB' ↦ ?_
    have hiB : i ∉ B := fun h ↦ (Finset.mem_union.1 (hB B hB' h)).elim hi₁ hi₂
    rw [virS_aux_gr_hl, ite_eq_right hiB, smul_zero]

/-- **L1.r (c).** `ℓ_i(A) = 0` unless `A` is 2-connected (same argument: across a cut vertex
the activities of the far side do not see the near side). -/
theorem virS_ell_eq_zero_of_not_biconn (G : SimpleGraph W) [DecidableRel G.Adj] (q : R)
    (i : W) (A : Finset W) (hA : ¬virS_biconn G A) :
    virS_ell (virS_wt G q) (fun _ ↦ 1) i A = 0 :=
  virS_aux_gr_ell_zero G q
    ⟨fun A₁ A₂ hd hmul i hi ↦
        virS_act_union _ (virS_wt_empty G q) (virS_wt_single G q) _ A₁ A₂ hd hmul i hi,
      fun A₁ A₂ v hI hmul i hi hiv ↦
        virS_act_glue _ (virS_wt_empty G q) (virS_wt_single G q) _ A₁ A₂ v hI hmul i hi hiv,
      fun A₁ A₂ v hI hmul ↦
        virS_logAct_glue _ (virS_wt_empty G q) (virS_wt_single G q) _ A₁ A₂ v hI hmul⟩ i A hA

/-- **L1.r (d), locality of the activities (certifies the kernel's rooted-activity table).**
The log-activity of a site `i` below `ρ^D` only depends on which 2-connected sets `A ∋ i` with
`|A| ≤ D` fit in the region (from L1.r (a)-(c)); in a box, by the extent lemma, this is the
reach vector of `i` truncated at `⌊D/2⌋`, and the kernel fits its table on the boxes with
`a + b + c ≤ 3 + ⌊D/2⌋`. -/
theorem virS_logAct_local (G : SimpleGraph W) [DecidableRel G.Adj] (q : R) (Λ Λ' : Finset W)
    (i : W) (hi : i ∈ Λ) (hi' : i ∈ Λ') (D : ℕ)
    (h : ∀ A : Finset W, i ∈ A → virS_biconn G A → A.card ≤ D → (A ⊆ Λ ↔ A ⊆ Λ')) :
    ∀ j < D, PowerSeries.coeff j (PowerSeries.logOf (virS_act (virS_wt G q) (fun _ ↦ 1) Λ i)) =
      PowerSeries.coeff j (PowerSeries.logOf (virS_act (virS_wt G q) (fun _ ↦ 1) Λ' i)) := by
  classical
  intro j hj
  have key : ∀ Λ₀ : Finset W, i ∈ Λ₀ →
      PowerSeries.coeff j (PowerSeries.logOf (virS_act (virS_wt G q) (fun _ ↦ 1) Λ₀ i)) =
        ∑ A ∈ Λ₀.powerset.filter (fun A ↦ i ∈ A ∧ virS_biconn G A ∧ A.card ≤ D),
          PowerSeries.coeff j (virS_ell (virS_wt G q) (fun _ ↦ 1) i A) := by
    intro Λ₀ hΛ₀
    rw [virS_logAct_eq_sum_ell _ _ Λ₀ i hΛ₀, map_sum]
    symm
    refine Finset.sum_subset (fun A hA ↦ ?_) (fun A hA hA' ↦ ?_)
    · simp only [Finset.mem_filter] at hA ⊢
      exact ⟨hA.1, hA.2.1⟩
    · simp only [Finset.mem_filter, not_and] at hA hA'
      by_cases hb : virS_biconn G A
      · have hc := hA' hA.1 hA.2 hb
        exact virS_ell_coeff_of_lt_card _ (virS_wt_empty G q) (virS_wt_single G q) _ i A j
          (by omega)
      · rw [virS_ell_eq_zero_of_not_biconn G q i A hb, map_zero]
  rw [key Λ hi, key Λ' hi']
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext A
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hA, hiA, hb, hc⟩
    exact ⟨(h A hiA hb hc).1 hA, hiA, hb, hc⟩
  · rintro ⟨hA, hiA, hb, hc⟩
    exact ⟨(h A hiA hb hc).2 hA, hiA, hb, hc⟩

end graphs

end

end Ising3D
