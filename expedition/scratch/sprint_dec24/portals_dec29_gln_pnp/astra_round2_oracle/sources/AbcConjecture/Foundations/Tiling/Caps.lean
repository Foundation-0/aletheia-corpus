module

public import AbcConjecture.Foundations.Tiling.Nodes
import AbcConjecture.Foundations.Tiling.CapPairs.ExposedPoints
import AbcConjecture.Foundations.Tiling.CapPairs.Pairs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {B : Type} [Fintype B] [DecidableEq B]

structure CapData (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [finA : Fintype A]
  [decA : DecidableEq A]
  [finC : Fintype C]
  [decC : DecidableEq C]
  [finJ : Fintype J]
  [decJ : DecidableEq J]
  node : A → B
  pos : A → E2
  capOf : A → Option C
  capNode : C → B
  kv : J → A
  pairCap : J → C
  xp : J → E2
  γ : J → ℝ
  pt : B → Bool

attribute [instance] CapData.finA CapData.decA CapData.finC CapData.decC CapData.finJ CapData.decJ

namespace CapData
variable (D : CapData B)

def vert (b : B) : Set E2 := body D.node D.pos b
def pairNode (j : D.J) : B := D.node (D.kv j)
def len (j : D.J) : ℝ := dist (D.pos (D.kv j)) (D.xp j)
def capγ (i : D.C) : ℝ := ∑ j with D.pairCap j = i, D.γ j
def along (j : D.J) (t : ℝ) : E2 := AffineMap.lineMap (D.pos (D.kv j)) (D.xp j) t
def shrunk (t : D.J → ℝ) (b : B) : Set E2 :=
  D.pos '' {a | D.node a = b ∧ D.capOf a = none} ∪ (fun j => D.along j (t j)) '' {j | D.pairNode j = b}
def rest (i : D.C) : Set E2 :=
  D.pos '' {a | D.node a = D.capNode i ∧ D.capOf a ≠ some i} ∪ D.xp '' {j | D.pairCap j = i}
def Held (a : D.A) : Prop := D.capOf a ≠ none ∨ D.pt (D.node a) = true

structure Good (ε γ₀ : ℝ) : Prop where
  onto : Function.Surjective D.node
  cap_node : ∀ a i, D.capOf a = some i → D.node a = D.capNode i
  capOf_pairVertex_eq : ∀ j, D.capOf (D.kv j) = some (D.pairCap j)
  pt_cap : ∀ i, D.pt (D.capNode i) = false
  pt_zero : ∀ b, D.pt b = true → HalfPerimeter (D.vert b) = 0
  pairPoint_mem : ∀ j, D.xp j ∈ convexHull ℝ (D.vert (D.pairNode j))
  len_pos : ∀ j, 0 < D.len j
  γ_nonneg : ∀ j, 0 ≤ D.γ j
  γ_ge : ∀ i, γ₀ ≤ D.capγ i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    HalfPerimeter (D.vert b) - ∑ j with D.pairNode j = b, t j * D.γ j ≤ HalfPerimeter (D.shrunk t b)
  rem : ∀ i, HalfPerimeter (D.rest i) ≤ HalfPerimeter (D.vert (D.capNode i)) - D.capγ i
  small : ∑ i, HalfPerimeter (D.pos '' {a | D.capOf a = some i}) ≤ ε
  existsNodeHalfPerimeterLe : ∀ b, (∃ a, D.node a = b ∧ D.Held a) ∧ HalfPerimeter (D.vert b) - ε ≤ HalfPerimeter (D.pos '' {a | D.node a = b ∧ D.Held a})

end CapData

section construction
open CapPairs
variable {K : B → Set E2} {ε r γ₀ : ℝ} {P : B → Finset E2}

private theorem exists_capOf (hC : Caps K ε P r γ₀) (V : B → Finset E2) :
    ∃ capOf : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, capOf a = some i ↔ a.1 = i.1 ∧ (a.2 : E2) ∈ Metric.ball (i.2 : E2) r := by
  classical
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : E2) ∈ Metric.ball (i.2 : E2) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : E2) ∈ Metric.ball (i.2 : E2) r := ⟨i, hi⟩
    have huniq : ∀ i' : Σ b, P b, a.1 = i'.1 ∧ (a.2 : E2) ∈ Metric.ball (i'.2 : E2) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl : b = b' := hi.1.symm.trans hb'
      by_contra hne
      have hfar := hC.apart b p' hp' p hp fun hpp => hne (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2 : E2), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]

private theorem exists_good (hC : Caps K ε P r γ₀) (hε : 0 < ε) (hK : ∀ b, Bornology.IsBounded (K b))
    (V : B → Finset E2) (hne : ∀ b, (V b).Nonempty) (hPV : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set E2) ⊆ K b)
    (hfine : ∀ b, HalfPerimeter (K b) - γ₀ ≤ HalfPerimeter (V b)) (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : CapData B, D.Good ε γ₀ ∧ ∀ b, D.vert b = V b := by
  classical
  obtain ⟨capOf, hcap⟩ := exists_capOf hC V
  let pos : (Σ b, V b) → E2 := fun a => a.2
  have hposK : ∀ a : Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have hvert : ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have honto : Function.Surjective (Sigma.fst : (Σ b, V b) → B) := fun b => ⟨⟨b, _, (hne b).choose_spec⟩, rfl⟩
  have houtside : ∀ (i : Σ b, P b) a, a ∈ outside Sigma.fst capOf Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2 : E2) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => exists_selects pos (Set.toFinite {a : Σ b, V b | a.1 = b}) (honto b)
  choose x hx using fun i : Σ b, P b => exists_selects pos (Set.toFinite (outside Sigma.fst capOf Sigma.fst i)) <|
    let ⟨q, hq, hqo⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (houtside _ _).2 ⟨rfl, hqo⟩⟩
  have hM : Maximizers Sigma.fst pos capOf Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.finite (node := Sigma.fst) (capOf := capOf) (capNode := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst capOf Sigma.fst)
  let D : CapData B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst capOf Sigma.fst, node := Sigma.fst, pos := pos,
      capOf := capOf, capNode := Sigma.fst, kv := Pair.kv, pairCap := Pair.cap, xp := fun j => pos j.xv,
      γ := fun j => j.weight pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ : ∀ i, D.capγ i = HalfPerimeter (D.vert i.1) - HalfPerimeter (pos '' outside Sigma.fst capOf Sigma.fst i) := hM.sum_weight
  have hpt : ∀ b, (K b).Subsingleton → HalfPerimeter (D.vert b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := hne b
    have hsub : (V b : Set E2).Subsingleton := hb.anti (hVK b)
    exact (congrArg HalfPerimeter ((hvert b).trans (hsub.eq_singleton_of_mem hq))).trans (firstIntrinsicVolume_singleton q)
  have hcentre : ∀ b p (hp : p ∈ P b), D.Held ⟨b, p, hPV b hp⟩ := fun b p hp => Or.inl <| by
    have : capOf ⟨b, p, hPV b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨honto, hM.cap_node, Pair.capOf_pairVertex, fun i => ?_, fun b hb => hpt b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.weight_nonneg, fun i => ?_, fun t _ b => hM.lin t b, fun i => ?_, ?_,
    fun b => ?_⟩, hvert⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.xv, j.outerVertex_mem_outside.1.trans (hM.node_pairVertex j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((houtside _ _).1 j.outerVertex_mem_outside).2 ?_
    exact (show pos j.kv = pos j.xv from heq) ▸ ((hcap _ _).1 j.capOf_pairVertex).2
  ·
    have hrest : HalfPerimeter (pos '' outside Sigma.fst capOf Sigma.fst i) ≤ HalfPerimeter (K i.1 \ Metric.ball i.2 r) := by
      refine firstIntrinsicVolume_mono ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((houtside _ _).1 ha).1 ▸ hposK a, ((houtside _ _).1 ha).2⟩
    have hV : HalfPerimeter (D.vert i.1) = HalfPerimeter (V i.1) := congrArg HalfPerimeter (hvert i.1)
    linarith [hγ i, hC.gap i.1 i.2 i.2.2, hfine i.1]
  ·
    have hrest : D.rest i = pos '' outside Sigma.fst capOf Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.xv, j.outerVertex_mem_outside, rfl⟩
    rw [hrest, hγ, sub_sub_cancel]
  ·
    have hcapVS : ∀ i : Σ b, P b, HalfPerimeter (pos '' {a | capOf a = some i}) ≤ Real.pi * r := fun i => by
      have h := firstIntrinsicVolume_le_add_pi_mul_of_dist_le (K := pos '' {a | capOf a = some i}) (K' := {(i.2 : E2)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [firstIntrinsicVolume_singleton, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => hcapVS i).trans ?_
    simpa using hC.small
  ·
    have hbd : Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.Held a}) := (Set.toFinite _).isBounded
    by_cases hb : (K b).Subsingleton
    · obtain ⟨a, rfl⟩ := honto b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [hpt _ hb, firstIntrinsicVolume_nonneg hbd]⟩
    · obtain ⟨⟨p, hp⟩, hfull⟩ := hC.full b hb
      have h1 : HalfPerimeter (D.vert b) ≤ HalfPerimeter (K b) := firstIntrinsicVolume_mono ((hvert b).subset.trans (hVK b)) (hK b)
      have h2 : HalfPerimeter (P b) ≤ HalfPerimeter (pos '' {a | a.1 = b ∧ D.Held a}) :=
        firstIntrinsicVolume_mono (fun q hq => ⟨⟨b, q, hPV b hq⟩, ⟨rfl, hcentre b q hq⟩, rfl⟩) hbd
      exact ⟨⟨_, rfl, hcentre b p hp⟩, by linarith⟩

end construction

theorem exists_caps (K : B → Set E2) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset E2, (∀ b, (S b : Set E2) ⊆ K b) →
      ∃ D : CapData B, D.Good ε γ₀ ∧ ∀ b, (S b : Set E2) ⊆ D.vert b ∧ D.vert b ⊆ K b := by
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := CapPairs.exists_Caps K hK' hε
  refine ⟨γ₀, hC.γ_pos, fun S hS => ?_⟩
  choose V hne hSV hPV hVK hfine hout using hC.exists_vertices hK' S hS
  obtain ⟨D, hD, hvert⟩ := exists_good hC hε (fun b => (hK b).2.1.isBounded) V hne hPV hVK hfine hout
  exact ⟨D, hD, fun b => hvert b ▸ ⟨coe_subset.2 (hSV b), hVK b⟩⟩

end AbcFoundations.Tiling
