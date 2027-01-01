import Erdos1183.TreePrune
import Erdos1183.TreeExtract

/-! Numerical and probabilistic bounds for bad branches. Product
hypotheses concern lists of one type on genuinely separated supports.
No inequality for mixed lists is used. -/

namespace Erdos1183.Tree.Words.System
open Finset
open scoped Classical BigOperators

variable {Ω V β κ : Type*} [Fintype Ω] {S : System V β κ Ω}
    {μ : Law Ω} {f : β → ℝ} {B : V → ℝ} {v : V} {d : ℕ}

def Valid (S : System V β κ Ω) (l : List β) : Prop :=
  (∃ x, x ∈ l) ∧ l.Pairwise S.sep ∧ ∃ k, ∀ x ∈ l, S.kind x = k

def triggers (S : System V β κ Ω) (l : List β) : Set Ω :=
  {ω | ∀ x ∈ l, ω ∈ S.event x}

def Supported (S : System V β κ Ω) (μ : Law Ω) (f : β → ℝ) : Prop :=
  ∀ l, S.Valid l → μ.P (S.triggers l) ≤ Words.weight f l

theorem Supported.failure_bound (h : S.Supported μ f) (hc : S.toMenu.Costs f B)
    (d : ℕ) (v : V) :
    μ.P {ω | S.fails d v ω} ≤ (∑ x ∈ S.primitive v, f x) + B v := by
  let A := (S.any d v).filter S.Valid
  have hs : ∀ ω ∈ {ω | S.fails d v ω}, ∃ l ∈ A, ω ∈ S.triggers l := by
    intro ω hω
    obtain ⟨k,l,hl,he⟩ := certificate (show S.fails d v ω from hω)
    exact ⟨l,mem_filter.mpr ⟨hl,he.nonempty,he.pair,k,he.single⟩,he.fail⟩
  refine (μ.union_bound A S.triggers hs).trans ?_
  refine le_trans (sum_le_sum (fun l hl => h l (mem_filter.mp hl).2)) ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => weight_nn hc.nonneg _)).trans (hc.any d v)

theorem Supported.roots (h : S.Supported μ f) (hc : S.toMenu.Costs f B)
    (d : ℕ) (R : Finset V) :
    μ.P {ω | ∃ v ∈ R, S.fails d v ω} ≤ ∑ v ∈ R, ((∑ x ∈ S.primitive v, f x) + B v) := by
  refine (μ.union_bound R (fun v => {ω | S.fails d v ω}) (fun _ h => h)).trans ?_
  exact sum_le_sum fun v _ => h.failure_bound hc d v

theorem Supported.select (h : S.Supported μ f) (hc : S.toMenu.Costs f B)
    (d : ℕ) (R : Finset V) {cost : Ω → ℝ} {t : ℝ}
    (hf : ∀ ω, 0 ≤ cost ω) (ht : 0 < t)
    (hb : μ.E cost + t * (∑ v ∈ R, ((∑ x ∈ S.primitive v, f x) + B v)) < t) :
    ∃ ω, 0 < μ.mass ω ∧ (∀ v ∈ R, ¬ S.fails d v ω) ∧ cost ω < t := by
  have hu := add_le_add_right (mul_le_mul_of_nonneg_left (h.roots hc d R) ht.le) (μ.E cost)
  obtain ⟨ω,hω,hn,he⟩ := μ.select_cost hf ht (hu.trans_lt hb)
  exact ⟨ω,hω,fun v hv hh => hn ⟨v,hv,hh⟩,he⟩

omit [Fintype Ω] in
theorem not_spread (h : ¬ S.fails (d+1) v ω) {ι γ : Type*}
    {P : Finset ι} {F : ι → Finset γ} {name : ι → V}
    (hsep : (P : Set ι).PairwiseDisjoint F)
    (hn : ∀ i ∈ P, (F i).Nonempty)
    (heq : ∀ i ∈ P, ∀ j ∈ P, name i = name j → F i = F j)
    (hp : 0 < S.arity v)
    (hname : ∀ i ∈ P, name i ∈ S.children v)
    (hd : ∀ i ∈ P, S.primitive (name i) ⊆ S.direct v)
    (hl : ∀ i ∈ P, ∀ x, S.within (name i) x → S.within v x)
    (hs : ∀ i ∈ P, ∀ j ∈ P, Disjoint (F i) (F j) →
      ∀ x y, S.within (name i) x → S.within (name j) y → S.sep x y)
    (hf : ∀ i ∈ P, S.fails d (name i) ω) :
    P.card ≤ (S.kinds v).card * S.arity v := by
  have hinj : Set.InjOn name P := by
    intro i hi j hj he
    by_contra hn'
    obtain ⟨x,hx⟩ := hn i hi
    exact disjoint_left.mp (hsep hi hj hn') hx (heq i hi j hj he ▸ hx)
  by_contra! hlt
  have hspr : S.Spread v (P.image name) := by
    refine ⟨hp,by rw [card_image_of_injOn hinj]; exact hlt,?_,?_,?_,?_⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hname i hi
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hd i hi
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hl i hi
    · intro a ha b hb hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact hs i hi j hj (hsep hi hj (fun e => hne (congrArg name e)))
  obtain ⟨a,ha,hgood⟩ := passed h hspr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact hgood (hf i hi)


section Names

variable {ι γ : Type*} {G : Finset ι} {name : ι → V} {F : ι → Finset γ} {ω : Ω}

/-- Scope of a concrete decomposition on an already fixed node name. -/
structure Branch (S : System V β κ Ω) (v : V) (G : Finset ι)
    (name : ι → V) (F : ι → Finset γ) : Prop where
  nonempty : ∀ i ∈ G, (F i).Nonempty
  coherent : ∀ i ∈ G, ∀ j ∈ G, name i = name j → F i = F j
  arity : 0 < S.arity v
  names : ∀ i ∈ G, name i ∈ S.children v
  direct : ∀ i ∈ G, S.primitive (name i) ⊆ S.direct v
  lift : ∀ i ∈ G, ∀ x, S.within (name i) x → S.within v x
  separate : ∀ i ∈ G, ∀ j ∈ G, Disjoint (F i) (F j) →
    ∀ x y, S.within (name i) x → S.within (name j) y → S.sep x y

omit [Fintype Ω] in
theorem Branch.bound (hb : S.Branch v G name F) (h : ¬ S.fails (d+1) v ω)
    {P : Finset ι} (hp : P ⊆ G) (hd : (P : Set ι).PairwiseDisjoint F)
    (hf : ∀ i ∈ P, S.fails d (name i) ω) :
    P.card ≤ (S.kinds v).card * S.arity v :=
  not_spread h hd (fun i hi => hb.nonempty i (hp hi))
    (fun i hi j hj => hb.coherent i (hp hi) j (hp hj)) hb.arity
    (fun i hi => hb.names i (hp hi)) (fun i hi => hb.direct i (hp hi))
    (fun i hi => hb.lift i (hp hi)) (fun i hi j hj => hb.separate i (hp hi) j (hp hj)) hf

omit [Fintype Ω] in
theorem Branch.time_bound [DecidableEq γ] (hb : S.Branch v G name F)
    (h : ¬ S.fails (d+1) v ω) {M L : ℕ} (T : ι → Finset ℕ)
    (hL : ∀ i ∈ G, (F i).card ≤ L) (hM : ∀ y, (contact G T F y).card ≤ M) :
    (((G.filter fun i => S.fails d (name i) ω).biUnion T).card) ≤
      (S.kinds v).card * S.arity v * L * M := by
  let P := G.filter fun i => S.fails d (name i) ω
  have hs : P ⊆ G := filter_subset _ _
  have he (y : γ) : contact P T F y ⊆ contact G T F y := by
    intro t ht
    obtain ⟨i,hi,hy,ht⟩ := mem_contact.mp ht
    exact mem_contact.mpr ⟨i,hs hi,hy,ht⟩
  obtain ⟨Q,hq,hd,hc⟩ := extract (G := P)
    (fun i hi => hb.nonempty i (hs hi)) (fun i hi => hL i (hs hi))
    (fun y => (card_le_card (he y)).trans (hM y))
  have h1 := hb.bound h (hq.trans hs) hd (fun i hi => (mem_filter.mp (hq hi)).2)
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))

end Names

section Tiles
open Nest

variable {α J γ : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableEq γ]
    {wt : α → ℕ} {n b m A U Q K L : ℕ} {E : Finset ℕ} {G : Finset Tile}
    {tag : J → ℕ → γ} {Y : Finset J} {name : Tile → V} {ω : Ω}

omit [Fintype Ω] in
theorem Branch.bad_tiles
    (hb : S.Branch v G name (project Y tag (fun T => T.foot wt)))
    (h : ¬ S.fails (d+1) v ω) (r : Rows)
    (hk : b+n ≤ r.N) (hn : 4 ≤ n) (hr : Fintype.card α+1 ≤ r.D 0)
    (hA : ∀ i < n, A+U ≤ 2*r.cells b i) (hm : ∀ i < n, m ≤ 2*r.cells b i)
    (hwt : ∀ x, 0 < wt x) (ha : Cap α A) (hw : ∀ T ∈ G, T.Whole α)
    (hc : ∀ T ∈ G, T.Clean α) (hU : ∀ T ∈ G, T.D ≤ U) (hl : U ≤ m)
    (hact : ∀ t ≤ Fintype.card α, t ∉ E → (traces (busy α m t)).card ^ (8*16384) ≤ 2^n)
    (hQ : 4*(r.D 0 : ℝ) ≤ Q * gainBase^n)
    (hK : ∀ j ∈ Y, ∀ a, ((range (Erdos1183.weight wt univ+1)).filter fun z => tag j z = a).card ≤ K)
    (hL : ∀ T ∈ G, (project Y tag (fun T => T.foot wt) T).card ≤ L) :
    (timesOf (G.filter fun T => S.fails d (name T) ω)).card ≤
      (S.kinds v).card * S.arity v * L * (Y.card * K * (E.card + Q)) :=
  hb.time_bound h Tile.times hL (project_contact
    (fun T ht => (hc T ht).foot_inside wt)
    (r.foot_bound hk hn hr hA hm hwt ha hw hc hU hl hact hQ) hK)

end Tiles
end Erdos1183.Tree.Words.System

