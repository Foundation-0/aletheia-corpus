import Continuum.BinaryChain
import Continuum.BinaryPower
import Continuum.PositionLists
import Continuum.BranchJoin
import Continuum.RegularPreserved
import Continuum.FreshList

/- Adapted from the authenticated Continuum binary forcing lemmas.
   The coordinate height may equal ω. The uncountability assumption on
   the first coordinate is absent. -/
namespace V3Main.Bits
open CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open CanonicalContinuum.Binary hiding base top add unused separate generic_split large small_against union_small compatible chain
open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀

structure Context (M : Z) (γ ε : UniversalDet.Ord) : Prop where
  model : ModelsZF M
  row : γ.toZFSet ∈ M
  height : ε.toZFSet ∈ M
  infinite : Ω₀ ≤ γ
  limit : Order.IsSuccLimit γ
  cardinal : CardinalIn M γ
  regular : RegularBound M γ
  rectangles : Packs M γ
  dc : ∀ α < γ, HistoryDC M α
  below : γ < ε

variable (w : Context M γ ε)
include w

theorem base : Base M P₀ R₀ := ⟨w.model,reverse_order w.model
  (conditions_mem w.model w.row w.height)⟩

theorem top : IsTop P₀ R₀ ∅ := by
  have h : (∅ : Z) ∈ P₀ := by
    apply member.mpr
    refine ⟨w.model.empty,empty_subset _,?_,0,Ordinal.omega0_pos.trans_le w.infinite,
      _,w.model.empty,?_,?_⟩
    · exact fun {_ _ _} p => (notMem_empty _ p).elim
    · exact fun {_ _ _} p => (notMem_empty _ p).elim
    exact fun _ p => (notMem_empty _ p).elim
  exact ⟨h,fun _ a => reverse_mem.mpr ⟨a,h,empty_subset _⟩⟩

theorem add (h : p ∈ P₀) (a : i ∈ Γ) (b : j ∈ E₀) (c : z ∈ 𝟚) (u : pair i j ∉ Columns.args p) :
    insert (pair (pair i j) z) p ∈ P₀ := by
  obtain ⟨d,k,r,s⟩ := member.mp h
  have m := w.model
  have e := m.ordered (m.ordered (m.trans _ w.row a) (m.trans _ w.height b))
    (m.trans _ (natZ_mem m 2) c)
  refine member.mpr ⟨m.adjoin e d,?_,adjoin_unique r u,larger m w.row w.limit e s⟩
  intro y v
  rcases mem_insert_iff.mp v with rfl|l
  · exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,c⟩
  exact k l

theorem unused (h : p ∈ P₀) : ∃ i ∈ Γ, ∀ j ∈ E₀, pair i j ∉ Columns.args p := by
  by_contra! nh
  have m := w.model
  obtain ⟨d,_,_,s⟩ := member.mp h
  obtain ⟨α,l,F,f,u,c⟩ := domain_small m w.row d s
  have a := m.trans _ w.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  apply w.cardinal.2 α l
  apply Columns.total m a w.row ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (Ordinal.omega0_pos.trans_le w.infinite)⟩ (Approx.projection_internal m a w.row f) (projection_uv u)
  intro i k
  obtain ⟨b,e,j⟩ := nh i k
  obtain ⟨x,t,r⟩ := c _ j
  have y := m.trans _ w.height e
  exact ⟨x,t,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨t,k⟩,
    _,m.ordered (m.trans _ w.row k) y,r,b,y,rfl⟩⟩

theorem separate (h : p ∈ P₀) (l : x ∈ E₀) (r : y ∈ E₀) (n : x ≠ y) :
    ∃ q ∈ P₀, p ⊆ q ∧ ∃ i ∈ Γ, pair (pair i x) (natZ 0) ∈ q ∧ pair (pair i y) (natZ 1) ∈ q := by
  obtain ⟨i,a,t⟩ := unused w h
  have j := add w h a l (natZ_lt.mpr (show 0 < 2 by decide)) (t _ l)
  have e : pair i y ∉ Columns.args (insert (pair (pair i x) (natZ 0)) p) := by
    rintro ⟨z,b⟩
    rcases mem_insert_iff.mp b with eq|k
    · exact n (pair_inj.mp (pair_inj.mp eq).1).2.symm
    exact t _ r ⟨_,k⟩
  exact ⟨_,add w j a r (natZ_lt.mpr (show 1 < 2 by decide)) e,
    fun _ k => mem_insert_of_mem _ (mem_insert_of_mem _ k),i,a,
    mem_insert_of_mem _ (mem_insert _ _),mem_insert _ _⟩
theorem generic_split (g : Forcing.Generic M P₀ R₀ G) (l : x ∈ E₀) (r : y ∈ E₀) (n : x ≠ y) :
    ∃ i ∈ Γ, pair (pair i x) (natZ 0) ∈ ⋃₀ G ∧ pair (pair i y) (natZ 1) ∈ ⋃₀ G := by
  have m := w.model
  have a := m.trans _ w.height l
  have b := m.trans _ w.height r
  let u := fun i : Fin 5 => some i
  have d := diff_code (u 0) (u 1) (u 2) (u 3) (u 4) none
  have t : InModel M ![Γ,x,y,natZ 0,natZ 1] := by
    intro j; fin_cases j; exact w.row; exact a; exact b; exact natZ_mem m 0; exact natZ_mem m 1
  have z := (base w).order.conditions
  have i : (P₀).sep (Diff M Γ x y (natZ 0) (natZ 1)) ∈ M := d.sep m z _ t
  have f : ∀ p ∈ G, ∃ q ∈ (P₀).sep (Diff M Γ x y (natZ 0) (natZ 1)), relates R₀ q p := by
    intro p k
    have e := g.cond _ k
    obtain ⟨q,h,o,j,v,c,d⟩ := separate w e l r n
    have j' := m.trans _ w.row v
    exact ⟨_,mem_sep.mpr ⟨h,j,v,(cell_iff m j' a).mpr c,(cell_iff m j' b).mpr d⟩,
      reverse_mem.mpr ⟨h,e,o⟩⟩
  obtain ⟨p,h,e⟩ := (base w).meet g i f
  obtain ⟨j,k,s,t⟩ := (mem_sep.mp e).2
  have j' := m.trans _ w.row k
  exact ⟨j,k,mem_sUnion_of_mem ((cell_iff m j' a).mp s) h,mem_sUnion_of_mem ((cell_iff m j' b).mp t) h⟩

theorem large (g : Forcing.Generic M P₀ R₀ G) :
    Diagram.Blocks.LargePower V₁ Γ E₀ := by
  have z := base w
  have m := z.zf g
  have k := z.ground g w.row
  have l := z.ground g w.height
  have u := m.union _ (z.generic_mem g)
  have e := natZ_mem m 1
  refine ⟨_,graph_mem m k l u e,graph_func m k l u e,?_⟩
  intro x a y b X h t
  by_contra ne
  obtain ⟨i,j,o,d⟩ := generic_split w g a b ne
  have v := m.trans _ k j
  have r := ((pair_filterPairs.mp t).2 i v).mpr ⟨j,(cell_iff m v (m.trans _ l b)).mpr d⟩
  have s := (cell_iff m v (m.trans _ l a)).mp (((pair_filterPairs.mp h).2 i v).mp r).2
  have eq := union_unique g o s
  have c := natZ_lt.mpr (show 0 < 1 by decide)
  rw [eq] at c
  exact (lt_irrefl 1) (natZ_lt.mp c)
theorem small_against (u : p ∈ P₀) :
    against M Γ E₀ p ∈ M ∧ SmallDomain M γ (against M Γ E₀ p : Set Z) := by
  have m := w.model
  have a := (member.mp u).1
  have z := natZ_mem m 2
  have y := m.product (m.product w.row w.height) z
  have e : Expressible (fun M (v : Option (Fin 2) → Z) =>
      ∃ a ∈ v (some 0), ∃ x ∈ M, ∃ b ∈ v (some 1), ∃ c ∈ v (some 1),
        a = pair x b ∧ v none = pair x c ∧ c ≠ b) := by firstOrder
  refine ⟨e.sep m y ![p,𝟚] (by intro i; fin_cases i; exact a; exact z),?_⟩
  let R := filterPairs (prod p (Graph Γ E₀)) (Opposite M)
  have r : R ∈ M := Long.filter_in m (m.product a y)
    (opposite_code (some (some (some (0 : Fin 1)))) (some none) none)
    (i := ![𝟚]) (by intro i; fin_cases i; exact z) (fun _ _ _ => Iff.rfl)
  apply partial_image_small m w.row a y r (fun {_ _ _} c d =>
    unique (pair_filterPairs.mp c).2 (pair_filterPairs.mp d).2) (member.mp u).2.2.2
  intro x t
  obtain ⟨l,b,e,k⟩ := mem_sep.mp t
  exact ⟨l,b,e,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,l⟩,k⟩⟩

theorem union_small (h : p ∈ P₀) (k : q ∈ P₀) :
    SmallDomain M γ ((p ∪ q : Z) : Set Z) := by
  let r : Iteration.Row {s | SmallDomain M γ s} := ⟨M,w.model,γ,
    Ordinal.omega0_pos.trans_le w.infinite,w.row,short_choice w.model w.row w.dc,
    w.regular,w.rectangles,fun _ => Iff.rfl⟩
  have a : (2 : UniversalDet.Ord) < γ := by
    have l := Ordinal.natCast_lt_omega0 (2 : ℕ)
    rw [Nat.cast_ofNat] at l
    exact l.trans_le w.infinite
  exact r.two_domains (X := p) (Y := q) a (member.mp h).1 (member.mp k).1
    (member.mp h).2.2.2 (member.mp k).2.2.2 (fun _ i => mem_union.mp i)
theorem compatible (a : p ∈ P₀) (b : q ∈ P₀)
    (z : ¬ ∃ x ∈ against M Γ E₀ p, x ∈ q) :
    ∃ r ∈ P₀, relates R₀ r p ∧ relates R₀ r q := by
  obtain ⟨x,s,u,_⟩ := member.mp a
  obtain ⟨y,t,v,_⟩ := member.mp b
  have h : p ∪ q ∈ P₀ := by
    apply member.mpr
    refine ⟨w.model.un x y,fun _ r => (mem_union.mp r).elim (fun k => s k) (fun k => t k),
      ?_,union_small w a b⟩
    intro i l k o e
    rcases mem_union.mp o with r|r <;> rcases mem_union.mp e with d|d
    · exact u r d
    · exact failure w.model a b z r d
    · exact (failure w.model a b z d r).symm
    exact v r d
  exact ⟨_,h,reverse_mem.mpr ⟨h,a,fun _ i => mem_union.mpr (.inl i)⟩,
    reverse_mem.mpr ⟨h,b,fun _ i => mem_union.mpr (.inr i)⟩⟩

theorem chain (l : Rows.Level M ε) (n : Next M γ δ) (o : δ < ε)
    (a : Lists M Γ (Arithmetic.SmallGraphs M Γ)) : Chain M P₀ R₀ δ := by
  intro F f e
  have m := w.model
  have c := short_choice m w.height l.dc
  obtain ⟨T,z,u,h⟩ := Isolation.table m c o n.mem w.row (base w).order.conditions f e
    (fun _ v => (member.mp v).2.2.2)
  by_contra k
  apply Isolation.bound m w.cardinal (Ordinal.omega0_pos.trans_le w.infinite)
    (l.dc _ w.below) z u a n
  intro i x
  obtain ⟨p,y,_⟩ := e.2 i x
  have q := (pair_mem_prod.mp (e.1 y)).2
  obtain ⟨b,v⟩ := small_against w q
  refine ⟨_,b,⟨fun _ t s => avoids (member.mp q).2.2.1 t ((h _ _ y _).mp s),?_⟩,v⟩
  intro j d g
  obtain ⟨r,s,_⟩ := e.2 j d
  have b := (pair_mem_prod.mp (e.1 s)).2
  by_contra t
  exact k ⟨i,x,j,d,g.symm,p,y,r,s,compatible w q b (by
    rintro ⟨a,w,e⟩
    exact t ⟨a,w,(h _ _ s _).mpr e⟩)⟩


omit w

theorem omega_regular (M : Z) : RegularBound M Ω₀ := by
  intro α l F _ v
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp l
  have b (j : ℕ) (hj : j ≤ n) : ∃ k : ℕ, ∀ i ∈ natZ j, ∀ t, pair i t ∈ F → t ⊆ natZ k := by
    induction j with
    | zero =>
      refine ⟨0,?_⟩
      intro i e
      obtain ⟨_,d,_⟩ := natZ_cases e
      omega
    | succ j ih =>
      obtain ⟨k,h⟩ := ih (by omega)
      obtain ⟨t,h₁,_⟩ := v.2 _ (natZ_lt.mpr (show j < n by omega))
      obtain ⟨u,rfl⟩ := omegaZ_cases (pair_mem_prod.mp (v.1 h₁)).2
      refine ⟨max k u,?_⟩
      intro i e y r
      obtain ⟨a,aa,rfl⟩ := natZ_cases e
      by_cases e : a = j
      · subst a
        obtain rfl := isFunc_unique v r h₁
        exact sub (Nat.cast_le.mpr (le_max_right k u))
      exact fun _ z => sub (Nat.cast_le.mpr (le_max_left k u)) (h _ (natZ_lt.mpr (by omega)) _ r z)
  obtain ⟨k,t⟩ := b n le_rfl
  exact ⟨_,Ordinal.natCast_lt_omega0 k,t⟩

theorem level (m : ModelsZFC M) (k : Γ ∈ M) (l : Ω₀ ≤ γ) (n : Next M γ ε) :
    Rows.Level M ε :=
  ⟨l.trans_lt (n.above m.1 k),n.initial m.1 k,n.regular m.1 k l (Coding.history m k),
    fun _ h => Coding.history m (low m.1 n.mem h)⟩

theorem context (m : ModelsZFC M) (h : E₀ ∈ M) (l : Ω₀ < ε) : Context M Ω₀ ε := by
  have a := Branches.omega_card m.1
  exact ⟨m.1,m.1.omega_mem,h,le_rfl,a.limit m.1 le_rfl,a,omega_regular M,
    packs m.1 a le_rfl,fun _ k => Coding.history m (low m.1 m.1.omega_mem k),l⟩

theorem ccc (m : ModelsZFC M) (n : Next M Ω₀ δ) (t : Next M δ ε) :
    Chain M (conditions M omegaZ E₀) (reverse (conditions M omegaZ E₀)) δ := by
  have h := n.above m.1 m.1.omega_mem
  have k := t.above m.1 n.mem
  exact chain (context m t.mem (h.trans k)) (level m n.mem h.le t) n k
    (Referee.positions_list m m.1.omega_mem le_rfl m.1.omega_mem
      (Lists.idle m.1 m.1.omega_mem) ⟨_,natZ_in_omega 0⟩)

theorem control (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (n : Next M Ω₀ δ) (t : Next M δ ε) :
    ChainCondition.Control M (conditions M omegaZ E₀) (reverse (conditions M omegaZ E₀)) δ := by
  have h := n.above m.1 m.1.omega_mem
  exact ⟨base (context m t.mem (h.trans (t.above m.1 n.mem))),cnt,n.mem,Ordinal.omega0_pos.trans h,
    Coding.history m n.mem,ccc m n t⟩

end
end V3Main.Bits
