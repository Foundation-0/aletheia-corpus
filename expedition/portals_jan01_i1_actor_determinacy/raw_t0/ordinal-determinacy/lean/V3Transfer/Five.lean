import V3Transfer.Properties
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}
open UniversalDet.MitchellChoice.Descent

open CanonicalContinuum.Definition

def Tower (D : Z) := ∃ f : Z → Z, Boundary.Fn D f ∧
  (∀ X ∈ D, X.IsOrdinal → ∃ i ∈ D, i.IsOrdinal ∧ X ∈ f i) ∧
  ∀ i ∈ D, i.IsOrdinal → f i ∈ D ∧ (f i).IsOrdinal ∧ ∀ j ∈ i,
    f j ∈ f i ∧
    Boundary.Projects D (CountableIn D (f j)) (CountableIn D (f i))
      (quasi D (f j)) (quasi D (f i)) (fun x => x ∩ f j) ∧
    ¬ Boundary.Square D (CountableIn D (f j)) (CountableIn D (f i)) (quasi D (f j)) (quasi D (f i))

theorem tower_of_class (v : Integration.ClassTower D K) : Tower D := by
  obtain ⟨_,f,_,u,p,_⟩ := v
  refine ⟨_,f,u,?_⟩
  intro i h o
  obtain ⟨_,k,b,_,_,_,q⟩ := p _ h o
  refine ⟨k,b,?_⟩
  intro j l
  exact ⟨(q _ l).1,(q _ l).2.1,(q _ l).2.2.2.1⟩

def Fifth (D M : Z) :=
  ¬ Boundary.OrdinalUA M ∧
  ∀ κ, Cutoffs.Measurable M κ →
    (∀ U, OrdNormal M κ.toZFSet U → U ∩ powers D κ.toZFSet ∈ D ∧
      OrdNormal D κ.toZFSet (U ∩ powers D κ.toZFSet)) ∧
    ∀ T a, Expanded.Realized D M κ.toZFSet T a → ∃ X, CardinalFamily D M κ.toZFSet T a X

/-- The five simultaneous clauses. SequenceGames packages payoff membership,
sequence closure, the same referee winner, and ordinary determinacy with one old sequence. -/
structure Five (D W : Z) : Prop where
  identity : D = (Foundations.Berkeley.N W).carrier
  count : (W : Set Z).Countable
  zfc : ModelsZFC W
  exterior : UnboundedExtendibles W
  games : Unified.SequenceGames D W
  zf : ModelsZF D
  dc : DC D
  ta : Weak.Universal D
  interior : UnboundedExtendibles D
  ua : Boundary.OrdinalUA D
  ketonen : ∀ I ∈ D, I.IsOrdinal → WellOrdered (IsMeasure D I) (Ketonen D I)
  mitchell : ∀ κ, CardinalIn D κ → WellOrdered (OrdNormal D κ.toZFSet) (Mitchell D κ.toZFSet)
  fine : ∀ X ∈ D, ∃! U, FineMeasure D X U
  tower : Tower D
  fifth : Fifth D W

theorem Many.fifth (h₀ : Many D M) (m : ModelsZFC M) (l : UnboundedExtendibles M) : Fifth D M := by
  refine ⟨(h₀.not_ua m l).1,?_⟩
  intro κ h
  have a := h₀ _ h
  have k := h.2.1.1
  have o := isOrdinal_toZFSet κ
  refine ⟨?_,fun _ _ r => (a.realized m k o r).2⟩
  intro U u
  have t := (a.normal m k o u).1
  exact ⟨t.1,t.2.1⟩

theorem Fifth.many (h₀ : Fifth D M) (m : ModelsZF M) (d : ModelsZF D) : Many D M := by
  intro κ h U u a r
  obtain ⟨p,q⟩ := h₀.2 _ h
  obtain ⟨X,x,⟨F,f,j,e⟩,_⟩ := q _ _ ⟨_,u,rfl,r⟩
  refine ⟨trace_of_normal d (isOrdinal_toZFSet κ) (p _ u).2,_,x,
    reverse_list m (m.power _ h.2.1.1) x.1 f j ?_⟩
  intro y l z t w i k
  exact e.2 y l z t w (pair_mem_prod.mp (j.1 i)).2 i k

theorem restored_five (j₀ : Integration.Joint Ω D K W) (g₀ : MitchellChoice.Actual D W G) :
    Five D W := by
  obtain ⟨_,u,_,k,q,_,f,_,_,⟨_,t⟩,_⟩ := j₀.comparisons
  exact ⟨j₀.identity,j₀.countable,j₀.zfc,j₀.exteriorLarge,Unified.sequenceGames j₀,j₀.zf,j₀.dc,
    j₀.ta,(Stronger.on_pair j₀).2.2.2.1,u,k,q,f,tower_of_class t,
    (restored_many j₀ g₀).fifth j₀.zfc j₀.exteriorLarge⟩

theorem Chosen.games (c₀ : Chosen B C) (p : D ⊆ B) (h : Unified.SequenceGames D B) :
    Unified.SequenceGames D C := by
  have s := c₀.shared
  have t := c₀.transfer
  have m := t.model.1
  refine ⟨fun a l r => h.1 a ((s.lists m a (fun i => p (r i))).mp l) r,?_,?_⟩
  · intro X x n A y i k
    exact (s.wins _ (p x) _ (p y.1) i).mpr (h.2.1 X x n A y i k)
  intro α a j A y v l o n φ f i r z
  have b := (s.ordinals _).mp a
  obtain ⟨w,q⟩ := t.old_list v l (fun i => (o i).2)
  have e : Def C (Definition.With (seqZ v)) A := Def.intro y.1 φ f i r z
  obtain ⟨g,d⟩ := pay_down m s (t.with_old w) b y e
  obtain ⟨_,u,ψ,l',j',r',z'⟩ := def_iff.mp d
  obtain ⟨k,p⟩ := h.2.2 _ b j A g v w q u ψ l' j' r' z'
  exact ⟨k,(s.games m b g).2.2.1.mpr p⟩

theorem Chosen.five (c₀ : Chosen B C) (h : Five D B) : Five D C := by
  have s : D ⊆ B := h.identity.symm ▸ Foundations.Berkeley.sub B
  exact ⟨h.identity.trans (congrArg (fun v => v.carrier) c₀.identity.expanded),
    c₀.count,c₀.zfc,c₀.unbounded,c₀.games s h.games,h.zf,h.dc,h.ta,h.interior,h.ua,
    h.ketonen,h.mitchell,h.fine,h.tower,
    (c₀.many s (h.fifth.many h.zfc.1 h.zf)).fifth c₀.zfc c₀.unbounded⟩

theorem one_model (h : Five D B) :
    ∃ C, Chosen B C ∧ PairProperties B C ∧ SameOrders D B C ∧ Five D C := by
  obtain ⟨C,c⟩ := companion h.zfc h.count h.exterior
  exact ⟨_,c,c.pair_properties,c.orders (h.identity.symm ▸ Foundations.Berkeley.sub B),c.five h⟩

theorem two_models (h : ∃ D B, CanonicalContinuum.Canonical.ContinuumTwo B ∧ Five D B) :
    ∃ D B C, CanonicalContinuum.Canonical.ContinuumTwo B ∧ CH C ∧ Five D B ∧ Five D C ∧
      Chosen B C ∧ PairProperties B C ∧ SameOrders D B C := by
  obtain ⟨D,B,b,w⟩ := h
  obtain ⟨C,c,p,q,f⟩ := one_model w
  exact ⟨_,_,_,b,c.ch,w,f,c,p,q⟩

end
end V3Transfer
