import V3Transfer.Multiplicity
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

def ManyAt (D M I : Z) := ∀ U, OrdNormal M I U → ∀ a, AtRank M I U a →
  Expanded.Trace D I (U ∩ powers D I) ∧
    ∃ X, FullFiber D M I (U ∩ powers D I) a X ∧ Lists M X (powers M I)

def Many (D M : Z) := ∀ κ, Cutoffs.Measurable M κ → ManyAt D M κ.toZFSet

theorem trace_of_normal (m : ModelsZF D) (o : I.IsOrdinal) (u : OrdNormal D I U) :
    Expanded.Trace D I U := by
  refine ⟨u.internal,u,u.complete_below m o,?_⟩
  intro i y n
  obtain ⟨x,j,k⟩ := two u n (u.tails _ y)
  obtain rfl := mem_singleton.mp j
  exact mem_irrefl _ (mem_sep.mp k).2

theorem trace_of_mem (m : ModelsZF M) (d : ModelsZF D) (s : D ⊆ M) (k : Λ ∈ D)
    (w : Ω₀ < κ) (u : OrdNormal M Λ U) (p : U ∩ powers D Λ ∈ D) :
    Expanded.Trace D Λ (U ∩ powers D Λ) := by
  have e : U ∩ powers D Λ = restrictTo D Λ U := by
    ext X
    rw [restrictTo,mem_sep,mem_inter,and_comm]
  rw [e] at p ⊢
  exact trace_of_normal d (isOrdinal_toZFSet κ) (normal_restrict d m s k
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr w) (isOrdinal_toZFSet κ) u p)

theorem realized_family (m : ModelsZFC M) (d : ModelsZF D) (s : D ⊆ M) (k : I ∈ D)
    (o : I.IsOrdinal) (p : T ∈ D) (r : Expanded.Realized D M I T a) :
    FullFiber D M I T a (family M I (powers D I) T a) := by
  obtain ⟨U,u,_,q⟩ := r
  have h := s k
  obtain ⟨b,w,_,z⟩ := existence m h o u
  obtain rfl := MitchellChoice.Descent.unique m.1 h u z q
  exact ⟨(named m.1 m.1 (fun _ i => i) h (s (d.power _ k)) (s p) w).1,fun _ => member m.1 h w⟩

theorem many_from_old (d₀ : Secure W B κ) (j : ModelsZF J) (s : J ⊆ B) (k : Λ ∈ J)
    (p : ∀ U, OrdNormal W Λ U → (plus B Λ U ∩ powers J Λ) ∈ J)
    (q : ∀ U, OrdNormal W Λ U → ∀ a, AtRank W Λ U a → ∃ X, NormalFamily W Λ X ∧
      Lists W X (powers W Λ) ∧ ∀ H ∈ X, AtRank W Λ H a ∧
        plus B Λ H ∩ powers J Λ = plus B Λ U ∩ powers J Λ) : ManyAt J B Λ := by
  have t := d₀.corr
  intro H h a r
  obtain ⟨U,u,rfl⟩ := t.onto h
  have y := p _ u
  refine ⟨trace_of_mem t.tgt.1 j s k d₀.target.uncountable h y,?_⟩
  have z := realized_family t.tgt j s k t.ord y (a := a) ⟨_,h,rfl,r⟩
  obtain ⟨X,x,l,e⟩ := q _ u _ ((t.rank u).mp r)
  refine ⟨_,z,(keep_large d₀ x l).adjust ?_ (fun _ i => i)⟩
  intro Y w
  obtain ⟨L,i,rfl⟩ := (t.lifted_iff x).mp w
  exact (z.2 _).mpr ⟨t.up (x.2 _ i),(e _ i).2,t.rank_up (x.2 _ i) (e _ i).1⟩

theorem many_transfer (d₀ : Secure M V κ) (s : D ⊆ M) (y : ManyAt D M Λ) : ManyAt D V Λ := by
  have t := d₀.corr
  intro H h a r
  obtain ⟨U,u,rfl⟩ := t.onto h
  obtain ⟨z,X,x,l⟩ := y _ u _ ((t.rank u).mp r)
  rw [t.trace u (show powers D Λ ⊆ powers M Λ from fun _ k => upwards s k)]
  exact ⟨z,_,match_fiber t s x,keep_large d₀ x.normal l⟩

theorem Chosen.many (c₀ : Chosen B C) (s : D ⊆ B) (l : Many D B) : Many D C :=
  fun _ h => many_transfer (c₀.preserves _ (.inr h)) s (l _ (c₀.measurable.mpr h))

theorem restored_many (j₀ : Integration.Joint Ω D K W) (g₀ : MitchellChoice.Actual D W G) :
    Many D W := by
  intro κ h U u a r
  obtain ⟨_,_,t,A,_,_,b,_,z,f⟩ := Expanded.any_normal j₀ g₀ h.2.1 u
  obtain rfl := MitchellChoice.Descent.unique j₀.zfc.1 h.2.1.1 u z r
  obtain ⟨_,_,_,_,_,_,_,_,⟨v,⟨q,p⟩,_⟩,_⟩ := f
  exact ⟨t,_,realized_family j₀.zfc j₀.zf g₀.sub (g₀.ords _ h.2.1.1)
    (isOrdinal_toZFSet κ) t.1 ⟨_,u,rfl,r⟩,_,v,isFunc_unique q,p⟩

def CardinalFamily (D M I T a X : Z) :=
  FullFiber D M I T a X ∧
    (∃ F ∈ M, IsFunc (powers M I) X F ∧ Search.Code.Bounds.Injects (powers M I) X F) ∧
    ∀ U ∈ X, ∀ H ∈ X, ¬ Mitchell M I U H ∧ (U ≠ H → ¬ Boundary.Square M I I U H)

theorem ManyAt.realized (h₀ : ManyAt D M I) (m : ModelsZFC M) (k : I ∈ M) (o : I.IsOrdinal)
    (r : Expanded.Realized D M I T a) : Expanded.Trace D I T ∧ ∃ X, CardinalFamily D M I T a X := by
  obtain ⟨U,u,rfl,q⟩ := r
  obtain ⟨t,X,x,l⟩ := h₀ _ u _ q
  exact ⟨t,_,x,inject m x.1 (m.1.power _ k) l,antichain m.1 k o x.normal (a := a)
    (fun _ p => ((x.2 _).mp p).2.2)⟩

theorem ManyAt.normal (h₀ : ManyAt D M I) (m : ModelsZFC M) (k : I ∈ M) (o : I.IsOrdinal)
    (u : OrdNormal M I U) :
    Expanded.Trace D I (U ∩ powers D I) ∧ ∃ a ∈ M, AtRank M I U a ∧
      ∃ X, U ∈ X ∧ CardinalFamily D M I (U ∩ powers D I) a X := by
  obtain ⟨a,w,_,q⟩ := existence m k o u
  obtain ⟨t,X,x⟩ := h₀.realized m k o (T := U ∩ powers D I) (a := a) ⟨_,u,rfl,q⟩
  exact ⟨t,_,w,q,_,(x.1.2 _).mpr ⟨u,rfl,q⟩,x⟩

theorem ManyAt.pair (h₀ : ManyAt D M Λ) (m : ModelsZFC M) (c : CardinalIn M κ)
    (w : Ω₀ < κ) (u : OrdNormal M Λ U) : Expanded.Pair D M Λ := by
  have o := isOrdinal_toZFSet κ
  obtain ⟨_,a,r,q,X,_,x,⟨F,_,_,e⟩,p⟩ := h₀.normal m c.1 o u
  have l : ∅ ∈ powers M Λ := empty_space m.1 _
  have k := mem_powers.mpr (show Λ ∈ M ∧ Λ ⊆ Λ from ⟨c.1,fun _ z => z⟩)
  obtain ⟨S,t,v⟩ := e.1 _ l
  obtain ⟨T,y,z⟩ := e.1 _ k
  have ne : S ≠ T := by
    intro d
    have eq := e.2 _ l _ k _ y (d ▸ v) z
    have i := Ordinal.toZFSet_mem_toZFSet_iff.mpr w
    exact notMem_empty _ (eq.symm ▸ i)
  obtain ⟨s,b,f⟩ := (x.2 _).mp t
  obtain ⟨n,g,r'⟩ := (x.2 _).mp y
  have d := b.trans g.symm
  exact ⟨_,_,s,n,ne,d,⟨_,r,f,r'⟩,(p _ t _ y).1,(p _ y _ t).1,(p _ t _ y).2 ne,
    Expanded.Canonical.separate s.toIsMeasure n.toIsMeasure ne d⟩

theorem Many.not_ua (h₀ : Many D M) (m : ModelsZFC M) (l : UnboundedExtendibles M) :
    ¬ Boundary.OrdinalUA M ∧ ¬ TA.UA M := by
  obtain ⟨κ,_,p,U,u⟩ := Expanded.Existence.unbounded m.1 l _ m.1.omega_mem
  have h := Expanded.Normalize.measurable m.1 p.2.1 u
  obtain ⟨V,H,v,w,_,_,_,_,_,no,_⟩ := (h₀ κ h).pair m h.2.1 h.1 u
  have bad : ¬ Boundary.OrdinalUA M := fun q => no
    (q _ h.2.1.1 (isOrdinal_toZFSet _) _ _ v.toIsMeasure w.toIsMeasure)
  exact ⟨bad,fun t => bad ((Integration.ordinal_iff m.1).mp t)⟩

end
end V3Transfer
