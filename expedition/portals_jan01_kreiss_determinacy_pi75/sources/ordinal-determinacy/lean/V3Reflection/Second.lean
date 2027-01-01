import V3Reflection.Statements
import V3Invariant.Club
import Continuum.GroundLists
import Continuum.UniformGrounds
import Continuum.Collapse
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F T U Y E C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open V3Invariant UniversalDet.Boundary UniversalDet.Measure UniversalDet.TA
open CanonicalContinuum.Obstruction
local notation "Λ₀" => κ.toZFSet
local notation "Δ₀" => δ.toZFSet

/-- Slice of the first κ ordinals having a countable cofinal sequence in M.
    The definition also applies to the mantle, without any axioms for the mantle. -/
def slice (M : Z) (κ : UniversalDet.Ord) := κ.toZFSet.sep fun x => Omega.CofOmega M x.rank

theorem slice_iff : α.toZFSet ∈ slice M κ ↔ α < κ ∧ Omega.CofOmega M α := by
  rw [slice,mem_sep,Ordinal.rank_toZFSet,Ordinal.toZFSet_mem_toZFSet_iff]

def Witness (w x f : Z) := Limit.NoLast x ∧ IsFunc w x f ∧
  ∀ y ∈ x, ∃ n ∈ w, ∃ z ∈ x, pair n z ∈ f ∧ y ∈ z

theorem slice_od (m : ModelsZF V) (d : Definition.Class V IsOrdinal M) (s : M ⊆ V)
    (k : Λ₀ ∈ V) : OD V (slice M κ) := by
  let P := fun (_ : Z) (v : Option (Option Unit) → Z) =>
    Witness (v none) (v (some (some ()))) (v (some none))
  have c : Expressible P := by unfold P Witness Limit.NoLast; firstOrder
  have w : Def V IsOrdinal W₀ := parameter m.omega_mem (isOrdinal_toZFSet _)
  have a : Def V IsOrdinal Λ₀ := parameter k (isOrdinal_toZFSet _)
  have p := ((Pred.inClass d (none : Option Unit)).conj ((Pred.of_code m c).fix w)).bind
  have h : Definition.Class V IsOrdinal (slice M κ) := by
    apply (a.members.conj p).change
    intro v _
    change ((v () ∈ Λ₀) ∧ ∃ F ∈ V, F ∈ M ∧ Witness W₀ (v ()) F) ↔ v () ∈ slice M κ
    rw [slice,mem_sep]
    apply and_congr_right
    intro t
    obtain ⟨α,_,r⟩ := Ordinal.mem_toZFSet_iff.mp t
    rw [← r,Ordinal.rank_toZFSet,← Omega.count_iff]
    exact ⟨fun ⟨F,_,j,n,f,u⟩ => ⟨n,_,j,f,u⟩,fun ⟨n,F,j,f,u⟩ => ⟨_,s j,j,n,f,u⟩⟩
  exact od_iff.mpr (h.capture m k sep_subset)

theorem mantle_class (m : ModelsZFC M) : Definition.Class M IsOrdinal (mantle M) := by
  refine Geology.intersection (fun _ i => i) (Geology.class_self _ _)
    (Validation.uniform m) sep_subset m.1.empty (parameter m.1.empty (by simp)) ?_
  intro x
  rw [mantle,mem_sep]
  exact ⟨fun h => ⟨h _ (Validation.self m) m.1.empty,fun _ g => h _ g g.1.1.empty⟩,
    fun h _ g _ => h.2 _ g⟩

theorem mantle_od (m : ModelsZFC M) (k : Λ₀ ∈ M) : OD M (slice (mantle M) κ) :=
  slice_od m.1 (mantle_class m) sep_subset k

theorem mantle_hod (m : ModelsZFC M) (k : Λ₀ ∈ M) : slice (mantle M) κ ∈ HOD M := by
  rw [← Parameters.hod m.1]
  refine Parameters.introduce m.1 m.1.empty ((od_iff.mp (mantle_od m k)).compose ?_) ?_
  · exact fun _ i o => parameter i (.inl o)
  intro x q
  have a := (mem_sep.mp q).1
  exact Parameters.ord_mem m.1 (m.1.trans _ k a) ((isOrdinal_toZFSet κ).mem a)

theorem slice_transfer (s : N ⊆ M)
    (w : ∀ x : Play (Letter Λ₀), playZ x ∈ M → playZ x ∈ N) : slice N κ = slice M κ := by
  ext x
  by_cases h : x ∈ Λ₀
  · obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    rw [slice_iff,slice_iff]
    refine and_congr Iff.rfl ⟨fun ⟨r,F,i,q,g⟩ => ⟨r,_,s i,q,g⟩,?_⟩
    rintro ⟨r,F,i,q,g⟩
    have p := Companion.widen (Limit.Packing.sub l.le) q
    obtain ⟨a,rfl⟩ := isFunc_iff_play.mp p
    exact ⟨r,_,w _ i,q,g⟩
  exact iff_of_false (fun t => h (mem_sep.mp t).1) (fun t => h (mem_sep.mp t).1)

theorem slice_eq (g : Geology.Ground W V) (_k : Λ₀ ∈ W)
    (same : ∀ U, Geology.Ground U V → ∀ x : Play (Letter Λ₀), playZ x ∈ W → playZ x ∈ U) :
    slice (mantle V) κ = slice W κ :=
  slice_transfer (fun _ i => (mem_sep.mp i).2 W g)
    (fun x i => mem_sep.mpr ⟨g.sub i,fun _ h => same _ h x i⟩)

theorem slice_j (d : Situation M) (k : Λ₀ ∈ M) : slice (J M) κ = slice M κ := by
  refine slice_transfer d.inner.describes.sub ?_
  intro x i
  exact d.inner.closed (fun n => (x n).val) i (fun n =>
    d.inner.ordinals _ (d.m.1.trans _ k (x n).property)
      ((isOrdinal_toZFSet κ).mem (x n).property))

theorem slice_j_od (d : Situation M) (k : Λ₀ ∈ M) : OD (J M) (slice M κ) := by
  rw [← slice_j d k]
  exact slice_od d.inner.zf (Geology.class_self _ _) (fun _ h => h)
    (d.inner.ordinals _ k (isOrdinal_toZFSet _))

/-- The order type of a club in a regular cardinal is larger than every
    smaller δ. Only the lower bound is needed. -/
theorem club_type {f : Z → Z} (m : ModelsZFC M) (k : Omega.Big M κ)
    (c : Omega.Club M κ C) (t : Lift.Collapse M C (Gap.precedes C) D f)
    (h : δ < κ) : Δ₀ ∈ D := by
  have s : Approx.Surjects C D (graphOn C f) := by
    have a (x) (i : x ∈ C) := (t.range _).mpr ⟨_,i,rfl⟩
    refine ⟨isFunc_iff.mpr ⟨?_,?_,?_⟩,?_⟩
    · intro z b
      obtain ⟨_,i,rfl⟩ := mem_graphOn.mp b
      exact pair_mem_prod.mpr ⟨i,a _ i⟩
    · exact fun _ _ _ p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
    · exact fun _ i => ⟨_,a _ i,pair_graphOn.mpr ⟨i,rfl⟩⟩
    intro z i
    obtain ⟨_,b,rfl⟩ := (t.range _).mp i
    exact ⟨_,b,pair_graphOn.mpr ⟨b,rfl⟩⟩
  obtain ⟨F,u,v,e⟩ := Obstruction.reverse_map m.1 c.mem t.target t.graph s
    (fun _ i _ j _ p q => Gap.injective t c.sub i j
      ((pair_graphOn.mp p).2.symm.trans (pair_graphOn.mp q).2))
  have a : D.rank.toZFSet = D := (Gap.order_type t c.sub).toZFSet_rank_eq
  rcases lt_or_ge δ D.rank with p|p
  · exact a ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr p
  have g := Companion.widen c.sub v
  rw [← a] at g
  obtain ⟨β,l,b⟩ := k.reg _ (p.trans_lt h) _ u g
  rw [a] at b
  obtain ⟨γ,r,n,z⟩ := c.unbounded β l
  have i := (t.range _).mpr ⟨_,z,rfl⟩
  exact (mem_irrefl _ (b _ i _ (e _ i _ z (pair_graphOn.mpr ⟨z,rfl⟩))
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr n))).elim

/-- A limit of a strictly increasing δ-sequence in C. The sequence
    is the first δ entries in its unique order enumeration. -/
theorem club_limit {f : Z → Z} (k : Omega.Big M δ) (m : ModelsZF M)
    (c : Omega.Club M κ C) (t : Lift.Collapse M C (Gap.precedes C) D f) (d : Δ₀ ∈ D) :
    ∃ a ∈ C, (∀ x ∈ C, f x ∈ Δ₀ → x ∈ a) ∧
      ∀ y ∈ a, ∃ x ∈ C, f x ∈ Δ₀ ∧ y ∈ x := by
  have l := (Limit.noLast_iff _).mpr (k.limit m)
  have m₁ (x y) (i : x ∈ C) (j : y ∈ C) (p : f x ∈ f y) : x ∈ y := by
    obtain ⟨z,u,b,r⟩ := (t.members _ j _).mp p
    obtain rfl := Gap.injective t c.sub u i r
    exact (pair_filterPairs.mp b).2
  have lift (x) (i : x ∈ C) (j : f x ∈ Δ₀) : ∃ z ∈ C, f z ∈ Δ₀ ∧ x ∈ z := by
    obtain ⟨y,u,h⟩ := l.2 _ j
    obtain ⟨z,v,rfl⟩ := (t.range _).mp ((Gap.order_type t c.sub).isTransitive _ d u)
    exact ⟨_,v,u,m₁ _ _ i v h⟩
  obtain ⟨z,v,w⟩ := (t.range _).mp d
  obtain ⟨a,⟨u,r⟩,b⟩ := mem_wf.has_min {a | a ∈ Λ₀ ∧ ∀ x ∈ C, f x ∈ Δ₀ → x ∈ a}
    ⟨z,c.sub v,fun x i j => m₁ _ _ i v (w.symm ▸ j)⟩
  have o := isOrdinal_toZFSet κ
  have s (y) (e : y ∈ a) : ∃ x ∈ C, f x ∈ Δ₀ ∧ y ∈ x := by
    by_contra fail
    apply b y ⟨o.isTransitive _ u e,?_⟩ e
    intro x i j
    obtain ⟨z,g,p,q⟩ := lift x i j
    rcases (o.mem (c.sub g)).mem_trichotomous ((o.mem u).mem e) with t|t|t
    · exact ((o.mem u).mem e).mem_trans q t
    · rwa [← t]
    exact (fail ⟨_,g,p,t⟩).elim
  refine ⟨_,((Omega.closed_iff c.mem).mpr c).2.2 _ u ⟨?_,?_⟩ ?_,r,s⟩
  · obtain ⟨_,i,_⟩ := l.1
    obtain ⟨x,j,rfl⟩ := (t.range _).mp ((Gap.order_type t c.sub).isTransitive _ d i)
    exact ⟨_,r _ j i,rfl⟩
  · intro y e
    obtain ⟨_,i,j,g⟩ := s _ e
    exact ⟨_,r _ i j,g⟩
  intro y e
  obtain ⟨_,i,j,g⟩ := s _ e
  exact ⟨_,r _ i j,g,i⟩

/-- Transfer a hypothetical countable cofinal sequence to indices in δ,
    using an actual choice function in the ambient transitive model. -/
theorem limit_high {f : Z → Z} (m : ModelsZFC M) (k : Omega.Big M δ)
    (c : Omega.Club M κ C) (t : Lift.Collapse M C (Gap.precedes C) D f)
    (d : Δ₀ ∈ D) (j : a ∈ C) (u : ∀ x ∈ C, f x ∈ Δ₀ → x ∈ a)
    (q : ∀ y ∈ a, ∃ x ∈ C, f x ∈ Δ₀ ∧ y ∈ x) :
    ¬ Omega.Count M W₀ a := by
  rintro ⟨_,F,b,fn,h⟩
  let R := filterPairs (prod W₀ Δ₀) fun i l =>
    ∃ y ∈ a, pair i y ∈ F ∧ ∃ z ∈ C, y ∈ z ∧ pair z l ∈ graphOn C f
  have r : R ∈ M := by
    let w := fun n : Fin 4 => some (some (some n))
    let P := fun (_ : Z) (v : Forcing.Three (Fin 4) → Z) =>
      ∃ y ∈ v (w 0), pair (v (some none)) y ∈ v (w 1) ∧
        ∃ z ∈ v (w 2), y ∈ z ∧ pair z (v none) ∈ v (w 3)
    have e : Expressible P := by unfold P; firstOrder
    have i : InModel M ![a,F,C,graphOn C f] := by
      intro n; fin_cases n; exact m.1.trans _ c.mem j; exact b; exact c.mem;exact t.graph
    exact Long.filter_in m.1 (m.1.product m.1.omega_mem k.card.1) e i (fun _ _ _ => Iff.rfl)
  have p (i) (e : i ∈ W₀) : ∃ l ∈ Δ₀, pair i l ∈ R := by
    obtain ⟨y,n,v⟩ := (isFunc_iff.mp fn).2.2 _ e
    obtain ⟨z,l,o,yz⟩ := q _ n
    exact ⟨_,o,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,o⟩,_,n,v,_,l,yz,
      pair_graphOn.mpr ⟨l,rfl⟩⟩⟩
  obtain ⟨G,g,o,s⟩ := Omega.select m m.1.omega_mem k.card.1 r p
  obtain ⟨β,l,v⟩ := k.reg _ k.uncountable _ g o
  have e := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  obtain ⟨x,i,w⟩ := (t.range _).mp ((Gap.order_type t c.sub).isTransitive _ d e)
  obtain ⟨n,n',y,_,ny,xy⟩ := h _ (u _ i (w.symm ▸ e))
  obtain ⟨z,nz,_⟩ := o.2 n n'
  obtain ⟨_,y',_,ny',z',a',b',c'⟩ := pair_filterPairs.mp (s nz)
  obtain rfl := isFunc_unique fn ny ny'
  have xz := ((isOrdinal_toZFSet κ).mem (c.sub a')).mem_trans xy b'
  have m₁ : f x ∈ f z' := (t.members _ a' _).mpr ⟨_,i,
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a',i⟩,xz⟩,rfl⟩
  rw [w,← (pair_graphOn.mp c').2] at m₁
  exact mem_irrefl _ (v _ n' _ nz m₁)

theorem split_high (m : ModelsZFC M) (b : Omega.Big M κ) (l : Omega.Big M δ)
    (h : δ < κ) (c : Omega.Club M κ C) :
    (∃ x ∈ C, x ∈ slice M κ) ∧ ∃ x ∈ C, x ∉ slice M κ := by
  obtain ⟨α,i,_,a,j,_⟩ := c.meet c m b h
  refine ⟨⟨_,j,slice_iff.mpr ⟨i,a⟩⟩,?_⟩
  obtain ⟨D,f,t⟩ := Gap.predecessors m c.mem
  have d := club_type m b c t h
  obtain ⟨x,k,u,v⟩ := club_limit l m.1 c t d
  obtain ⟨β,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (c.sub k)
  exact ⟨_,k,fun r => limit_high m l c t d k u v (Omega.count_iff.mpr (slice_iff.mp r).2)⟩

theorem split (m : ModelsZFC M) (b : Omega.Big M κ) (l : OmegaOne M Δ₀) (h : δ < κ)
    (c : Omega.Club M κ C) : (∃ x ∈ C, x ∈ slice M κ) ∧ ∃ x ∈ C, x ∉ slice M κ := by
  obtain ⟨γ,n⟩ := next_exists m.1 m.1.omega_mem
  obtain rfl := Ordinal.toZFSet_injective (l.unique (FiniteSupport.first m.1 n))
  exact split_high m b (Collapse.first_big m n) h c

theorem second (d : Situation M) (w : Weak.Universal (J M))
    (b : Omega.Big M κ) (l : OmegaOne M Δ₀) (h : δ < κ) :
    OD (J M) (slice M κ) ∧
    (∀ C, Omega.Club M κ C → (∃ x ∈ C, x ∈ slice M κ) ∧ ∃ x ∈ C, x ∉ slice M κ) ∧
    ∀ A, IsPayoff (J M) V3Invariant.Two A → slice M κ ∉ I M A := by
  refine ⟨slice_j_od d b.card.1,fun _ c => split d.m b l h c,?_⟩
  intro A a p
  obtain ⟨C,c,q⟩ := I.club d w a b p sep_subset
  obtain ⟨⟨_,z,u⟩,⟨_,r,s⟩⟩ := split d.m b l h c
  exact q.elim (fun j => s (j r)) (fun j => j _ z u)

/-- At the actual first two uncountable cardinals, for a common model.
    The second witness is fixed before quantification over the parameters. -/
theorem first_two (d : Situation M) (w : Weak.Universal (J M))
    (l : Next M Ω₀ δ) (n : Next M δ κ) :
    (∀ S ∈ J M, S ⊆ Δ₀ →
      ∃ A, IsPayoff (J M) V3Invariant.Two A ∧ S ∈ Hod M A ∧ S ∈ I M A ∧
        ∀ ⦃V⦄, Geology.Ground M V → S ∈ J V) ∧
    OD (J M) (slice M κ) ∧
    (∀ C, Omega.Club M κ C → (∃ x ∈ C, x ∈ slice M κ) ∧ ∃ x ∈ C, x ∉ slice M κ) ∧
    ∀ A, IsPayoff (J M) V3Invariant.Two A → slice M κ ∉ I M A := by
  have m := d.m
  have a := FiniteSupport.first m.1 l
  have r := l.above m.1 m.1.omega_mem
  have h := n.above m.1 l.mem
  have b : Omega.Big M κ := ⟨n.initial m.1 l.mem,r.trans h,
    n.regular m.1 l.mem r.le (Coding.history m l.mem)⟩
  exact ⟨fun _ i j => capture_first d w a i j,second d w b a h⟩

end
end V3Reflection
