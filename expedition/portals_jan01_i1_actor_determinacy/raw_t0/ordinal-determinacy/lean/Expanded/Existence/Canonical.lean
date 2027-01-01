import Unified.Result
import Comparison.Verified

/-!
The canonical wellorder for the restored pair. In the exterior test the
set of moves, the graph of each minimum function and the witnessing club
are evaluated in W. The ultrafilter laws use the algebra C, including
all W-coded countable sequences, even when C is smaller than P(I) in W.
-/
namespace UniversalDet.Expanded.Canonical
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Forcing Companion Successor
open Foundations Integration
variable {Ω : Cardinal.{0}} {D K W I C X A : Z}

theorem streams (r : Joint Ω D K W) (hx : X ∈ D) :
    sequences W X = sequences D X := by
  ext p
  constructor
  · intro k
    obtain ⟨x,hx',rfl⟩ := Companion.as_play k
    exact all_sequences x (r.plays X hx x hx')
  · intro k
    obtain ⟨x,hx',rfl⟩ := Companion.as_play k
    exact all_sequences x (r.inner.sub hx')

/-- Both seats use the same union payoff. For the second seat the club
is contained in the relative complement in the shared countable sets. -/
def Shared (D W : Z) : Prop :=
  ∀ X ∈ D, CountableIn W X = CountableIn D X ∧
    ∀ A ∈ powers D (CountableIn D X),
      IsPayoff D (CountableIn D X) (unionGame D X A) ∧
      IsPayoff W (CountableIn W X) (unionGame W X A) ∧
      unionGame W X A = unionGame D X A ∧
      (Weak.Can D (CountableIn D X) (unionGame D X A) .first ↔ A ∈ quasi D X) ∧
      (Weak.Can D (CountableIn D X) (unionGame D X A) .second ↔
        CountableIn D X \ A ∈ quasi D X) ∧
      (A ∈ quasi D X ↔ OnClub W X A) ∧
      (CountableIn D X \ A ∈ quasi D X ↔ OnClub W X (CountableIn W X \ A)) ∧
      (Companion.Wins W (CountableIn W X) (unionGame W X A) .first ↔ OnClub W X A) ∧
      (Companion.Wins W (CountableIn W X) (unionGame W X A) .second ↔
        OnClub W X (CountableIn W X \ A))

theorem shared (r : Joint Ω D K W) : Shared D W := by
  intro X hx
  have eq := r.subsets X hx
  refine ⟨eq,?_⟩
  intro A ha
  obtain ⟨old,sub⟩ := mem_powers.mp ha
  have hc := countable_in r.zf hx
  have ne : (CountableIn D X).Nonempty := ⟨_,empty_small r.zf⟩
  have p := union_payoff r.zf hx old
  have e : unionGame W X A = unionGame D X A := by
    unfold unionGame
    rw [eq,streams r hc]
  refine ⟨p,union_payoff r.zfc.1 (r.inner.sub hx) (r.inner.sub old),e,?_⟩
  rw [eq,e]
  have compl : CountableIn D X \ A ∈ powers D (CountableIn D X) :=
    mem_powers.mpr ⟨r.zf.difference hc old,fun _ h => (mem_sdiff.mp h).1⟩
  have high := Companion.abundant r.zfc.1 r.exteriorLarge
    (Berkeley.One.interpretation W r.zfc r.countable r.exteriorLarge).1
  have club := TA.Exterior.same_filter r.zf r.dc r.ta r.zfc r.countable high r.inner.sub
    r.plays hx ha
  have anti := TA.Exterior.same_filter r.zf r.dc r.ta r.zfc r.countable high r.inner.sub
    r.plays hx compl
  have first : Weak.Can D (CountableIn D X) (unionGame D X A) .first → A ∈ quasi D X := by
    rintro ⟨w,h⟩
    exact Prepare.large r.zf hx ha (union_win r.zf r.dc hx sub h)
  have second : Weak.Can D (CountableIn D X) (unionGame D X A) .second →
      CountableIn D X \ A ∈ quasi D X := by
    rintro ⟨w,h⟩
    apply Prepare.large r.zf hx compl
    apply (union_win r.zf r.dc hx sub h).refine_of
    exact fun _ _ _ _ hh _ no => mem_sdiff.mpr ⟨trace_small r.zf hx hh,no⟩
  have either := r.ta _ hc ne _ p
  have excludes := (quasi_ultra r.zf r.dc r.ta hx).measure.excludes (A := A)
  have one := (Unified.sequenceGames r).2.1 _ hc ne _ p
  have yes := Iff.intro first (fun h => either.resolve_right (fun t => excludes h (second t)))
  have no := Iff.intro second (fun h => either.resolve_left (fun t => excludes (first t) h))
  refine ⟨yes,no,club,anti,⟨?_,fun h => one _ (yes.mpr (club.mpr h))⟩,
    ⟨?_,fun h => one _ (no.mpr (anti.mpr h))⟩⟩
  · intro h
    exact club.mp (first (either.resolve_right (fun t =>
      Companion.exclusive r.zfc.1 (r.inner.sub hc) h (one _ t))))
  · intro h
    exact anti.mp (second (either.resolve_left (fun t =>
      Companion.exclusive r.zfc.1 (r.inner.sub hc) (one _ t) h)))

/-- The graph is formed over W's countable subsets of the algebra.
The least hit is the least ordinal lying in every member of s ∩ U. -/
def graph (W I C U : Z) :=
  filterPairs (prod (CountableIn W C) I) (TA.Least I U)

def minimum (W I C U s : Z) := Boundary.ev (graph W I C U) s

def ClubOrder (W I C U V : Z) :=
  ∃ T, ClosedUnbounded W C T ∧ ∀ s ∈ T, minimum W I C U s ∈ minimum W I C V s

def Minima (D W I C : Z) : Prop :=
  ∀ U, U ∈ W ∧ Ultra W I C U →
    graph W I C U = minimumGraph D I U ∧ graph W I C U ∈ D ∧ graph W I C U ∈ W ∧
    IsFunc (CountableIn W C) I (graph W I C U) ∧
    ∀ s ∈ CountableIn W C, I.sep (TA.Hits U s) ∈ D ∧ I.sep (TA.Hits U s) ∈ W ∧
      I.sep (TA.Hits U s) ∈ U ∧ TA.Least I U s (minimum W I C U s)

theorem minima (r : Joint Ω D K W) (hi : I ∈ D) (o : I.IsOrdinal)
    (a : TA.Exterior.Agreement D W I C) : Minima D W I C := by
  intro U hu
  have u := (a.family U).mp hu
  have eq : CountableIn W C = traces D I := a.shared.trans (congrArg (CountableIn D) a.alphabet)
  have same : graph W I C U = minimumGraph D I U := by
    unfold graph
    rw [eq]
    rfl
  have inside : graph W I C U ∈ D := same.symm ▸ minimum_internal r.zf hi u.internal
  have fn : IsFunc (CountableIn W C) I (graph W I C U) := by
    rw [eq,same]
    exact minimum_fn r.zf o u
  refine ⟨same,inside,r.inner.sub inside,fn,?_⟩
  intro s hs
  have t : s ∈ traces D I := eq ▸ hs
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      TA.Hits (v (some 0)) (v (some 1)) (v none)) := by
    unfold TA.Hits
    firstOrder
  have old : I.sep (TA.Hits U s) ∈ D :=
    p.sep r.zf hi ![U,s] (by intro j; fin_cases j; exact u.internal; exact (countable_parts t).1)
  obtain ⟨B,hb,sub⟩ := u.common r.zf t
  exact ⟨old,r.inner.sub old,u.upward _ hb _ (mem_powers.mpr ⟨old,sep_subset⟩)
    (fun _ h => mem_sep.mpr ⟨(u.parts hb).2 h,fun A k l => sub A k l h⟩),
    (pair_filterPairs.mp (Boundary.entry fn hs)).2⟩

/-- Every comparison is an old union-game test, with exactly the same
strict comparison set on the exterior side. -/
def Tests (D W I C : Z) : Prop :=
  ∀ U V, U ∈ W ∧ Ultra W I C U → V ∈ W ∧ Ultra W I C V →
    comparisonSet D I U V ∈ powers D (CountableIn D C) ∧
    comparisonSet D I U V = (CountableIn W C).sep
      (fun s => minimum W I C U s ∈ minimum W I C V s) ∧
    (Ketonen D I U V ↔ comparisonSet D I U V ∈ quasi D C) ∧
    (Ketonen D I U V ↔ ClubOrder W I C U V)

theorem tests (r : Joint Ω D K W) (hi : I ∈ D) (o : I.IsOrdinal)
    (a : TA.Exterior.Agreement D W I C) : Tests D W I C := by
  intro U V hu hv
  have u := (a.family U).mp hu
  have v := (a.family V).mp hv
  have eq : CountableIn W C = traces D I := a.shared.trans (congrArg (CountableIn D) a.alphabet)
  have mins := minima r hi o a
  have lt : ∀ s ∈ CountableIn W C,
      earlier I U V s ↔ minimum W I C U s ∈ minimum W I C V s := by
    intro s hs
    exact earlier_iff o ((mins U hu).2.2.2.2 s hs).2.2.2 ((mins V hv).2.2.2.2 s hs).2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · rw [a.alphabet]
    exact mem_powers.mpr ⟨comparison_internal r.zf hi u.internal v.internal,sep_subset⟩
  · unfold comparisonSet
    rw [← eq]
    ext s
    rw [mem_sep,mem_sep]
    exact and_congr_right (lt s)
  · rw [a.alphabet]
    exact ketonen_iff r.zf r.dc r.ta hi o u v
  · rw [a.order U V u v]
    constructor
    · rintro ⟨T,t,b⟩
      exact ⟨T,t,fun s h => (lt s (t.domain h)).mp (mem_sep.mp (b h)).2⟩
    · rintro ⟨T,t,b⟩
      exact ⟨T,t,fun {s} h => mem_sep.mpr ⟨t.domain h,(lt s (t.domain h)).mpr (b s h)⟩⟩

/-- One and the same relation R is present in both models. Pairs are
oriented as in the internal descent graph (larger, smaller). -/
def Order (D W I C : Z) : Prop :=
  C = powers D I ∧ C ∈ D ∧ C ∈ W ∧ CountableIn W C = CountableIn D C ∧
  (∀ U, (U ∈ W ∧ Ultra W I C U) ↔ IsMeasure D I U) ∧
  measures D I ∈ D ∧ measures D I ∈ W ∧
  (∀ U, U ∈ measures D I ↔ U ∈ W ∧ Ultra W I C U) ∧
  Minima D W I C ∧ Tests D W I C ∧
  WellOrdered (fun U => U ∈ W ∧ Ultra W I C U) (ClubOrder W I C) ∧
  ∃ R ∈ D, R ∈ W ∧ R ⊆ prod (measures D I) (measures D I) ∧
    (∀ U V, pair V U ∈ R ↔ IsMeasure D I U ∧ IsMeasure D I V ∧ Ketonen D I U V) ∧
    ∀ U V, pair V U ∈ R ↔
      (U ∈ W ∧ Ultra W I C U) ∧ (V ∈ W ∧ Ultra W I C V) ∧ ClubOrder W I C U V

theorem wellorder (r : Joint Ω D K W) (δ : Ord) (hδ : δ.toZFSet ∈ W) :
    Order D W δ.toZFSet (Foundations.Berkeley.sets W δ.toZFSet) := by
  have a := r.tests δ hδ
  rw [← r.identity] at a
  have hi := r.inner.ordinals δ hδ
  have o := isOrdinal_toZFSet δ
  have hc : Foundations.Berkeley.sets W δ.toZFSet ∈ D := by
    rw [a.alphabet]
    exact r.zf.power _ hi
  have hm := measures_internal r.zf hi
  have t := tests r hi o a
  refine ⟨a.alphabet,hc,r.inner.sub hc,a.shared,a.family,hm,r.inner.sub hm,
    fun U => measures_iff.trans (a.family U).symm,minima r hi o a,t,?_,?_⟩
  · exact (ketonen_order r.zf r.dc r.ta hi o).restrict (fun U => (a.family U).mp)
      (fun U V u v => (t U V u v).2.2.2.symm)
  · obtain ⟨R,hr,sub,p⟩ := internal_order r.zf r.dc r.ta hi o
    refine ⟨R,hr,r.inner.sub hr,sub,p,?_⟩
    intro U V
    rw [p,← a.family U,← a.family V]
    exact and_congr_right fun u => and_congr_right fun v => (t U V u v).2.2.2

def Scope (D W : Z) : Prop :=
  Shared D W ∧ ∀ δ : Ord, δ.toZFSet ∈ W →
    Order D W δ.toZFSet (Foundations.Berkeley.sets W δ.toZFSet)

theorem on_pair (r : Joint Ω D K W) : Scope D W := ⟨shared r,wellorder r⟩

end
end UniversalDet.Expanded.Canonical
