import UniversalDet.CompanionAgreement

/-!
# The two club tests with local predicates computed in D

The club and stationary quantifiers refer to W. Each individual
countable trace, its finite-history strategy and its continuous graph
agree with D. The global strategy or global continuous map is in W.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {D W X Y A B : Z} {N : Z → Expanded} {L : Language}

def ClubTest (W X : Z) (q : Prop) (P : Z → Prop) :=
  (q ↔ ClubMany W X P) ∧ (q ↔ Often W X P)

theorem ClubTest.congr {q : Prop} {P R : Z → Prop} (h : ClubTest W X q P)
    (e : ∀ a ∈ CountableIn W X, P a ↔ R a) : ClubTest W X q R := by
  constructor
  · apply h.1.trans
    constructor
    · rintro ⟨C,c,f⟩
      exact ⟨C,c,fun _ k => (e _ (c.domain k)).mp (f _ k)⟩
    rintro ⟨C,c,f⟩
    exact ⟨C,c,fun _ k => (e _ (c.domain k)).mpr (f _ k)⟩
  apply h.2.trans
  constructor
  · intro g C c
    obtain ⟨a,k,t⟩ := g C c
    exact ⟨a,k,(e _ (c.domain k)).mp t⟩
  intro g C c
  obtain ⟨a,k,t⟩ := g C c
  exact ⟨a,k,(e _ (c.domain k)).mpr t⟩

theorem winning_test (m : ModelsZFC W) (cnt : (W : Set Z).Countable) (high : Abundant W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (games : AllGroundGames D W)
    (hx : X ∈ D) (nx : X.Nonempty) (ha : IsPayoff D X A) (i : Seat) :
    ClubTest W X (Wins W X A i) (Local D A i) := by
  apply ClubTest.congr (P := Local W A i)
  · exact subalphabet m cnt high (sub hx) (games X hx nx A ha) i
  exact fun _ h => subalphabet_agrees m.1 cnt high.towers d sub old hx h i

theorem continuous_test (m : ModelsZFC W) (cnt : (W : Set Z).Countable) (high : Abundant W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (games : AllGroundGames D W)
    (hx : X ∈ D) (nx : X.Nonempty) (hy : Y ∈ D) (ny : Y.Nonempty) (ha : A ∈ D) (hb : B ∈ D) :
    ClubTest W (X ∪ Y) (Wadge W X Y A B) (TraceWadge D X Y A B) := by
  apply ClubTest.congr (P := TraceWadge W X Y A B)
  · exact reduction_test m cnt high d sub old games hx nx hy ny ha hb
  exact fun _ h => trace_agrees m.1 cnt high.towers d sub old hx hy h

structure Tests (D W : Z) : Prop where
  winning : ∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff D X A → ∀ i,
    ClubTest W X (Wins W X A i) (Local D A i)
  continuous : ∀ X ∈ D, X.Nonempty → ∀ Y ∈ D, Y.Nonempty → ∀ A ∈ D, ∀ B ∈ D,
    ClubTest W (X ∪ Y) (Wadge W X Y A B) (TraceWadge D X Y A B)

theorem tests (m : ModelsZFC W) (cnt : (W : Set Z).Countable) (high : Abundant W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (games : AllGroundGames D W) :
    Tests D W :=
  ⟨fun _ hx nx _ ha => winning_test m cnt high d sub old games hx nx ha,
    fun _ hx nx _ hy ny _ ha _ hb => continuous_test m cnt high d sub old games hx nx hy ny ha hb⟩

theorem external_tests (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (large : UnboundedExtendibles W) (s : Source W D) (neeman : NeemanAtExtendibles) :
    Tests D W := by
  have g := external_games m cnt large s neeman
  obtain ⟨⟨_,_,rfl,b⟩,_⟩ := s
  exact tests m cnt (abundant m.1 large b) b.canonical.zf b.canonical.describes.sub
    (inner_old b.canonical.toInner) g

theorem tests_high (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (b : Canonical W N L) (p : PaperHigh W N L) (neeman : Disjunctions W)
    (high : Abundant W) : Tests (N W).carrier W :=
  tests m cnt high b.zf b.describes.sub (inner_old b.toInner) (external_high m cnt b p neeman)

end
end UniversalDet.Companion
