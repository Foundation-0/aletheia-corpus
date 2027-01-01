import Category.Book
namespace UniversalDet.Stronger.Category
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Classical
variable {D F G p q i j k n c x y z A B : Z}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev NatPlay := Play (Letter omegaZ)
abbrev Policy := Strategy (Letter omegaZ)
def lengthOf (p : Z) := omegaZ.sep fun i => ∃ t ∈ omegaZ, pair i t ∈ p

theorem length_history (a : NatPlay) (l : ℕ) : lengthOf (posZ (prefixAt a l)) = natZ l := by
  ext i
  constructor
  · intro h
    obtain ⟨_,_,_,t⟩ := mem_sep.mp h
    obtain ⟨j,k,e⟩ := (Match.history_mem _ _ _).mp t
    rw [(pair_inj.mp e).1]
    exact natZ_lt.mpr k
  intro h
  obtain ⟨j,k,rfl⟩ := natZ_cases h
  exact mem_sep.mpr ⟨natZ_in_omega _,_,(a j).property,(Match.history_mem _ _ _).mpr ⟨_,k,rfl⟩⟩

def history (D i : Z) := graphOn (hd D i) (digit D (tl D i))

theorem history_fn (m : ModelsZF D) : Fn D (history D) := by
  apply Tm.graphOn' m (hd_fn m)
  exact (hd_fn m).use (walk_tm m (tl_fn m) ((tl_fn m).lift some) (Tm.var none))

theorem history_all (m : ModelsZF D) (a : NatPlay) (l : ℕ) :
    ∃ i ∈ omegaZ, history D i = posZ (prefixAt a l) := by
  obtain ⟨c,hc,h⟩ := encode m l (fun i => (a i).val) (fun i => (a i).property)
  have b := natZ_in_omega l
  refine ⟨_,num_mem m b hc,?_⟩
  rw [history,hd_num m b hc,tl_num m b hc]
  ext z
  rw [mem_graphOn,Match.history_mem]
  constructor
  · rintro ⟨i,k,rfl⟩
    obtain ⟨j,t,rfl⟩ := natZ_cases k
    exact ⟨_,t,by rw [h j t]⟩
  rintro ⟨i,k,rfl⟩
  exact ⟨_,natZ_lt.mpr k,by rw [h i k]⟩

def reply (S p c : Z) :=
  let r := ev S (insert (pair (lengthOf p) c) p)
  if r ∈ omegaZ then r else natZ 0

theorem reply_mem (S p c : Z) : reply S p c ∈ omegaZ := by
  unfold reply
  dsimp only
  split
  · assumption
  exact natZ_in_omega _

theorem reply_eq (s : Policy) (a : NatPlay) (l : ℕ) :
    reply (strategyZ s) (posZ (prefixAt a l)) (a l).val = (s (prefixAt a (l+1))).val := by
  have e : insert (pair (natZ l) (a l).val) (posZ (prefixAt a l)) =
      posZ (prefixAt a (l+1)) := by
    ext z
    rw [mem_insert_iff,Match.history_mem,Match.history_mem]
    constructor
    · rintro (rfl|⟨i,k,rfl⟩)
      · exact ⟨_,Nat.lt_succ_self _,rfl⟩
      exact ⟨_,Nat.lt_succ_of_lt k,rfl⟩
    rintro ⟨i,k,rfl⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with rfl|r
    · exact .inl rfl
    exact .inr ⟨_,r,rfl⟩
  have t := ev_eq (Companion.strategy_unique s) ((strategyZ_at s (prefixAt a (l+1)) _).mpr rfl)
  simp only [reply,length_history,e,t,Subtype.property,ite_true]

def Says (D c x y i : Z) :=
  (i ∈ sample D c ↔ i ∈ x) ∧ (i ∈ other D c ↔ i ∈ y)

def Good (D S p x y c : Z) :=
  lengthOf p ∈ width D c ∧
  (∀ i ∈ width D c, Says D c x y i) ∧
  ∀ i ∈ width D (reply S p c), i ∉ width D c → Says D (reply S p c) x y i

def Available (D S p x y : Z) := ∃ c ∈ omegaZ, Good D S p x y c

def move (D S x y p : Z) := least (omegaZ.sep (Good D S p x y))

def counter (D S x y : Z) : Policy :=
  fun l => ⟨move D S x y (posZ l),least_nat sep_subset⟩

variable {α : Type} [Fintype α] {a b r u : (α → Z) → Z}

theorem length_fn (m : ModelsZF D) : Fn D lengthOf := by
  have w := m.omega_mem
  unfold lengthOf
  model

theorem reply_tm (m : ModelsZF D) (hs : F ∈ D) (p : Tm D a) (c : Tm D b) :
    Tm D (fun v => reply F (a v) (b v)) := by
  have t := Tm.app m (Tm.const hs) (Tm.adjoin m (Tm.ordered m ((length_fn m).use p) c) p)
  exact Tm.branch (t.mem (Tm.const m.omega_mem)) t (Tm.const (natZ_mem m 0))

omit [Fintype α] in
theorem says_rel (m : ModelsZF D) (c : Tm D a) (x : Tm D b) (y : Tm D r) (i : Tm D u) :
    Boundary.Rel D (fun v => Says D (a v) (b v) (r v) (u v)) :=
  ((i.mem ((sample_fn m).use c)).iff (i.mem x)).conj
    ((i.mem ((other_fn m).use c)).iff (i.mem y))

theorem good_rel (m : ModelsZF D) (hs : F ∈ D) (p : Tm D a) (x : Tm D b) (y : Tm D r)
    (c : Tm D u) : Boundary.Rel D (fun v => Good D F (a v) (b v) (r v) (u v)) := by
  have w := (hd_fn m).use c
  have t := reply_tm m hs p c
  unfold Good
  apply Boundary.Rel.conj
  · exact ((length_fn m).use p).mem w
  apply Boundary.Rel.conj
  · apply Boundary.Rel.ball m w
    exact says_rel m (c.lift some) (x.lift some) (y.lift some) (Tm.var none)
  apply Boundary.Rel.ball m ((hd_fn m).use t)
  exact ((Tm.var none).mem (w.lift some)).neg.imp
    (says_rel m (t.lift some) (x.lift some) (y.lift some) (Tm.var none))

theorem counter_mem (m : ModelsZF D) (hs : F ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    strategyZ (counter D F x y) ∈ D := by
  rw [ChoiceGame.graph_of m _ (move D F x y) (fun _ => rfl)]
  apply graph_mem m (Companion.positions_in m m.omega_mem)
  apply (least_fn m).use
  apply Tm.sep m (Tm.const m.omega_mem)
  exact good_rel m hs (Tm.var (some ())) (Tm.const hx) (Tm.const hy) (Tm.var none)

theorem available_rel (m : ModelsZF D) (hs : F ∈ D) (p : Tm D a) (x : Tm D b) (y : Tm D r) :
    Boundary.Rel D (fun v => Available D F (a v) (b v) (r v)) := by
  apply Boundary.Rel.bex m (Tm.const m.omega_mem)
  exact good_rel m hs (p.lift some) (x.lift some) (y.lift some) (Tm.var none)

end
end UniversalDet.Stronger.Category
