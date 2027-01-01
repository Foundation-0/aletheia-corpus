import UniversalDet.SearchClub

/-! Construction of a schedule for every finite stem by recursion on its length. -/
namespace UniversalDet.Search.Code
noncomputable section
variable {M C Ω : Z} {c : Parameters} {w : Ground M c}

def Step (M P D C G ω q x r t p y : Z) :=
  ∃ a ∈ M, (∀ z ∈ a, z ∈ P) ∧
    (∀ z ∈ P, z ∈ a ↔ CanExtend ω D C q x r t p z) ∧ ZFSet.pair a y ∈ G

theorem step_iff (m : ModelsZF M) {P q : Z} (hp : P ∈ M) (hd : c 0 ∈ M)
    (hc : C ∈ M) (hq : q ∈ M) (x r t p : El (c 0)) (G y : Z) :
    Step M P (c 0) C G omegaZ q x.val r.val t.val p.val y ↔
      ZFSet.pair (candidates P (c 0) C q x.val r.val t.val p.val) y ∈ G := by
  constructor
  · rintro ⟨a,_,hs,h,hg⟩
    have eq : a = candidates P (c 0) C q x.val r.val t.val p.val := by
      ext z
      rw [candidates,ZFSet.mem_sep]
      exact ⟨fun hz => ⟨hs _ hz,(h z (hs _ hz)).mp hz⟩,fun hh => (h _ hh.1).mpr hh.2⟩
    exact eq ▸ hg
  · intro hg
    refine ⟨_,candidates_in m hp hd hc hq x r t p,fun _ hz => ZFSet.sep_subset hz,?_,hg⟩
    intro z hz
    rw [candidates,ZFSet.mem_sep,and_iff_right hz]

structure Setup (w : Ground M c) (C Ω : Z) where
  full : FullDomains M c
  club : ClubIn M (c 0) C
  f : Decoder Ω (c 0)
  hf : InternalDecoder M f
  select : Selection M (c 11)
  init : Play (El (c 0))
  inside : old M init
  ok : Set.range init ∈ pool (c 0) C

theorem setup_exists (w : Ground M c) (full : FullDomains M c)
    (ac : ChoiceIn M) (club : ClubIn M (c 0) C) (f : Decoder Ω (c 0))
    (hf : InternalDecoder M f) : ∃ a : Setup w C Ω, a.f = f := by
  obtain ⟨b,hb,ne⟩ := club.inhabited
  obtain ⟨p,hp,eq⟩ := club.count b hb ne
  obtain ⟨sel⟩ := selection_exists w.model ac (w.inside 11)
  have h : Set.range p ∈ pool (c 0) C := by
    change filterZ (Set.range p) ∈ C
    rw [eq]
    exact hb
  exact ⟨⟨full,club,f,hf,sel,p,hp,h⟩,rfl⟩

namespace Setup
variable (a : Setup w C Ω)

abbrev State (_a : Setup w C Ω) :=
  {q : Play (El (c 0)) // old M q ∧ Set.range q ∈ pool (c 0) C}

def next (q : a.State) (b : El (c 1) × El Ω) (y : Z) :=
  Step M (c 11) (c 0) C a.select.graph omegaZ (playZ q.val) b.1.val
    (a.f b.2).1.val (a.f b.2).2.1.val (a.f b.2).2.2.val y

def grows (q : a.State) (b : El (c 1) × El Ω) (y : a.State) :=
  let L := Set.range y.val
  (tbl w).code b.1 ∈ L ∧ (a.f b.2).1 ∈ L ∧ (a.f b.2).2.1 ∈ L ∧
    (a.f b.2).2.2 ∈ L ∧ Set.range q.val ⊆ L

theorem step (q : a.State) (b : El (c 1) × El Ω) :
    ∃ y : a.State, a.grows q b y ∧ ∀ z, a.next q b z ↔ playZ y.val = z := by
  let x := (tbl w).code b.1
  let r := (a.f b.2).1
  let t := (a.f b.2).2.1
  let p := (a.f b.2).2.2
  let S := candidates (c 11) (c 0) C (playZ q.val) x.val r.val t.val p.val
  have sub : S ⊆ c 11 := ZFSet.sep_subset
  have mem : S ∈ M :=
    candidates_in w.model (w.inside 11) (w.inside 0) a.club.member q.property.1 x r t p
  obtain ⟨z,hz,hcan⟩ := can_extend a.club _ q.property.2 x r t p
  obtain ⟨y,hy,hyG,hu⟩ := a.select.picks S mem sub
    ⟨_,ZFSet.mem_sep.mpr ⟨a.full.sequences z hz,hcan⟩⟩
  obtain ⟨d,rfl⟩ := playZ_of_shape w.orders (sub hy)
  obtain ⟨hc,grows⟩ := (can_extend_iff a.club q.val d x r t p).mp (ZFSet.mem_sep.mp hy).2
  refine ⟨⟨d,w.model.trans _ (w.inside 11) (sub hy),hc⟩,grows,fun u => ?_⟩
  have hn : a.next q b u ↔ ZFSet.pair S u ∈ a.select.graph :=
    step_iff w.model (w.inside 11) (w.inside 0) a.club.member q.property.1 x r t p _ _
  exact hn.trans ⟨fun h => (hu u h).symm,fun eq => eq ▸ hyG⟩

def rev : Stems (c 1) Ω → a.State
  | [] => ⟨a.init,a.inside,a.ok⟩
  | b :: l => (a.step (rev l) b).choose

def state (l : Stems (c 1) Ω) : a.State := a.rev l.reverse
def schedule (l : Stems (c 1) Ω) := (a.state l).val

theorem start : a.schedule [] = a.init := rfl

theorem at_step (l : Stems (c 1) Ω) (b : El (c 1) × El Ω) :
    a.grows (a.state l) b (a.state (l ++ [b])) ∧
    ∀ z, a.next (a.state l) b z ↔ playZ (a.schedule (l ++ [b])) = z := by
  unfold schedule state
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append,rev]
  exact (a.step _ _).choose_spec

theorem enum_inside (l : Stems (c 1) Ω) : playZ (a.schedule l) ∈ c 11 :=
  a.full.sequences _ (a.state l).property.1

theorem enum_member (l : Stems (c 1) Ω) : Set.range (a.schedule l) ∈ pool (c 0) C :=
  (a.state l).property.2

theorem enum_monotone (l : Stems (c 1) Ω) (b : El (c 1) × El Ω) :
    Set.range (a.schedule l) ⊆ Set.range (a.schedule (l ++ [b])) :=
  (a.at_step l b).1.2.2.2.2

end Setup
end
end UniversalDet.Search.Code
