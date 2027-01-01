import UniversalDet.SearchListing
import UniversalDet.IterationRank

/-! Internal winning region for a reachability game on a set of
vertices B, with edges R, vertices O owned by the player seeking
to reach T. A certificate may be partial and need not be functional.
The least ordinal available at each certified vertex is unique. -/
namespace UniversalDet.Foundations.Arena
noncomputable section
open ZFSet Search.Code.Listing
variable {M B R O T F x y a b : Z}

def Lower (a F y : Z) := ∃ b ∈ a, pair y b ∈ F

def Step (B R O T x a F : Z) :=
  x ∈ T ∨ ((x ∈ O → ∃ y ∈ B, pair x y ∈ R ∧ Lower a F y) ∧
    (x ∉ O → ∀ y ∈ B, pair x y ∈ R → Lower a F y))

def Valid (M B R O T F : Z) :=
  ∀ x ∈ B, ∀ a ∈ M, pair x a ∈ F → OrdinalTest a ∧ Step B R O T x a F

def Mark (M B R O T x a : Z) :=
  ∃ F ∈ M, Valid M B R O T F ∧ pair x a ∈ F

def Minimal (M B R O T x a : Z) :=
  Mark M B R O T x a ∧ ∀ b ∈ a, ¬ Mark M B R O T x b

def region (M B R O T : Z) := B.sep fun x => ∃ a ∈ M, Mark M B R O T x a

theorem region_mem (m : ModelsZF M) (hb : B ∈ M) (hr : R ∈ M) (ho : O ∈ M) (ht : T ∈ M) :
    region M B R O T ∈ M := by
  have c : Expressible (fun D (v : Option (Fin 4) → Z) =>
    ∃ a ∈ D, Mark D (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none) a) := by
    unfold Mark Valid OrdinalTest Step Lower
    firstOrder
  exact c.sep m hb ![B,R,O,T] (by intro i; fin_cases i; exact hb; exact hr; exact ho; exact ht)

theorem Mark.ordinal (h : Mark M B R O T x a) (hx : x ∈ B) (ha : a ∈ M) :
    a.IsOrdinal := by
  obtain ⟨_,_,v,e⟩ := h
  exact ordinal_iff.mp (v x hx a ha e).1

theorem compare (ha : a.IsOrdinal) (hb : b.IsOrdinal) : a ∈ b ∨ a = b ∨ b ∈ a := by
  rw [← ha.toZFSet_rank_eq,← hb.toZFSet_rank_eq,
    Ordinal.toZFSet_mem_toZFSet_iff,Ordinal.toZFSet_injective.eq_iff,
    Ordinal.toZFSet_mem_toZFSet_iff]
  exact lt_trichotomy _ _

theorem Minimal.le (f : Minimal M B R O T x a) (hx : x ∈ B) (ha : a ∈ M)
    (hb : b ∈ M) (k : Mark M B R O T x b) : a ∈ b ∨ a = b :=
  or_iff_not_imp_right.mpr fun ne =>
    (compare (f.1.ordinal hx ha) (k.ordinal hx hb)).resolve_right
      (fun h => f.2 b (h.resolve_left ne) k)

theorem minimum (m : ModelsZF M) (hx : x ∈ region M B R O T) :
    ∃! a, a ∈ M ∧ Minimal M B R O T x a := by
  obtain ⟨k,a,ha,h⟩ := mem_sep.mp hx
  obtain ⟨b,⟨hb,t⟩,least⟩ := ZFSet.mem_wf.has_min
    {b | b ∈ M ∧ Mark M B R O T x b} ⟨a,ha,h⟩
  have u : Minimal M B R O T x b :=
    ⟨t,fun z hz r => least z ⟨m.trans _ hb hz,r⟩ hz⟩
  exact ⟨b,⟨hb,u⟩,fun _ q => (q.2.le k q.1 hb t).resolve_left (fun r => u.2 _ r q.2.1)⟩

set_option maxHeartbeats 1000000 in
theorem graph_code : Expressible (fun D (v : Option (Option (Fin 4)) → Z) =>
    ∃ a ∈ D, Minimal D (v (some (some 0))) (v (some (some 1))) (v (some (some 2)))
      (v (some (some 3))) (v (some none)) a ∧ v none = pair (v (some none)) a) := by
  unfold Minimal Mark Valid OrdinalTest Step Lower
  firstOrder

theorem graph (m : ModelsZF M) (hb : B ∈ M) (hr : R ∈ M) (ho : O ∈ M) (ht : T ∈ M) :
    ∃ F ∈ M, ∀ x a, pair x a ∈ F ↔ x ∈ B ∧ a ∈ M ∧ Minimal M B R O T x a := by
  have hw := region_mem m hb hr ho ht
  let v := ![B,R,O,T]
  have hv : InModel M v := by intro i; fin_cases i; exact hb; exact hr; exact ho; exact ht
  obtain ⟨F,hF,eq⟩ := graph_code.repl m hw v hv (by
    intro p hp
    obtain ⟨a,⟨ha,t⟩,u⟩ := minimum m hp
    refine ⟨_,⟨m.ordered (m.trans _ hw hp) ha,a,ha,t,rfl⟩,?_⟩
    rintro z ⟨_,b,hb',k,e⟩
    exact e.trans (pair_inj.mpr ⟨rfl,u b ⟨hb',k⟩⟩))
  refine ⟨F,hF,?_⟩
  intro x a
  rw [eq]
  constructor
  · rintro ⟨_,y,hy,b,hb',k,e⟩
    change pair x a = pair y b at e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨sep_subset hy,hb',k⟩
  · rintro ⟨hx,ha,h⟩
    exact ⟨m.ordered (m.trans _ hb hx) ha,x,mem_sep.mpr ⟨hx,a,ha,h.1⟩,a,ha,h,rfl⟩

end
end UniversalDet.Foundations.Arena
