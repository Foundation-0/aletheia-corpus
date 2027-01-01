import UniversalDet.SearchGraph
import UniversalDet.SearchChain

/-! An internal relation whose chains describe two synchronized branches.
The guard is empty for an unconstrained input, and a singleton containing
the input graph for a fixed section. -/
namespace UniversalDet.Search.Code.Foundation
noncomputable section
open ZFSet Descriptive
local notation "P₂" => ZFSet.pair
variable {M J X Ω A B G S : Z}

def Space (A B : Z) := prod omegaZ (prod A B)
def mark (i x u v : Z) := P₂ i (P₂ (P₂ x u) (P₂ x v))

theorem mark_inj {i x u v j y p q : Z} :
    mark i x u v = mark j y p q ↔ i = j ∧ x = y ∧ u = p ∧ v = q := by
  simp only [mark,pair_inj]
  tauto

def Point (M X Ω J z i x u v : Z) :=
  IsFunc i X x ∧ IsFunc i Ω u ∧ IsFunc i Ω v ∧
    (∀ a ∈ J, ∀ p ∈ x, p ∈ a) ∧ ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M,
      b = P₂ x u ∧ c = P₂ x v ∧ d = P₂ b c ∧ z = P₂ i d

theorem point_eq {z i x u v : Z} (h : Point M X Ω J z i x u v) : z = mark i x u v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,e⟩ := h
  exact e

theorem mark_point (m : ModelsZF M) {i x u v : Z} (hx : x ∈ M) (hu : u ∈ M) (hv : v ∈ M)
    (fx : IsFunc i X x) (fu : IsFunc i Ω u) (fv : IsFunc i Ω v) (fix : ∀ a ∈ J, x ⊆ a) :
    Point M X Ω J (mark i x u v) i x u v :=
  ⟨fx,fu,fv,fun a ha _ hp => fix a ha hp,_,m.ordered hx hu,_,m.ordered hx hv,
    _,m.ordered (m.ordered hx hu) (m.ordered hx hv),rfl,rfl,rfl,rfl⟩

def Edge (M X Ω J z w : Z) :=
  ∃ i ∈ M, ∃ j ∈ M, ∃ x ∈ M, ∃ u ∈ M, ∃ v ∈ M, ∃ y ∈ M, ∃ p ∈ M, ∃ q ∈ M,
    Point M X Ω J z i x u v ∧ Point M X Ω J w j y p q ∧ Succ i j ∧
      (∀ t ∈ x, t ∈ y) ∧ (∀ t ∈ u, t ∈ p) ∧ (∀ t ∈ v, t ∈ q)

def Edges (M S X Ω J : Z) := (prod S S).sep
  (fun a => ∃ z ∈ S, ∃ w ∈ S, a = P₂ z w ∧ Edge M X Ω J z w)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem edges_in (m : ModelsZF M) (hs : S ∈ M) (hx : X ∈ M) (ho : Ω ∈ M) (hj : J ∈ M) :
    Edges M S X Ω J ∈ M := by
  have e : Expressible (fun V (v : Option (Fin 4) → Z) =>
      ∃ z ∈ v (some 0), ∃ w ∈ v (some 0), v none = P₂ z w ∧
      Edge V (v (some 1)) (v (some 2)) (v (some 3)) z w) := by
    unfold Edge Point Succ
    firstOrder
  exact e.sep m (m.product hs hs) ![S,X,Ω,J] (by
    intro i; fin_cases i; exact hs; exact hx; exact ho; exact hj)

theorem edges_iff (z w : El S) :
    P₂ z.val w.val ∈ Edges M S X Ω J ↔ Edge M X Ω J z.val w.val := by
  constructor
  · intro h
    obtain ⟨a,_,b,_,e,k⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact k
  · exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨z.property,w.property⟩,
      _,z.property,_,w.property,rfl,h⟩

def initial {D : Z} (x : Play (El D)) (n : ℕ) := posZ (prefixAt x n)

theorem initial_in (m : ModelsZF M) (hx : X ∈ M) (x : Play (El X)) (n : ℕ) :
    initial x n ∈ M := posZ_internal m hx _

theorem initial_func (x : Play (El X)) (n : ℕ) : IsFunc (natZ n) X (initial x n) := by
  simpa only [prefix_length,initial] using posZ_isFunc (prefixAt x n)

theorem initial_sub (x : Play (El X)) (n : ℕ) : initial x n ⊆ playZ x :=
  ((cut_play x n).mpr rfl).2

theorem initial_next (x : Play (El X)) (n : ℕ) : initial x n ⊆ initial x (n+1) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff _ _).mp hz
  have hl : i < (prefixAt x (n+1)).length := by rw [prefix_length] at hi ⊢; omega
  simpa only [initial,prefixAt,List.getElem_ofFn] using posZ_at (prefixAt x (n+1)) i hl

theorem initial_pair (x : Play (El X)) (u : Play (El Ω)) (n : ℕ) :
    nodeZ (prefixAt (fun i => (x i,u i)) n) = P₂ (initial x n) (initial u n) := by
  simp [nodeZ,initial,prefixAt,List.map_ofFn,Function.comp_def]

def ribbon (x : Play (El X)) (u v : Play (El Ω)) (n : ℕ) :=
  mark (natZ n) (initial x n) (initial u n) (initial v n)

theorem ribbon_in {T U : tree (El X × El Ω)} {x : Play (El X)} {u v : Play (El Ω)}
    (a : Branch T x u) (b : Branch U x v) (n : ℕ) :
    ribbon x u v n ∈ Space (treeZ T) (treeZ U) := by
  have e := (mem_treeZ T _).mpr (a n)
  have f := (mem_treeZ U _).mpr (b n)
  rw [initial_pair] at e f
  exact pair_mem_prod.mpr ⟨natZ_in_omega n,pair_mem_prod.mpr ⟨e,f⟩⟩

theorem ribbon_edge (m : ModelsZF M) (hx : X ∈ M) (ho : Ω ∈ M) (x : Play (El X))
    (u v : Play (El Ω)) (guard : ∀ a ∈ J, playZ x ⊆ a) (n : ℕ) :
    Edge M X Ω J (ribbon x u v n) (ribbon x u v (n+1)) := by
  have h (i : ℕ) : Point M X Ω J (ribbon x u v i) (natZ i)
      (initial x i) (initial u i) (initial v i) :=
    mark_point m (initial_in m hx x _) (initial_in m ho u _) (initial_in m ho v _)
      (initial_func _ _) (initial_func _ _) (initial_func _ _)
      (fun a ha _ hp => guard a ha (initial_sub _ _ hp))
  exact ⟨_,natZ_mem m n,_,natZ_mem m (n+1),
    _,initial_in m hx x _,_,initial_in m ho u _,_,initial_in m ho v _,
    _,initial_in m hx x _,_,initial_in m ho u _,_,initial_in m ho v _,h n,h (n+1),
    (succ_iff _ _).mpr rfl,fun _ z => initial_next x n z,fun _ z => initial_next u n z,
    fun _ z => initial_next v n z⟩

end
end UniversalDet.Search.Code.Foundation
