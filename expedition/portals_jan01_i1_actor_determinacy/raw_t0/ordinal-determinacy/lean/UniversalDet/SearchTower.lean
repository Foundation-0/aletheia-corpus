import UniversalDet.SearchSource
import UniversalDet.ForcingZFC

/-!
# Ground definitions and elementary transport for the stationary tower

To get the ground formula for the image of each element one needs only
an ordinary name for the restriction of the ultrapower to a ground set.
Relativization of pure elementarity yields the expanded elementary map.
-/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet Iteration
local notation "P₂" => ZFSet.pair
variable {M Y P R t n g x y : Z} {N : Z → Expanded} {L : Language} {i : Image M}

theorem expanded_map (m : Describes L M (N M))
    (h : Describes L i.target (N i.target)) :
    ExpandedMap (N M) (N i.target) i.map := by
  constructor
  · intro a ha
    have hm := m.sub ha
    have k := i.elem.2 1 L.inside (fun _ => a) (fun _ => hm)
    exact (h.inside _ (i.elem.maps hm)).mp (k.mp ((m.inside _ hm).mpr ha))
  · intro n f v hv
    have vm : InModel M v := fun k => m.sub (hv k)
    have vk : InModel i.target (i.map ∘ v) := fun k => i.elem.maps (vm k)
    exact (Language.holds_restrict m f v vm).symm.trans
      ((i.elem.2 n (L.restrict f) v vm).trans (Language.holds_restrict h f _ vk))

def ImageTest (M P R t n x y : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, Forcing.Trace Collects M t x a ∧ Forcing.Trace Collects M t y b ∧
    Forcing.forces M P R t readForm ![n,a,b]

theorem image_test_code {α : Type} (p r t n x y : α) :
    Expressible (fun M v => ImageTest M (v p) (v r) (v t) (v n) (v x) (v y)) := by
  unfold ImageTest
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply Forcing.trace_code Forcing.collects_code
  apply Expressible.conj
  · apply Forcing.trace_code Forcing.collects_code
  have h := Forcing.forces_code readForm (some (some p)) (some (some r)) (some (some t))
    ![some (some n),some none,none]
  have eq (v : Option (Option α) → Z) :
      v ∘ ![some (some n),some none,none] = ![v (some (some n)),v (some none),v none] := by
    funext j; fin_cases j <;> rfl
  simp only [eq] at h
  exact h

theorem image_test_iff (m : ModelsZF M) (ht : t ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    ImageTest M P R t n x y ↔ Forcing.forces M P R t readForm ![n,check t x,check t y] :=
  read_iff m ht hx hy

theorem full_collapse_zf {δ : Ord} {H : Z} (m : ModelsZF M) (hd : δ.toZFSet ∈ M)
    (h : FullCollapse M δ H) : ModelsZF H := by
  obtain ⟨_,g,gen,_,ev⟩ := h
  rw [Small.extension_eq (Iteration.raw_valuation ev m.trans).universe_eq]
  exact (Collapse.levy_order m hd).zf
    (Collapse.reverse_generic (fun _ => Collapse.levy_mem) gen)

/-- A well-founded tower's ordinary properties at a fixed height.
The code n below is a name for a restriction in the *extension*,
not the fixed graph used by the tree construction. -/
structure TowerSystem (M : Z) (δ : Ord) where
  P : Z
  R : Z
  t : Z
  base : Forcing.Base M P R
  top : Forcing.IsTop P R t
  ImageIndex : Type 1
  images : ImageIndex → Image M
  filters : ImageIndex → Z
  gen : ∀ k, Forcing.Generic M P R (filters k)
  all : ∀ g, Forcing.Generic M P R g → ∃ k, filters k = g
  target : ∀ k, (images k).target ⊆ Forcing.extension M (filters k)
  name : ∀ Y ∈ M, Y.rank < δ → ∃ n ∈ M,
    ∀ k, val (filters k) n = graphOn Y (images k).map
  seed : ∀ U ∈ M, ZFSet.Nonempty U → U.rank < δ → ∀ A ∈ M, A ⊆ CountableIn M U →
    StationaryIn (clubs M U) A → ∃ k, imageSupport (images k).map U ∈ (images k).map A

namespace TowerSystem
variable {δ : Ord} (s : TowerSystem M δ)

theorem models (k : s.ImageIndex) : ModelsZF (Forcing.extension M (s.filters k)) :=
  s.base.zf (s.gen k)

theorem some_index (count : (M : Set Z).Countable) : Nonempty s.ImageIndex := by
  obtain ⟨g,h,_⟩ := s.base.through count s.top.1
  obtain ⟨k,_⟩ := s.all g h
  exact ⟨k⟩

theorem graph (hY : Y ∈ M) (small : Y.rank < δ) (k : s.ImageIndex) :
    graphOn Y (s.images k).map ∈ Forcing.extension M (s.filters k) := by
  obtain ⟨a,ha,h⟩ := s.name Y hY small
  exact (Forcing.eval_extension _ _ _).mpr ⟨a,ha,h k⟩

theorem formula (count : (M : Set Z).Countable) (hY : Y ∈ M) (small : Y.rank < δ) :
    Nonempty (ImageFormula M Y s.images) := by
  obtain ⟨a,ha,eq⟩ := s.name Y hY small
  let v := ![s.P,s.R,s.t,a]
  have ht := s.base.point s.top.1
  have hv : InModel M v := by
    intro j; fin_cases j; exact s.base.order.conditions; exact s.base.order.order; exact ht; exact ha
  obtain ⟨φ,hφ⟩ := image_test_code (α := Option (Option (Fin 4)))
    (some (some 0)) (some (some 1)) (some (some 2)) (some (some 3)) (some none) none
  refine ⟨4,v,hv,φ,?_⟩
  intro x hx y hy
  have m := s.base.model
  have hm := m.trans _ hY hx
  have hcheck : InModel M ![a,check s.t x,check s.t y] := by
    intro j
    fin_cases j
    · exact ha
    · exact Forcing.check_mem m ht hm
    · exact Forcing.check_mem m ht hy
  refine (hφ M m.trans (fun _ => False) _ ((hv.cons hm).cons hy)).trans ?_
  change ImageTest M s.P s.R s.t a x y ↔ _
  rw [image_test_iff m ht hm hy,s.base.semantics count s.top.1 _ _ hcheck]
  have apply (k : s.ImageIndex) :
      Holds (Forcing.extension M (s.filters k)) readForm
        (val (s.filters k) ∘ ![a,check s.t x,check s.t y]) ↔ (s.images k).map x = y := by
    have g := s.top.member (s.gen k)
    have h : val (s.filters k) ∘ ![a,check s.t x,check s.t y] =
        ![graphOn Y (s.images k).map,x,y] := by
      funext j
      fin_cases j
      · exact eq k
      · exact val_check g x
      · exact val_check g y
    rw [h]
    refine (Form.sat_link (s.models k).trans (fun _ => False)
      ![graphOn Y (s.images k).map,x,y] 1 2 0 (s.graph hY small k)).trans ?_
    exact pair_graphOn.trans ((and_iff_right hx).trans eq_comm)
  constructor
  · intro h k
    exact (apply k).mp (h _ (s.gen k) (s.top.member (s.gen k)))
  · intro h g gen _
    obtain ⟨k,rfl⟩ := s.all g gen
    exact (apply k).mpr (h k)

end TowerSystem
end
end UniversalDet.Search.Code.Small
