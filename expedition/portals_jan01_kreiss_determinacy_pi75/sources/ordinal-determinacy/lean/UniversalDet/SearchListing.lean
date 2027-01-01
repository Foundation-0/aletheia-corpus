import UniversalDet.SearchClub
import UniversalDet.TransitiveBound

/-!
# Well-ordering arbitrary sets inside the transitive ground

Consider all internal ordinal portions of one iteration of a choice
function, selecting from the unused elements. Consistency on overlaps
allows Replacement on the listed elements, without any pre-assigned
bound on the ordinal length.
-/
namespace UniversalDet.Search.Code.Listing
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M X G a b i j x y f g : Z}

def OrdinalTest (a : Z) :=
  ∀ i ∈ a, ∀ j ∈ i, j ∈ a ∧ ∀ k ∈ j, k ∈ i

theorem ordinal_iff : OrdinalTest a ↔ a.IsOrdinal :=
  ⟨fun h => ⟨fun i hi j hj => (h i hi j hj).1, fun {k j i} hk hj hi =>
    (h i hi j hj).2 k hk⟩,fun h _ hi _ hj => ⟨h.mem_trans hj hi,fun _ hk =>
      h.mem_trans' hk hj hi⟩⟩

def Unused (X i f A : Z) :=
  (∀ x ∈ A, x ∈ X) ∧ (∀ x ∈ X, x ∈ A ↔ ∀ j ∈ i, ¬ P₂ j x ∈ f)

theorem Unused.change {A : Z} (h : Unused X i f A)
    (e : ∀ j ∈ i, ∀ x ∈ X, P₂ j x ∈ f ↔ P₂ j x ∈ g) :
    Unused X i g A := by
  refine ⟨h.1,fun z hz => (h.2 z hz).trans ?_⟩
  exact forall_congr' (fun j => forall_congr' (fun hj => not_congr (e j hj z hz)))

theorem Unused.unique {A B : Z} (h : Unused X i f A) (k : Unused X i f B) : A = B := by
  ext z
  exact ⟨fun ha => (k.2 _ (h.1 _ ha)).mpr ((h.2 _ (h.1 _ ha)).mp ha),
    fun hb => (h.2 _ (k.1 _ hb)).mpr ((k.2 _ (k.1 _ hb)).mp hb)⟩

def Portion (M X G a f : Z) :=
  OrdinalTest a ∧ IsFunc a X f ∧ ∀ i ∈ a, ∃ A ∈ M, Unused X i f A ∧
    ∃ x ∈ A, P₂ A x ∈ G ∧ P₂ i x ∈ f

def Index (M X G i x : Z) := ∃ a ∈ M, ∃ f ∈ M, Portion M X G a f ∧ i ∈ a ∧ P₂ i x ∈ f

theorem Portion.have (h : Portion M X G a f) (hi : i ∈ a) (hx : P₂ i x ∈ f) :
    ∃ A ∈ M, Unused X i f A ∧ x ∈ A ∧ P₂ A x ∈ G := by
  obtain ⟨A,ha,u,y,hy,hg,e⟩ := h.2.2 i hi
  obtain rfl := (h.2.1.2 i hi).unique e hx
  exact ⟨A,ha,u,hy,hg⟩

theorem Index.ordinal (h : Index M X G i x) : i.IsOrdinal := by
  obtain ⟨_,_,_,_,h,hi,_⟩ := h
  exact (ordinal_iff.mp h.1).mem hi

theorem Index.element (h : Index M X G i x) : x ∈ X := by
  obtain ⟨_,_,_,_,h,_,e⟩ := h
  exact (pair_mem_prod.mp (h.2.1.1 e)).2

theorem Index.inside (m : ModelsZF M) (h : Index M X G i x) : i ∈ M := by
  obtain ⟨_,ha,_,_,_,hi,_⟩ := h
  exact m.trans _ ha hi

theorem value_unique (s : Selection M X) (p : Index M X s.graph i x)
    (q : Index M X s.graph i y) : x = y := by
  induction i using ZFSet.inductionOn generalizing x y with
  | _ i ih =>
    obtain ⟨a,ha,f,hf,h,hi,e⟩ := p
    obtain ⟨b,hb,g,hg,k,hj,d⟩ := q
    have eq (j : Z) (hji : j ∈ i) (z : Z) (_hz : z ∈ X) : P₂ j z ∈ f ↔ P₂ j z ∈ g := by
      have ja := (ordinal_iff.mp h.1).mem_trans hji hi
      have jb := (ordinal_iff.mp k.1).mem_trans hji hj
      obtain ⟨u,hu,_⟩ := h.2.1.2 j ja
      obtain ⟨v,hv,_⟩ := k.2.1.2 j jb
      exact ⟨fun ez => (ih j hji ⟨_,ha,_,hf,h,ja,ez⟩ ⟨_,hb,_,hg,k,jb,hv⟩).symm ▸ hv,
        fun ez => (ih j hji ⟨_,hb,_,hg,k,jb,ez⟩ ⟨_,ha,_,hf,h,ja,hu⟩).symm ▸ hu⟩
    obtain ⟨A,hA,u,hx,px⟩ := h.have hi e
    obtain ⟨B,_,v,_,py⟩ := k.have hj d
    obtain rfl := (u.change eq).unique v
    obtain ⟨_,_,_,uniq⟩ := s.picks _ hA (fun {_} => u.1 _) ⟨_,hx⟩
    exact (uniq x px).trans (uniq y py).symm

theorem different (s : Selection M X) (hi : i ∈ j)
    (p : Index M X s.graph i x) (q : Index M X s.graph j x) : False := by
  obtain ⟨a,ha,f,hf,h,hj,d⟩ := q
  obtain ⟨A,_,u,hx,_⟩ := h.have hj d
  have hia := (ordinal_iff.mp h.1).mem_trans hi hj
  obtain ⟨y,hy,_⟩ := h.2.1.2 i hia
  obtain rfl := value_unique s p ⟨a,ha,f,hf,h,hia,hy⟩
  exact (u.2 _ (u.1 _ hx)).mp hx _ hi hy

theorem index_unique (s : Selection M X) (p : Index M X s.graph i x)
    (q : Index M X s.graph j x) : i = j :=
  (p.ordinal.mem_trichotomous q.ordinal).elim
    (fun h => (different s h p q).elim) (fun h => h.resolve_right (fun e => different s e q p))

def Listed (M X G : Z) := X.sep (fun z => ∃ i ∈ M, Index M X G i z)

theorem listed_in (m : ModelsZF M) (hx : X ∈ M) (s : Selection M X) :
    Listed M X s.graph ∈ M := by
  have ep : Expressible (fun W (v : Option (Fin 2) → Z) =>
      ∃ i ∈ W, Index W (v (some 0)) (v (some 1)) i (v none)) := by
    unfold Index Portion OrdinalTest Unused
    firstOrder
  exact ep.sep m hx ![X,s.graph] (by intro i; fin_cases i; exact hx; exact s.member)

theorem domain (m : ModelsZF M) (hx : X ∈ M) (s : Selection M X) :
    ∃ D ∈ M, ∀ i, i ∈ D ↔ ∃ x, Index M X s.graph i x := by
  have ep : Expressible (fun W (v : Option (Option (Fin 2)) → Z) =>
      Index W (v (some (some 0))) (v (some (some 1))) (v none) (v (some none))) := by
    unfold Index Portion OrdinalTest Unused
    firstOrder
  have tot (z) (hz : z ∈ Listed M X s.graph) : ∃! i, i ∈ M ∧ Index M X s.graph i z := by
    obtain ⟨i,hi,p⟩ := (mem_sep.mp hz).2
    exact ⟨i,⟨hi,p⟩,fun _ h => index_unique s h.2 p⟩
  obtain ⟨D,hd,eq⟩ := ep.repl m (listed_in m hx s) ![X,s.graph]
    (by intro i; fin_cases i; exact hx; exact s.member) tot
  refine ⟨D,hd,fun i => (eq i).trans ?_⟩
  constructor
  · rintro ⟨_,z,_,p⟩
    exact ⟨z,p⟩
  · rintro ⟨z,p⟩
    exact ⟨p.inside m,z,mem_sep.mpr ⟨p.element,i,p.inside m,p⟩,p⟩

end
end UniversalDet.Search.Code.Listing
