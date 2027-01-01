import Foundations.SectionPath

/-! If the projection fails, the fixed visible play carries
ordinal witnesses that can be transported by elementary maps. -/
namespace UniversalDet.Foundations.Section
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Descriptive
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

def Assigned (M F i t a : Z) := ∃ p ∈ M, p = pair i t ∧ pair p a ∈ F

def Falls (M ω z T X x E r F : Z) :=
  (∃ a ∈ M, Assigned M F z r a) ∧
  ∀ i ∈ ω, ∀ t ∈ T, ∀ a ∈ M, Assigned M F i t a →
    Search.Code.Listing.OrdinalTest a ∧
    ∀ j ∈ ω, Succ i j → ∀ y ∈ X, pair i y ∈ x → ∀ s ∈ T, Edge M E t y s →
      ∃ b ∈ a, Assigned M F j s b

theorem falls_code (w z t l x e r f : ι) :
    Expressible (fun W v => Falls W (v w) (v z) (v t) (v l) (v x) (v e) (v r) (v f)) := by
  unfold Falls Assigned Search.Code.Listing.OrdinalTest Succ Stretch.Edge
  firstOrder

variable {x : Play (Letter X)}

theorem fall (m : ModelsZF M) (t : T ∈ M) (r : root ∈ T)
    (c : Certificate M (board T) (Section.graph M T X (playZ x) E) (pair (natZ 0) root) F) :
    Falls M omegaZ (natZ 0) T X (playZ x) E root F := by
  obtain ⟨⟨_,h,a⟩,g⟩ := c
  refine ⟨⟨_,h,_,m.ordered (natZ_mem m 0) (m.trans _ t r),rfl,a⟩,?_⟩
  rintro i hi s hs b hb ⟨_,_,rfl,k⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain ⟨o,f⟩ := g _ (pair_mem_prod.mpr ⟨hi,hs⟩) _ hb k
  refine ⟨o,?_⟩
  intro j hj u y _ v p hp w
  obtain rfl := (succ_iff _ _).mp u
  obtain rfl := (at_nat x n).mp v
  obtain ⟨_,d,l⟩ := f _ (pair_mem_prod.mpr ⟨hj,hp⟩) (graph_iff.mpr ⟨hs,_,hp,rfl,w⟩)
  exact ⟨_,d,_,m.ordered (natZ_mem m _) (m.trans _ t hp),rfl,l⟩

theorem of_failure (m : ModelsZFC M) (a : X ∈ M) (b : Y ∈ M)
    {D' : tree (Letter X × Letter Y)} (d : treeZ D' ∈ M) (p : playZ x ∈ M)
    (h : ¬ Projects D' (Tracks M _) x) :
    ∃ F ∈ M, Falls M omegaZ (natZ 0) (nodes D') X (playZ x) (edgesOf M D') root F := by
  have t := nodes_mem m.1 d
  have e := children_mem m.1 a b t
  have u := graph_mem m.1 t a p e
  rcases rank_or_play m (m.1.product m.1.omega_mem t) u
      (pair_mem_prod.mpr ⟨natZ_in_omega 0,root_in D'⟩) with ⟨_,j,v⟩|⟨g,k,s,l⟩
  · exact ⟨_,j,fall m.1 t (root_in D') v⟩
  obtain ⟨t',r,w,c,z⟩ := chain s l
  obtain ⟨y,f⟩ := read m.1 a b d r w z
  exact (h ⟨y,witness m.1 b k (by intro n; rw [c,f]),branch (by intro n; rw [← f]; exact w n)⟩).elim

end
end UniversalDet.Foundations.Section
