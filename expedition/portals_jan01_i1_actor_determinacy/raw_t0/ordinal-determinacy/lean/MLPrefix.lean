import MLNearby

/-! A first-order statement with arbitrary prefix names forced
    along one full generic holds through a single prefix condition.
    This uses relative homogeneity and the ground orbit. -/
namespace UniversalDet.MitchellChoice.Reread
noncomputable section
open ZFSet Forcing Iteration TA Search.Code
variable {D P R A S G H p : Z} {α : Type} [Fintype α]

theorem move (b : Base D P R) (k : A ∈ D) (l : Projection P R A S)
    (hom : RelativeHomogeneous D P R A) (gen : Generic D P R G) (old : p ∈ G) :
    ∃ a ∈ G ∩ A, ∀ H, Generic D P R H → a ∈ H →
      ∃ J, Generic D P R J ∧ p ∈ J ∧ J ∩ A = H ∩ A ∧ extension D J = extension D H := by
  have hp := gen.cond _ old
  obtain ⟨a,ha,pa,m,_⟩ := l.proj p hp
  refine ⟨a,mem_inter.mpr ⟨gen.upward _ old _ (l.sub ha) pa,ha⟩,?_⟩
  intro H h ah
  have z := orbit_mem b.model b.order.conditions b.order.order k hp
  have f : ∀ q ∈ H, ∃ u ∈ orbit D P R A p, relates R u q := by
    intro q hq
    obtain ⟨v,hv,vq,va⟩ := h.directed _ hq _ ah
    obtain ⟨w,hw,_,r,_⟩ := l.proj _ (h.cond _ hv)
    have pc : PrefixCompatible R A p q := by
      refine ⟨_,hw,?_⟩
      intro t ht u
      apply l.incl _ hw _ ht
      apply r _ ht
      rcases u with x|x
      · exact b.chain va (l.incl _ ha _ ht (m _ ht x))
      exact b.chain vq x
    obtain ⟨F,ff,perm,y,hy,v,u,hu,d,e⟩ := hom p hp q (h.cond _ hq) pc
    exact ⟨u,mem_sep.mpr ⟨hu,F,ff,perm,y,hy,v,e⟩,d⟩
  obtain ⟨s,hs,r⟩ := b.meet h z f
  obtain ⟨_,F,ff,perm,y,hy,v,e⟩ := mem_sep.mp r
  refine ⟨_,perm.generic b.model b.order.conditions ff h,
    mem_sep.mpr ⟨hp,y,h.upward _ hs _ hy e,v⟩,?_,
    invariant b.model b.order.conditions ff perm (fun _ j => h.cond _ j)⟩
  ext t
  rw [mem_inter,mem_inter]
  exact and_congr_left fun ht => perm.fixed ht

def diagonal (A : Z) := filterPairs (prod A A) fun x y => x = y

theorem diagonal_mem (m : ModelsZF D) (k : A ∈ D) : diagonal A ∈ D := by
  have code : Definable (α := Fin 1) (fun _ _ x y => x = y) := by
    intro β f x y
    firstOrder
  exact internal_pairs m (m.product k k) (@code) (v := ![A]) (by intro i; fin_cases i; exact k)

theorem along (A G t : Z) : val G (act (diagonal A) t) = val (G ∩ A) t := by
  have sub : diagonal A ⊆ prod A A := by unfold diagonal filterPairs; exact sep_subset
  have eq : Iteration.pull A (diagonal A) G = G ∩ A := by
    ext x
    rw [Iteration.pull,mem_sep,mem_inter]
    constructor
    · rintro ⟨hx,y,hy,v⟩
      exact ⟨(pair_filterPairs.mp v).2.symm ▸ hy,hx⟩
    rintro ⟨h,k⟩
    exact ⟨k,x,h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,k⟩,rfl⟩⟩
  rw [val_act sub,eq]

theorem prefix_truth (b : Base D P R) (k : A ∈ D) (l : Projection P R A S)
    (hom : RelativeHomogeneous D P R A) (gen : Generic D P R G)
    (φ : Form α) {v : α → Z} (hv : InModel D v)
    (test : Holds (extension D G) φ (val (G ∩ A) ∘ v)) :
    ∃ a ∈ G ∩ A, ∀ H, Generic D P R H → a ∈ H →
      Holds (extension D H) φ (val (H ∩ A) ∘ v) := by
  let w := act (diagonal A) ∘ v
  have z := act_recursive b.model (diagonal_mem b.model k)
  have hw : InModel D w := fun i => (z.total (hv i)).1
  have e (J : Z) : val J ∘ w = val (J ∩ A) ∘ v := funext fun i => along _ _ _
  rw [← e] at test
  obtain ⟨p,hp,f⟩ := (b.truth gen φ w hw).mp test
  obtain ⟨a,ha,h⟩ := move b k l hom gen hp
  refine ⟨a,ha,?_⟩
  intro J j aj
  obtain ⟨K,o,l',d,u⟩ := h J j aj
  have t := b.sound o l' φ _ hw f
  rwa [e,d,u] at t

#print axioms prefix_truth
end
end UniversalDet.MitchellChoice.Reread
