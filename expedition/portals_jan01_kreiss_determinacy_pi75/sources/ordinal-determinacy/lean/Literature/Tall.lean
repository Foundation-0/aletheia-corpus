import Literature.Paths

/-! An internal unbounded family of countable ranks cannot be the
union of a uniformly given sequence of bounded families. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2300000
open Stronger.Category
variable {M T W B₀ : Z}
namespace RankBound

def Tall (X K A : Z) :=
  ∀ a ∈ K, ∃ p ∈ X, ∃ b ∈ K, pair p b ∈ A ∧ a ∈ b

theorem least_in (m : ModelsZF D) (k : OmegaOne D K) (ha : A ∈ D)
    (s : A ⊆ K) (h : A.Nonempty) : firstIn A ∈ A := by
  obtain ⟨x,u,r,_⟩ := (pick m k.old k.ord (A := K) (fun _ e => e)).picks A ha s h
  exact (pair_graphOn.mp r).2 ▸ u

theorem split (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (hx : X ∈ D)
    {f : Z → Z} (hf : Fn D f) (h : Tall X K A)
    (sub : ∀ p ∈ X, ∀ t ∈ K, pair p t ∈ A → ∃ n ∈ omegaZ, pair p t ∈ f n) :
    ∃ n ∈ omegaZ, Tall X K (f n) := by
  let bad := fun n => K.sep fun a =>
    ¬ ∃ p ∈ X, ∃ b ∈ K, pair p b ∈ f n ∧ a ∈ b
  have hk := k.old
  have d : Fn D bad := by unfold bad; model
  let g := fun n => firstIn (bad n)
  have gg : Fn D g := by unfold g firstIn; model
  by_contra no
  have bound (i : Z) (hi : i ∈ omegaZ) : g i ∈ bad i := by
    apply least_in m k (d.val (m.trans _ m.omega_mem hi)) sep_subset
    by_contra none
    exact no ⟨_,hi,fun a ha => Classical.byContradiction fun t =>
      none ⟨_,mem_sep.mpr ⟨ha,t⟩⟩⟩
  obtain ⟨p,hp,b,hb,e,u⟩ := h _ (bounded_image m ad k (omega_small m (X := omegaZ)
    (fun _ t => t)) gg fun _ a => (mem_sep.mp (bound _ a)).1)
  obtain ⟨i,hi,j⟩ := sub _ hp _ hb e
  apply (mem_sep.mp (bound _ hi)).2
  refine ⟨_,hp,_,hb,j,?_⟩
  by_contra w
  have le := ((k.ord.mem (mem_sep.mp (bound _ hi)).1).notMem_iff_subset (k.ord.mem hb)).mp w
  exact mem_irrefl _ (mem_sUnion.mpr ⟨_,im_iff.mpr ⟨_,hi,rfl⟩,le u⟩)

def Mark (W p j a : Z) := pair (pair p j) a ∈ W

def Desc (X K A p t : Z) := p ∈ X ∧ t ∈ K ∧ ∃ b ∈ K, pair p b ∈ A ∧ t ∈ b

def below (X K A : Z) := (prod X K).sep fun z =>
  ∃ p ∈ X, ∃ t ∈ K, z = pair p t ∧ ∃ b ∈ K, pair p b ∈ A ∧ t ∈ b

theorem below_iff : pair x a ∈ below X K A ↔ Desc X K A x a := by
  constructor
  · rintro h
    obtain ⟨_,p,hp,t,ht,l,b⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    exact ⟨hp,ht,b⟩
  · exact fun ⟨hp,ht,b⟩ => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hp,ht⟩,_,hp,_,ht,rfl,b⟩

theorem down_tall (m : ModelsZF D) (k : OmegaOne D K) (h : Tall X K A) :
    Tall X K (below X K A) := by
  intro i a
  obtain ⟨p,r,b,v,c,l⟩ := h _ (k.next m a)
  exact ⟨_,r,_,k.next m a,below_iff.mpr ⟨r,k.next m a,_,v,c,l⟩,mem_insert _ _⟩

def part (D X K W G H i A n : Z) := (below X K A).sep fun z =>
  ∃ p ∈ X, ∃ a ∈ K, z = pair p a ∧ Mark W p (hd D n) a ∧ ev (ev G i) p = ev H (tl D n)

theorem part_iff : pair x a ∈ part D X K W G H i A j ↔
    Desc X K A x a ∧ Mark W x (hd D j) a ∧ ev (ev G i) x = ev H (tl D j) := by
  rw [part,mem_sep,below_iff]
  apply and_congr_right
  intro d
  exact ⟨by rintro ⟨p,_,t,_,e,h⟩; obtain ⟨rfl,rfl⟩ := pair_inj.mp e; exact h,
    fun h => ⟨_,d.1,_,d.2.1,rfl,h⟩⟩

def best (D X K W G H i A : Z) := least (omegaZ.sep fun n =>
  Tall X K (part D X K W G H i A n))

def advance (D X K W G H i A : Z) :=
  part D X K W G H i A (best D X K W G H i A)

structure System (D X K W G H : Z) : Prop where
  hx : X ∈ D
  hw : W ∈ D
  hg : G ∈ D
  hh : H ∈ D
  reads : ∀ i ∈ omegaZ, ∀ p ∈ X, ∃ t ∈ omegaZ, ev (ev G i) p = ev H t
  initial : ∀ p ∈ X, ∀ i ∈ omegaZ, ∀ b ∈ K, Mark W p i b →
    ∀ a ∈ b, ∃ j ∈ omegaZ, Mark W p j a

theorem next_fn (m : ModelsZF D) (k : OmegaOne D K) (h : System D X K W G H) :
    Fn D (fun r => advance D X K W G H (left r) (right r)) := by
  have w := m.omega_mem
  have hk := k.old
  have e := m.empty
  have u := hd_fn m
  have v := tl_fn m
  have l := least_fn m
  obtain ⟨hx,hw,hg,hh,_⟩ := h
  have b : Fn D (fun r => best D X K W G H (left r) (right r)) := by
    apply l.use
    unfold Tall part below Mark left right
    repeat' first | apply u.use | apply v.use | modelStep
  unfold advance
  have z : Fn D right := by unfold right; model
  have y : Fn D left := by unfold left; model
  change Fn D (fun r => part D X K W G H (left r) (right r) ((fun r => best D X K W G H (left r) (right r)) r))
  generalize (fun r => best D X K W G H (left r) (right r)) = f at b ⊢
  unfold part below Mark
  repeat' first | apply u.use | apply v.use | apply b.use | apply z.use | apply y.use | modelStep

theorem step_ok (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
    (h : System D X K W G H) (hi : i ∈ omegaZ) (ha : A ∈ D)
    (big : Tall X K A)
    (marks : ∀ x ∈ X, ∀ t ∈ K, pair x t ∈ below X K A → ∃ j ∈ omegaZ, Mark W x j t) :
    Tall X K (advance D X K W G H i A) ∧ best D X K W G H i A ∈ omegaZ := by
  have hk := k.old
  have w := m.omega_mem
  have b := m.trans _ w hi
  have u := hd_fn m
  have v := tl_fn m
  have f : Fn D (part D X K W G H i A) := by
    obtain ⟨hx,hw,hg,hh,_⟩ := h
    unfold part below Mark
    repeat' first | apply u.use | apply v.use | modelStep
  have l : best D X K W G H i A ∈ omegaZ.sep (fun n => Tall X K (part D X K W G H i A n)) := by
    apply least_mem sep_subset
    suffices t : ∃ n ∈ omegaZ, Tall X K (part D X K W G H i A n) from
      t.elim fun n ⟨a,g⟩ => ⟨n,mem_sep.mpr ⟨a,g⟩⟩
    apply split m ad k h.hx f (down_tall m k big)
    intro p hp t ht a
    obtain ⟨j,hj,r⟩ := marks _ hp _ ht a
    obtain ⟨z,hz,q⟩ := h.reads _ hi _ hp
    refine ⟨_,num_mem m hj hz,part_iff.mpr ⟨below_iff.mp a,?_,?_⟩⟩
    · rwa [hd_num m hj hz]
    · rwa [tl_num m hj hz]
  exact ⟨(mem_sep.mp l).2,(mem_sep.mp l).1⟩

end RankBound

end
end UniversalDet.Literature
