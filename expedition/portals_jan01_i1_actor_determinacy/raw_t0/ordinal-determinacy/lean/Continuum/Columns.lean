import Continuum.Forcing
import Continuum.Empty
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

def cut (M I K J : Z) := projectBody M (prod I K) (prod J K)

def Region (M I R J : Z) := J ∈ M ∧ J ⊆ I ∧ Lower R J

theorem Region.inter (j : Region M I R J) (h : Region M I R H) (m : ModelsZF M) :
    Region M I R (J ∩ H) :=
  ⟨m.intersection j.1 h.1,fun _ p => j.2.1 (mem_inter.mp p).1,lower_inter j.2.2 h.2.2⟩

theorem prod_sub {S T : Z} (l : J ⊆ I) (h : S ⊆ T) : prod J S ⊆ prod I T := by
  intro z hz
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp hz
  exact pair_mem_prod.mpr ⟨l hi,h ha⟩

theorem prod_meet : prod (J ∩ H) K = (prod J K) ∩ (prod H K) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp hz
    rw [mem_inter,pair_mem_prod,pair_mem_prod]
    exact ⟨⟨(mem_inter.mp hi).1,ha⟩,⟨(mem_inter.mp hi).2,ha⟩⟩
  intro hz
  obtain ⟨h,g⟩ := mem_inter.mp hz
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp h
  exact pair_mem_prod.mpr ⟨mem_inter.mpr ⟨hi,(pair_mem_prod.mp g).1⟩,ha⟩

theorem sub_cut (h : B ⊆ space M (prod I K)) (J : Z) : B ⊆ cut M I K J B :=
  fun _ p => mem_projectBody.mpr ⟨h p,_,p,fun _ _ => Iff.rfl⟩

theorem cut_cut (h : B ⊆ space M (prod I K)) (s : H ⊆ J) :
    cut M I K H (cut M I K J B) = cut M I K H B := by
  apply ZFSet.ext
  intro x
  constructor
  · intro h
    obtain ⟨w,y,p,u⟩ := mem_projectBody.mp h
    obtain ⟨_,z,q,v⟩ := mem_projectBody.mp p
    exact mem_projectBody.mpr ⟨w,z,q,fun _ l => (u _ l).trans
      (v _ (prod_sub s (fun _ k => k) l))⟩
  exact fun l => Split.restrict_mono (sub_cut h J) _ l

theorem cut_full (h : B ⊆ space M (prod I K)) : cut M I K I B = B := by
  ext x
  refine ⟨fun q => ?_,fun q => sub_cut h I q⟩
  obtain ⟨p,y,r,u⟩ := mem_projectBody.mp q
  have e : x = y := by
    ext i
    by_cases k : i ∈ prod I K
    · exact u i k
    exact iff_of_false (fun a => k ((in_space.mp p).1 a)) (fun a => k ((in_space.mp (h r)).1 a))
  exact e.symm ▸ r

theorem active_mono (s : J ⊆ I) (n : J.Nonempty) (h : D ⊆ K)
    (l : active I K J D ⊆ active I K J C) : D ⊆ C := by
  obtain ⟨i,hi⟩ := n
  intro a ha
  exact (active_iff (s hi) (h ha)).mp (l ((active_iff (s hi) (h ha)).mpr (fun _ => ha))) hi

theorem active_trivial (n : ¬ J.Nonempty) (h : D ⊆ K) : active I K J D = prod I K := by
  ext x
  refine ⟨fun q => active_sub h q,fun q => ?_⟩
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp q
  exact (active_iff hi ha).mpr fun e => (n ⟨_,e⟩).elim

theorem pos_space (h : B ∈ poset M I R K J) : B ⊆ space M (prod I K) :=
  (in_space.mp (mem_sep.mp h).1).1

namespace Board
variable (d : Board M I R K)
include d

theorem all : Region M I R I :=
  ⟨d.base.order.conditions,fun _ h => h,fun _ e => d.base.left e⟩

theorem maps (j : Region M I R J) (h : B ∈ poset M I R K I) :
    cut M I K J B ∈ poset M I R K J := by
  obtain ⟨C,c,k,b⟩ := whole_iff.mp h
  exact pos_iff.mpr ⟨C,c,k,b.project_split (d.base.model.product j.1 d.levels) (column_lower j.2.2)⟩

theorem cut_graph (j : Region M I R J) :
    graphOn (poset M I R K I) (cut M I K J) ∈ M := by
  let P := poset M I R K I
  let Q := poset M I R K J
  let A := prod I K
  let F := space M A
  let X := prod J K
  let f := fun z => ∃ p ∈ P, ∃ q ∈ Q, z = pair p q ∧ ∀ x ∈ F, (x ∈ q ↔ ∃ y ∈ p, Agree X x y)
  have eq : graphOn P (cut M I K J) = (prod P Q).sep f := by
    ext z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_graphOn.mp h
      have hq := d.maps j hp
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hp,hq⟩,p,hp,_,hq,rfl,
        fun _ x => mem_projectBody.trans (and_iff_right x)⟩
    intro h
    obtain ⟨_,p,hp,q,hq,rfl,w⟩ := mem_sep.mp h
    refine pair_graphOn.mpr ⟨hp,?_⟩
    ext x
    exact ⟨fun a => mem_projectBody.mpr ⟨pos_space hq a,(w _ (pos_space hq a)).mp a⟩,
      fun a => (w _ (mem_projectBody.mp a).1).mpr (mem_projectBody.mp a).2⟩
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ p ∈ v (some 0), ∃ q ∈ v (some 1), v none = pair p q ∧
        ∀ x ∈ v (some 2), (x ∈ q ↔ ∃ y ∈ p, Agree (v (some 3)) x y)) := by
    unfold Matrix.Agree
    firstOrder
  have m := d.base.model
  have a := d.poset_mem d.all.1
  have b := d.poset_mem j.1
  rw [eq]
  exact e.sep m (m.product a b) ![P,Q,F,X] (by
    intro i; fin_cases i; exact a; exact b; exact d.frame.matrices; exact m.product j.1 d.levels)

theorem restricts (j : Region M I R J) :
    Exact M (poset M I R K I) (inclusion (poset M I R K I))
      (poset M I R K J) (inclusion (poset M I R K J)) (cut M I K J) := by
  refine ⟨d.forcing d.all.1,d.forcing j.1,d.cut_graph j,fun _ h => d.maps j h,?_,?_⟩
  · intro p q l
    obtain ⟨a,b,c⟩ := below_iff.mp l
    exact below_iff.mpr ⟨d.maps j a,d.maps j b,Split.restrict_mono c _⟩
  intro p q hp l
  obtain ⟨hq,_,s⟩ := below_iff.mp l
  obtain ⟨C,c,k,b⟩ := whole_iff.mp hp
  obtain ⟨D,a,u,r⟩ := pos_iff.mp hq
  have m := d.base.model
  have jm := m.product j.1 d.levels
  have js := prod_sub j.2.1 (show K ⊆ K from fun _ v => v)
  have lo : Lower (order I R K) (prod J K) := column_lower j.2.2
  suffices ∃ E ∈ M, Omega.Closed K E ∧ E ⊆ C ∧
      Split M (prod I K) (order I R K) (active I K J E) q by
    obtain ⟨E,e,k',w,r'⟩ := this
    obtain ⟨B,o,t,y⟩ := Matrix.lift b r' jm js lo (m.product d.all.1 e)
      (prod_sub (fun _ v => v) w) s
    exact ⟨B,below_iff.mpr ⟨whole_iff.mpr ⟨E,e,k',o⟩,hp,t⟩,y⟩
  by_cases n : J.Nonempty
  · exact ⟨D,a,u,active_mono j.2.1 n (fun _ v => u.1 _ v)
      ((b.project_split jm lo).free_mono r s),r⟩
  have eq : active I K J C = active I K J D :=
    (active_trivial n (fun _ v => k.1 _ v)).trans (active_trivial n (fun _ v => u.1 _ v)).symm
  exact ⟨C,c,k,fun _ v => v,eq.symm ▸ r⟩

end Board

end
end CanonicalContinuum.Coding
