import Foundations.Reassemble

/-! The quotient is atomless if the name is read before one free
atomless factor. The intermediate order can be arbitrary. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration
variable {M A B Q G g P R T x r : Z}

def Apart (Q p q : Z) := ¬ ∃ r ∈ Q, p ⊆ r ∧ q ⊆ r
def Atomless (Q : Z) := ∀ p ∈ Q, ∃ q ∈ Q, ∃ r ∈ Q, p ⊆ q ∧ p ⊆ r ∧ Apart Q q r

theorem union_le {a b c d : Z} (f : a ⊆ c) (g : b ⊆ d) : a ∪ b ⊆ c ∪ d :=
  fun _ h => mem_union.mpr ((mem_union.mp h).imp (fun k => f k) (fun k => g k))

def promote (P Q A T : Z) :=
  (prod P Q).sep fun z => ∃ x ∈ P, ∃ r ∈ Q, z = pair x r ∧
    ∃ p ∈ A, (∀ u ∈ p, u ∈ r) ∧ pair x p ∈ T

theorem promote_mem (m : ModelsZF M) (hp : P ∈ M) (hq : Q ∈ M) (ha : A ∈ M) (ht : T ∈ M) :
    promote P Q A T ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ x ∈ v (some 0), ∃ r ∈ v (some 1), v none = pair x r ∧
      ∃ p ∈ v (some 2), (∀ u ∈ p, u ∈ r) ∧ pair x p ∈ v (some 3)) := by firstOrder
  exact c.sep m (m.product hp hq) ![P,Q,A,T]
    (by intro i; fin_cases i; exact hp; exact hq; exact ha; exact ht)

theorem promoted (hx : x ∈ P) (hr : r ∈ Q) :
    pair x r ∈ promote P Q A T ↔ ∃ p ∈ A, p ⊆ r ∧ pair x p ∈ T := by
  constructor
  · intro k
    obtain ⟨_,_,_,_,e,p,hp,u,h⟩ := (mem_sep.mp k).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨p,hp,fun _ z => u _ z,h⟩
  rintro ⟨p,hp,u,h⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,hr⟩,x,hx,r,hr,rfl,p,hp,fun _ z => u z,h⟩

namespace Split
variable (s : Split Q A B)
include s

theorem apart {p q v : Z} (hq : q ∈ B) (hv : v ∈ B) (inc : Apart B q v) :
    Apart Q (p ∪ q) (p ∪ v) := by
  rintro ⟨r,hr,l,k⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := s.swap.parts _ hr
  exact inc ⟨x,hx,s.swap.project hx hy hq (fun _ e => l (mem_union.mpr (.inr e))),
    s.swap.project hx hy hv (fun _ e => k (mem_union.mpr (.inr e)))⟩

theorem free {C : Z} (sub : C ⊆ Q) (openB : ∀ p ∈ A, ∀ q ∈ B, p ∪ q ∈ C →
    ∀ v ∈ B, p ∪ v ∈ C) (atom : Atomless B) : Atomless C := by
  intro r hr
  obtain ⟨p,hp,q,hq,rfl⟩ := s.parts _ (sub hr)
  obtain ⟨u,hu,v,hv,l,k,i⟩ := atom _ hq
  exact ⟨_,openB p hp q hq hr _ hu,_,openB p hp q hq hr _ hv,
    union_le (fun _ z => z) l,union_le (fun _ z => z) k,
    fun ⟨w,hw,a,b⟩ => s.apart hu hv i ⟨w,sub hw,a,b⟩⟩

theorem atomless (h : Atomless B) : Atomless Q :=
  s.free (fun _ z => z) (fun _ hp _ _ _ _ hv => s.join _ hp _ hv) h

theorem free_residual (sub : g ⊆ P) (atom : Atomless B) :
    Atomless (residual Q g (promote P Q A T)) := by
  apply s.free sep_subset _ atom
  intro p hp q _ h v hv
  refine mem_sep.mpr ⟨s.join _ hp _ hv,?_⟩
  intro x hx
  obtain ⟨r,hr,le,k⟩ := (mem_sep.mp h).2 _ hx
  obtain ⟨t,ht,rt,e⟩ := (promoted (sub hx) hr).mp k
  obtain ⟨a,ha,b,hb,rfl⟩ := s.parts _ hr
  have pa := s.project ha hb hp (fun _ z => le _ (mem_union.mpr (.inl z)))
  have ta := s.project ha hb ht rt
  have both := s.join _ ha _ hv
  exact ⟨_,both,fun _ z => union_le pa (fun _ w => w) z,
    (promoted (sub hx) both).mpr ⟨_,ht,fun _ z => mem_union.mpr (.inl (ta z)),e⟩⟩

theorem free_quotient (m : ModelsZF M) (hm : Q ∈ M) (ha : A ∈ M)
    (o : GroundOrder M P R) (full : RevGen M Q G) (gen : Generic M P R g)
    (inside : g ∈ extension M (G ∩ A)) (atom : Atomless B) :
    ∃ C ∈ extension M g, C ⊆ Q ∧ Atomless C ∧ RevGen (extension M g) C G ∧
      extension (extension M g) G = extension M G := by
  have a := revBase m ha
  have b : Base M P R := ⟨m,o⟩
  have d := revBase m hm
  obtain ⟨T,ht,rd,_⟩ := positive_table a (s.first m hm full) inside o.conditions
  let U := promote P Q A T
  have hu : U ∈ M := promote_mem m o.conditions hm ha ht
  have read (x) (hx : x ∈ P) : x ∈ g ↔ ∃ r ∈ G, pair x r ∈ U := by
    rw [rd x hx]
    constructor
    · rintro ⟨p,hp,k⟩
      obtain ⟨pg,pa⟩ := mem_inter.mp hp
      exact ⟨p,pg,(promoted hx (full.cond _ pg)).mpr ⟨p,pa,fun _ z => z,k⟩⟩
    rintro ⟨r,hr,k⟩
    obtain ⟨p,hp,l,e⟩ := (promoted hx (full.cond _ hr)).mp k
    exact ⟨p,mem_inter.mpr ⟨up full hr (s.left hp) l,hp⟩,e⟩
  have keep : G ⊆ residual Q g U := by
    intro p hp
    refine mem_sep.mpr ⟨full.cond _ hp,?_⟩
    intro x hx
    have xp := gen.cond _ hx
    obtain ⟨q,hq,e⟩ := (rd x xp).mp hx
    obtain ⟨r,hr,l,k⟩ := together full hp (mem_inter.mp hq).1
    exact ⟨r,full.cond _ hr,fun _ z => l z,(promoted xp (full.cond _ hr)).mpr
      ⟨q,(mem_inter.mp hq).2,k,e⟩⟩
  have pre := (d.zf full).intersection (d.generic_mem full) (d.ground full ha)
  have incl := extension_inside (d.zf full) (d.ground full) pre
  exact ⟨_,residual_mem (b.zf gen) (b.ground gen hm) (b.generic_mem gen) (b.ground gen hu),
    sep_subset,s.free_residual (fun _ k => gen.cond _ k) atom,
    quotient_generic d b full gen hu read keep,quotient_eq d b full gen (incl inside)⟩
end Split
end
end UniversalDet.Foundations
