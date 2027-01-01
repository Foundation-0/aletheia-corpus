import Comparison.Enumeration

/-! At each enumeration position demand a common value. Name the
relation of all such values so that a successful move in H yields
a value in H. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tuples
namespace Enumeration
variable {R S P e t' p q i' : Z}

variable {n x : Z}
variable (c : Case D X U)
include c

def Fixed (I P Y z n S x : Z) :=
  ∀ i ∈ I, ∀ t ∈ P, pair i t ∈ S → Value Y z n t x

def job (D X U n : Z) := filterPairs (Links D X U) fun _ S =>
  ∃ x ∈ X, Fixed (Dom D X) (Pos D X) (Alph D X) (natZ 0) n S x

theorem job_ready :
    Prepare D (fun _ H => ∀ n ∈ omegaZ, job D X U n ∈ H) := by
  have m := c.zf
  have a := arena c
  have code : Formula3 (k := 5) (fun _ v n _ S =>
      ∃ x ∈ v 0, Fixed (v 1) (v 2) (v 3) (v 4) n S x) := by
    intro β g n r s; unfold Fixed Value; firstOrder
  have v : InModel D ![X,Dom D X,Pos D X,Alph D X,natZ 0] := by
    intro i; fin_cases i
    exact c.base
    exact a.index
    exact positions_in m a.domain
    exact a.domain
    exact natZ_mem m _
  apply (Prepare.both m c.dc (Prepare.naturals m)
    (Prepare.graphs m m.omega_mem (links_mem a) (@code) v)).refine_of
  exact fun _ _ _ _ _ _ h n k => h.2 _ k (h.1 k)

def Reads (D X U H : Z) :=
  ∀ n ∈ omegaZ, ∀ S ∈ H, S ∈ Moves D X U →
    (∃ x ∈ X, Fixed (Dom D X) (Pos D X) (Alph D X) (natZ 0) n S x) →
    ∃ x ∈ H, Fixed (Dom D X) (Pos D X) (Alph D X) (natZ 0) n S x

theorem read_ready : Prepare D (fun _ H => Reads D X U H) := by
  have m := c.zf
  have a := arena c
  have hx := moves_mem a
  let P := fun (_ : Z) (v : Fin 6 → Z) z x =>
    ∃ n ∈ v 0, ∃ S ∈ v 1, z = pair n S ∧ Fixed (v 2) (v 3) (v 4) (v 5) n S x
  have code : Definable P := by intro β g z x; unfold P Fixed Value; firstOrder
  have v : InModel D ![omegaZ,Moves D X U,Dom D X,Pos D X,Alph D X,natZ 0] := by
    intro i; fin_cases i
    exact m.omega_mem
    exact hx
    exact a.index
    exact positions_in m a.domain
    exact a.domain
    exact natZ_mem m _
  have r := internal_pairs m (m.product (m.product m.omega_mem hx) c.base) (@code) v
  apply (Prepare.both m c.dc (Prepare.requests m r)
    (Prepare.both m c.dc (Prepare.naturals m) (Prepare.pairs m m.omega_mem hx))).refine_of
  rintro _ _ _ H _ _ ⟨b,o,p⟩ n hn S k h ⟨x,e,t⟩
  obtain ⟨y,hy,l⟩ := b _ (p n hn (o hn) S h k) x (pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hn,h⟩,e⟩,_,hn,_,h,rfl,t⟩)
  obtain ⟨_,_,_,_,_,eq,f⟩ := pair_filterPairs.mp l
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact ⟨_,hy,f⟩

theorem choose_job (hr : R ∈ Moves D X U) (hn : n ∈ omegaZ)
    (pres : ∀ i ∈ Dom D X, ∀ t ∈ Pos D X, pair i t ∈ R → Fits (Pos D X) i t (initial D X S)) :
    ∃ T, pair R T ∈ job D X U n := by
  have d := arena c
  have m := c.zf
  obtain ⟨x,hx,A,ha,hit⟩ := common_value c hr hn pres
  let P := fun (_ : Z) (v : Fin 4 → Z) (_ : Z) t => Value (v 0) (v 1) (v 2) t (v 3)
  have code : Definable P := by intro β g i t; unfold P Value; firstOrder
  have v : InModel D ![Alph D X,natZ 0,n,x] := by
    intro i; fin_cases i
    exact d.domain
    exact natZ_mem m _
    exact m.trans _ m.omega_mem hn
    exact m.trans _ c.base hx
  have L := internal_pairs m (m.product d.index (positions_in m d.domain)) (@code) v
  obtain ⟨j,hj,ar⟩ := arity hr
  obtain ⟨k,rfl⟩ := omegaZ_cases hj
  obtain ⟨z,hz⟩ := d.letters
  obtain ⟨T,g,b,_⟩ := extend_all d hr ar L ha (by
    intro i hi
    obtain ⟨t,ht,e,r,f,u,l⟩ := hit _ hi
    have p := as_position m d.domain ((appended (ar.fn e) hz).1)
    exact ⟨_,ht,e,_,hz,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨(d.measure.parts ha).2 hi,p⟩,
      _,f,mem_insert_of_mem _ u,l⟩⟩)
  exact ⟨_,pair_filterPairs.mpr ⟨g,x,hx,fun _ _ _ _ e => (pair_filterPairs.mp (b e)).2⟩⟩

theorem exhaust_entries (w : Witness D (Dom D X) (Alph D X) U H (initial D X S) b f)
    (ready : ∀ n ∈ omegaZ, job D X U n ∈ H) (readable : Reads D X U H) :
    b ⊆ H := by
  obtain ⟨_,e,_,a,o⟩ := read_initial w.start
  intro z hz
  obtain ⟨n,hn,k⟩ := o.2 z hz
  obtain ⟨_,_,T,ht,h,r⟩ := w.fresh (ready n hn)
    (by unfold job filterPairs; exact sep_subset) 0
    (fun _ _ _ _ h _ p => choose_job c h hn p)
  unfold job at h
  obtain ⟨g,p⟩ := pair_filterPairs.mp h
  obtain ⟨x,hx,j⟩ := readable n hn T ht (links_iff.mp g).1.2 p
  obtain ⟨s,hs,v,sub⟩ := r
  obtain ⟨u,_,l,b⟩ := j _ w.index _ hs v
  obtain rfl := (isFunc_iff.mp (mem_sep.mp w.play).2).2.1 a (sub _ l)
  exact (isFunc_iff.mp o.1).2.1 b k ▸ hx

end Enumeration

end
end UniversalDet.TA
