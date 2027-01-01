import Intrinsic.TraceStart

/-! Specialize the digit jobs from Comparison.Freeze to a paired
index. The digit is always drawn from its second component. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Forcing Companion
open TA.Tuples
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

namespace FirstPlay
variable {R S P e n x : Z}

open Enumeration (Pos Alph Value Fixed possibles)
variable (c : Setup D I X U)
include c

theorem possible_mem (hr : R ∈ Moves D I X U) (hn : n ∈ omegaZ) :
    possibles (Base D I X) (Pos D X) (Alph D X) X (natZ 0) R n ∈ D := by
  have a := arena c
  have m := c.zf
  have p : Definable (α := Fin 5) (fun _ v i x =>
    ∃ t ∈ v 0, pair i t ∈ v 1 ∧ Value (v 2) (v 3) (v 4) t x) := by
    intro β g i x; unfold Value; firstOrder
  have v : InModel D ![Pos D X,R,Alph D X,natZ 0,n] := by
    intro i; fin_cases i
    exact positions_in m a.domain
    exact (data hr).1
    exact a.domain
    exact natZ_mem m _
    exact m.trans _ m.omega_mem hn
  exact internal_pairs m (m.product a.index c.base) (@p) v

theorem common_value (hr : R ∈ Moves D I X U) (hn : n ∈ omegaZ)
    (pres : ∀ i ∈ Base D I X, ∀ t ∈ Pos D X, pair i t ∈ R → Fits (Pos D X) i t (initial D I X)) :
    ∃ x ∈ X, ∃ A ∈ U, ∀ i ∈ A, ∃ t ∈ Pos D X, pair i t ∈ R ∧ Value (Alph D X) (natZ 0) n t x := by
  let L := possibles (Base D I X) (Pos D X) (Alph D X) X (natZ 0) R n
  have f := mass (arena c) hr
  have hit : ∀ i ∈ I, ∀ s ∈ CountableIn D X,
      pair i s ∈ projection (Base D I X) (Pos D X) R → ∃ x ∈ s, pair (pair i s) x ∈ L := by
    intro i _ s hs h
    obtain ⟨hi,t,ht,p⟩ := mem_sep.mp h
    obtain ⟨e,he,k,g,_⟩ := read_initial (pres _ hi t ht p)
    obtain ⟨x,r,b⟩ := (isFunc_iff.mp g).2.2 _ hn
    exact ⟨_,r,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,(countable_parts hs).2 r⟩,
      _,ht,p,_,he,k,b⟩⟩
  obtain ⟨x,hx,t⟩ := regressive c (possible_mem c hr hn) f hit
  refine ⟨x,hx,_,t,?_⟩
  intro i hi
  have k := (mem_sep.mp hi).2
  unfold possibles at k
  exact (pair_filterPairs.mp k).2

def job (D I X U n : Z) := filterPairs (Links D I X U) fun _ S =>
  ∃ x ∈ X, Fixed (Base D I X) (Pos D X) (Alph D X) (natZ 0) n S x

theorem job_ready :
    Prepare D (fun _ H => ∀ n ∈ omegaZ, job D I X U n ∈ H) := by
  have m := c.zf
  have a := arena c
  have code : Formula3 (k := 5) (fun _ v n _ S =>
      ∃ x ∈ v 0, Fixed (v 1) (v 2) (v 3) (v 4) n S x) := by
    intro β g n r s; unfold Fixed Value; firstOrder
  have v : InModel D ![X,Base D I X,Pos D X,Alph D X,natZ 0] := by
    intro i; fin_cases i
    exact c.base
    exact a.index
    exact positions_in m a.domain
    exact a.domain
    exact natZ_mem m _
  apply (Prepare.both m c.dc (Prepare.naturals m)
    (Prepare.graphs m m.omega_mem (links_mem a) (@code) v)).refine_of
  exact fun _ _ _ _ _ _ h n k => h.2 _ k (h.1 k)

def Reads (D I X U H : Z) :=
  ∀ n ∈ omegaZ, ∀ S ∈ H, S ∈ Moves D I X U →
    (∃ x ∈ X, Fixed (Base D I X) (Pos D X) (Alph D X) (natZ 0) n S x) →
    ∃ x ∈ H, Fixed (Base D I X) (Pos D X) (Alph D X) (natZ 0) n S x

theorem read_ready : Prepare D (fun _ H => Reads D I X U H) := by
  have m := c.zf
  have a := arena c
  have hx := moves_mem a
  let P := fun (_ : Z) (v : Fin 6 → Z) z x =>
    ∃ n ∈ v 0, ∃ S ∈ v 1, z = pair n S ∧ Fixed (v 2) (v 3) (v 4) (v 5) n S x
  have code : Definable P := by intro β g z x; unfold P Fixed Value; firstOrder
  have v : InModel D ![omegaZ,Moves D I X U,Base D I X,Pos D X,Alph D X,natZ 0] := by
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

theorem choose_job (hr : R ∈ Moves D I X U) (hn : n ∈ omegaZ)
    (pres : ∀ i ∈ Base D I X, ∀ t ∈ Pos D X, pair i t ∈ R → Fits (Pos D X) i t (initial D I X)) :
    ∃ T, pair R T ∈ job D I X U n := by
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

theorem exhaust_entries (w : Tuples.Witness D (Base D I X) (Alph D X) U H (initial D I X) (pair a b) f)
    (ready : ∀ n ∈ omegaZ, job D I X U n ∈ H) (readable : Reads D I X U H) :
    b ⊆ H := by
  obtain ⟨e,_,entry,o⟩ := read_initial w.start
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
  obtain rfl := (isFunc_iff.mp (mem_sep.mp w.play).2).2.1 entry (sub _ l)
  exact (isFunc_iff.mp o.1).2.1 b k ▸ hx


end FirstPlay

end
end UniversalDet.Intrinsic
