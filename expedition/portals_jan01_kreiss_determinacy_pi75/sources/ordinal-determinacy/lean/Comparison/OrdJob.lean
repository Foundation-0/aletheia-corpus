import Comparison.OrdMin

/-! Schedule all ordinal constraints. Name the two-argument operation
giving the minima graph from the coordinate and the input relation. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tuples
namespace Control
variable {R S P n k j x y p q r l G : Z}


def FromMinimum (P G z n R i t : Z) :=
  ∃ s ∈ P, pair i s ∈ R ∧ Sub s t ∧
    ∃ k ∈ G, Low P G z R n i k ∧ Value G z n s k

def lock (D I Y U G n : Z) := filterPairs (links D I Y U) fun R S =>
  ∀ i ∈ I, ∀ t ∈ Positions D Y, pair i t ∈ S →
    FromMinimum (Positions D Y) G ∅ n R i t

variable (c : Arena D I Y U) (g : Bound D Y G)
include c g

theorem lock_ready : Prepare D (fun _ H => ∀ n ∈ omegaZ, lock D I Y U G n ∈ H) := by
  have m := c.zf
  have p : Formula3 (k := 4) (fun _ v n R S =>
      ∀ i ∈ v 0, ∀ t ∈ v 1, pair i t ∈ S → FromMinimum (v 1) (v 2) (v 3) n R i t) := by
    intro β j n r s; unfold FromMinimum Tuples.Sub Low Seen Value; firstOrder
  have v : InModel D ![I,Positions D Y,G,∅] := by
    intro i; fin_cases i
    exact c.index
    exact positions_in m c.domain
    exact g.old
    exact m.empty
  apply (Prepare.both m c.dc (Prepare.naturals m)
    (Prepare.graphs m m.omega_mem (links_mem c) (@p) v)).refine_of
  exact fun _ _ _ _ _ _ h n k => h.2 _ k (h.1 k)

theorem lock_exists (hn : n ∈ omegaZ) (h : R ∈ moves D I Y U) :
    ∃ S, pair R S ∈ lock D I Y U G n := by
  have m := c.zf
  have hp := positions_in m c.domain
  have p : Definable (α := Fin 5) (fun _ v => FromMinimum (v 0) (v 1) (v 2) (v 3) (v 4)) := by
    intro β j x y; unfold FromMinimum Tuples.Sub Low Seen Value; firstOrder
  have v : InModel D ![Positions D Y,G,∅,n,R] := by
    intro i; fin_cases i; exact hp; exact g.old; exact m.empty
    exact m.trans _ m.omega_mem hn
    exact (data h).1
  have l := internal_pairs m (m.product c.index hp) (@p) v
  obtain ⟨a,ha,b⟩ := arity h
  obtain ⟨u,rfl⟩ := omegaZ_cases ha
  obtain ⟨x,hx⟩ := c.letters
  obtain ⟨S,e,t,_⟩ := extend_all c h b l (mass c h) (by
    intro i hi
    obtain ⟨s,hs,r,k,hk,d,f⟩ := minimizing (n := n) g hi
    unfold minima at d
    obtain ⟨fn,z⟩ := appended (b.fn r) hx
    exact ⟨_,hs,r,_,hx,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨(mem_sep.mp hi).1,as_position m c.domain fn⟩,
        _,hs,r,z.1,_,hk,(pair_filterPairs.mp d).2,f⟩⟩)
  exact ⟨_,pair_filterPairs.mpr ⟨e,fun _ _ _ _ r => (pair_filterPairs.mp (t r)).2⟩⟩

theorem minima_ready : Prepare D (fun _ H => ∀ n ∈ omegaZ, ∀ R ∈ H, R ∈ moves D I Y U →
    minima I (Positions D Y) G R n ∈ H) := by
  have m := c.zf
  have hp := positions_in m c.domain
  have hx := moves_mem c
  let Q := fun (_ : Z) (v : Fin 5 → Z) p i k =>
    ∃ n ∈ v 0, ∃ R ∈ v 1, p = pair n R ∧ Low (v 2) (v 3) (v 4) R n i k
  have code : Formula3 Q := by intro β j p i k; unfold Q Low Seen Value; firstOrder
  let v := ![omegaZ,moves D I Y U,Positions D Y,G,∅]
  have hv : InModel D v := by
    intro i; fin_cases i; exact m.omega_mem; exact hx; exact hp; exact g.old; exact m.empty
  have h := Prepare.graphs m (m.product m.omega_mem hx) (m.product c.index g.old) (@code) hv
  apply (Prepare.both m c.dc h
    (Prepare.both m c.dc (Prepare.naturals m) (Prepare.pairs m m.omega_mem hx))).refine_of
  rintro _ _ _ H _ _ ⟨b,o,p⟩ n hn R rh r
  have l := b _ (pair_mem_prod.mpr ⟨hn,r⟩) (p _ hn (o hn) _ r rh)
  have eq : Q D v (pair n R) = Low (Positions D Y) G ∅ R n := by
    funext i k
    apply propext
    constructor
    · rintro ⟨_,_,_,_,t,e⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp t
      exact e
    exact fun k => ⟨_,hn,_,r,rfl,k⟩
  rw [eq] at l
  exact l

def Reads (D I Y U G H : Z) :=
  (∀ n ∈ omegaZ, lock D I Y U G n ∈ H) ∧
    ∀ n ∈ omegaZ, ∀ R ∈ H, R ∈ moves D I Y U → minima I (Positions D Y) G R n ∈ H

theorem read_coord (v : Witness D I Y U H A b f) (u : Reads D I Y U G H)
    (hn : n ∈ omegaZ) (hz : z ∈ G) (atZ : pair n z ∈ f) :
    ∃ F ∈ H, IsFunc I G F ∧ pair b z ∈ F := by
  obtain ⟨k,rfl⟩ := omegaZ_cases hn
  obtain ⟨r,le,R,rh,h,ar,_,S,_,_,⟨t,ht,e,sub⟩,q⟩ :=
    v.visits _ (u.1 _ hn) (by unfold lock filterPairs; exact sep_subset) (k+1)
  have entry := q (lock_exists c g hn h)
  unfold lock at entry
  obtain ⟨s,_,i,w,y,hy,low,val⟩ := (pair_filterPairs.mp entry).2 _ v.index t ht e
  have fn := ar.fn i
  obtain ⟨a,p,_⟩ := fn.2 _ (natZ_lt.mpr le)
  have eq := (isFunc_iff.mp (mem_sep.mp v.play).2).2.1 (sub _ (w _ p)) atZ
  subst a
  have q' := val.resolve_right (fun t => t.2 ⟨_,hz,p⟩)
  obtain rfl := (isFunc_iff.mp fn).2.1 p q'
  exact ⟨_,u.2 _ hn _ rh h,minima_fn g,
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨v.index,hy⟩,low⟩⟩
end Control

end
end UniversalDet.TA
