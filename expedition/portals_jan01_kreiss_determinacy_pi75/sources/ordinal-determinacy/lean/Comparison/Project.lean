import Comparison.Families

/-! Projection requirements for every positive set in the hull. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

def restrictTo (I P A R : Z) :=
  ∀ i ∈ I, ∀ t ∈ P, pair i t ∈ R → i ∈ A

def projectJob (D I Y U A : Z) := filterPairs (links D I Y U)
  fun _ S => restrictTo I (Positions D Y) A S

theorem project_jobs (c : Arena D I Y U) :
    Prepare D (fun _ H => ∀ A ∈ U, A ∈ H → projectJob D I Y U A ∈ H) := by
  have p : Formula3 (k := 2) (fun _ v a _ S => restrictTo (v 0) (v 1) a S) := by
    intro β g a r s; unfold restrictTo; firstOrder
  have v : InModel D ![I,Positions D Y] := by
    intro i; fin_cases i; exact c.index; exact positions_in c.zf c.domain
  exact Prepare.graphs c.zf c.measure.internal (links_mem c) (@p) v

theorem restrict_exists (c : Arena D I Y U) (r : R ∈ moves D I Y U) (ha : A ∈ U) :
    ∃ S, pair R S ∈ projectJob D I Y U A := by
  obtain ⟨n,hn,ar⟩ := arity r
  obtain ⟨k,rfl⟩ := omegaZ_cases hn
  obtain ⟨x,hx⟩ := c.letters
  have l := c.zf.product (c.measure.parts ha).1 (positions_in c.zf c.domain)
  obtain ⟨S,g,b,_⟩ := extend_all c r ar l (c.measure.inter _ (mass c r) _ ha) (by
    intro i hi
    obtain ⟨m,a⟩ := mem_inter.mp hi
    obtain ⟨_,t,h,e⟩ := mem_sep.mp m
    exact ⟨_,h,e,_,hx,pair_mem_prod.mpr ⟨a,as_position c.zf c.domain ((appended (ar.fn e) hx).1)⟩⟩)
  exact ⟨S,pair_filterPairs.mpr ⟨g,fun _ _ _ _ e => (pair_mem_prod.mp (b e)).1⟩⟩

def Covers (U H b : Z) := ∀ A ∈ H, A ∈ U → b ∈ A

theorem projected (d : Arena D I Y U) (v : Witness D I Y U H A b f)
    (jobs : ∀ S ∈ U, S ∈ H → projectJob D I Y U S ∈ H) : Covers U H b := by
  intro S hs h
  obtain ⟨_,_,_,_,e,_,ht,k,_⟩ := v.fresh (jobs _ h hs)
    (by unfold projectJob filterPairs; exact sep_subset) 0
    (fun _ _ _ _ r _ _ => restrict_exists d r h)
  unfold projectJob at e
  exact (pair_filterPairs.mp e).2 _ v.index _ ht k

def Achieves (D I Y U H : Z) := ∀ A ∈ H, A ∈ moves D I Y U →
    ∃ b f, Witness D I Y U H A b f ∧ Covers U H b

theorem achieves_for (d : Arena D I Y U)
    {w : Weak.Program D (moves D I Y U)} (win : w.Wins .second (game D I Y U)) :
    Prepare D (fun _ H => Achieves D I Y U H) := by
  apply (Prepare.both d.zf d.dc (service_for d win) (project_jobs d)).refine_of
  rintro _ _ _ H _ _ ⟨h,k⟩ A a p
  obtain ⟨b,f,v⟩ := h A a p
  exact ⟨_,_,v,projected d v k⟩

theorem achieves (d : Arena D I Y U) (ta : Weak.Universal D) :
    Prepare D (fun _ H => Achieves D I Y U H) := by
  obtain ⟨w,win⟩ := nonempty_wins d ta
  exact achieves_for d win

end Tuples

end
end UniversalDet.TA
