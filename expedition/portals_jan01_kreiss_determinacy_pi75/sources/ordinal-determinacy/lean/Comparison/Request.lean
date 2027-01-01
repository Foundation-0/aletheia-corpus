import Comparison.Selector

/-! Existential requests on two named arguments. The new relation
keeps all extensions with a valid witness at the new coordinate, or
all extensions with any letter when the request has no witness. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tuples
namespace Control
variable {R S P n k j x y p q r l G : Z}


def Holds (D T x y z : Z) := ∃ a ∈ D, a = pair x y ∧ pair a z ∈ T

def Respond (D Y w z o d T p q i s v : Z) :=
  ∀ x ∈ Y, ∀ y ∈ Y, Eval w z o d p i s x → Eval w z o d q i s y →
    (∃ u ∈ Y, Holds D T x y u) → Holds D T x y v

theorem respond_exists (c : Arena D I Y U) (h : UniqueValues s) (T p q i : Z) :
    ∃ v ∈ Y, Respond D Y omegaZ (natZ 0) (natZ 1) (natZ 2) T p q i s v := by
  by_cases b : ∃ x ∈ Y, ∃ y ∈ Y, evalAt p i s x ∧ evalAt q i s y ∧ ∃ v ∈ Y, Holds D T x y v
  · obtain ⟨x,_,y,_,a,b,v,hv,k⟩ := b
    refine ⟨v,hv,?_⟩
    intro r _ t _ u w _
    obtain rfl := eval_unique h a u
    obtain rfl := eval_unique h b w
    exact k
  obtain ⟨v,hv⟩ := c.letters
  exact ⟨_,hv,fun x hx y hy a c e => (b ⟨x,hx,y,hy,a,c,e⟩).elim⟩

def Responded (D Y P w z o d T p q R i t : Z) :=
  ∃ s ∈ P, pair i s ∈ R ∧ Tuples.Sub s t ∧
    ∃ n ∈ w, ∃ v ∈ Y, pair n v ∈ t ∧ pair n v ∉ s ∧ Respond D Y w z o d T p q i s v

def request (D I Y U T p q : Z) := filterPairs (links D I Y U) fun R S =>
  ∀ i ∈ I, ∀ t ∈ Positions D Y, pair i t ∈ S →
    Responded D Y (Positions D Y) omegaZ (natZ 0) (natZ 1) (natZ 2) T p q R i t

variable (c : Arena D I Y U)
include c

set_option maxHeartbeats 1000000 in
theorem request_ready (ht : T ∈ D) :
    Prepare D (fun _ H => ∀ p ∈ H, p ∈ codes Y → ∀ q ∈ H, q ∈ codes Y →
      request D I Y U T p q ∈ H) := by
  have m := c.zf
  have k := codes_mem m c.domain
  let Q := fun (W : Z) (v : Fin 9 → Z) (a R S : Z) =>
    ∃ p ∈ v 0, ∃ q ∈ v 0, a = pair p q ∧ ∀ i ∈ v 1, ∀ t ∈ v 3, pair i t ∈ S →
      Responded W (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) p q R i t
  have e : Formula3 Q := by
    intro β g a r s
    unfold Q Responded Tuples.Sub Respond Eval Holds
    firstOrder
  let v := ![codes Y,I,Y,Positions D Y,omegaZ,natZ 0,natZ 1,natZ 2,T]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact k
    exact c.index
    exact c.domain
    exact positions_in m c.domain
    exact m.omega_mem
    exact natZ_mem m _
    exact natZ_mem m _
    exact natZ_mem m _
    exact ht
  have h := Prepare.graphs m (m.product k k) (links_mem c) (@e) hv
  apply (Prepare.both m c.dc (Prepare.pairs m k k) h).refine_of
  rintro _ _ _ H _ _ ⟨f,g⟩ p hp r q hq s
  have b := g _ (pair_mem_prod.mpr ⟨r,s⟩) (f _ r hp _ s hq)
  have eq : Q D v (pair p q) = fun R S => ∀ i ∈ I, ∀ t ∈ Positions D Y, pair i t ∈ S →
      Responded D Y (Positions D Y) omegaZ (natZ 0) (natZ 1) (natZ 2) T p q R i t := by
    funext a b
    apply propext
    constructor
    · rintro ⟨_,_,_,_,u,w⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp u
      exact w
    exact fun h => ⟨_,r,_,s,rfl,h⟩
  rw [eq] at b
  exact b

set_option maxHeartbeats 1000000 in
theorem request_exists (ht : T ∈ D) (hp : p ∈ codes Y) (hq : q ∈ codes Y)
    (h : R ∈ moves D I Y U) : ∃ S, pair R S ∈ request D I Y U T p q := by
  have m := c.zf
  have k := codes_mem m c.domain
  have a := positions_in m c.domain
  have code : Definable (α := Fin 10) (fun W v =>
      Responded W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)) := by
    intro β g i t
    unfold Responded Tuples.Sub Respond Eval Holds; firstOrder
  have hv : InModel D ![Y,Positions D Y,omegaZ,natZ 0,natZ 1,natZ 2,T,p,q,R] := by
    intro i; fin_cases i
    exact c.domain
    exact a
    exact m.omega_mem
    exact natZ_mem m _
    exact natZ_mem m _
    exact natZ_mem m _
    exact ht
    exact m.trans _ k hp
    exact m.trans _ k hq
    exact (data h).1
  have l := internal_pairs m (m.product c.index a) (@code) hv
  obtain ⟨n,hn,ar⟩ := arity h
  obtain ⟨n,rfl⟩ := omegaZ_cases hn
  obtain ⟨S,e,t,_⟩ := extend_all c h ar l (mass c h) (by
    intro i hi
    obtain ⟨b,s,hs,r⟩ := mem_sep.mp hi
    have f := ar.fn r
    obtain ⟨v,u,w⟩ := respond_exists c (isFunc_iff.mp f).2.1 T p q i
    obtain ⟨fn,z⟩ := appended f u
    exact ⟨_,hs,r,_,u,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨b,as_position m c.domain fn⟩,
        _,hs,r,z.1,_,hn,_,u,mem_insert _ _,
        fun a => mem_irrefl _ (pair_mem_prod.mp (f.1 a)).1,w⟩⟩)
  exact ⟨_,pair_filterPairs.mpr ⟨e,fun _ _ _ _ r => (pair_filterPairs.mp (t r)).2⟩⟩
end Control

end
end UniversalDet.TA
