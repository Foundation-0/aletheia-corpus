import UniversalDet.SearchDomains

/-! Definability of the two verdict tables and the coordinate table.
They use the ordinary forcing translation on actual ground names. -/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet Iteration
local notation "P₂" => ZFSet.pair
variable {M P R o Y g t n y p : Z} {δ : Ord}

def readForm : Form (Fin 3) := .link 1 2 0

def Read (M P R o t p n y : Z) :=
  ∃ i ∈ M, ∃ z ∈ M, Forcing.Trace Collects M o n i ∧ Forcing.Trace Collects M o y z ∧
    Forcing.forces M P R p readForm ![t,i,z]

theorem read_code {α : Type} (P R o t p n y : α) :
    Expressible (fun M v => Read M (v P) (v R) (v o) (v t) (v p) (v n) (v y)) := by
  unfold Read
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply Forcing.trace_code Forcing.collects_code
  apply Expressible.conj
  · apply Forcing.trace_code Forcing.collects_code
  have h := Forcing.forces_code readForm (some (some P)) (some (some R)) (some (some p))
    ![some (some t),some none,none]
  have eq (v : Option (Option α) → Z) :
      v ∘ ![some (some t),some none,none] = ![v (some (some t)),v (some none),v none] := by
    funext i; fin_cases i <;> rfl
  simp only [eq] at h
  exact h

theorem read_iff (m : ModelsZF M) (ho : o ∈ M) (hn : n ∈ M) (hy : y ∈ M) :
    Read M P R o t p n y ↔ Forcing.forces M P R p readForm ![t,check o n,check o y] := by
  have u := Forcing.check_mem m ho hn
  have v := Forcing.check_mem m ho hy
  constructor
  · rintro ⟨i,hi,z,hz,e,f,r⟩
    rwa [← (Forcing.check_iff m ho hn hi).mp e,← (Forcing.check_iff m ho hy hz).mp f]
  · exact fun h => ⟨_,u,_,v,(Forcing.check_iff m ho hn u).mpr rfl,
      (Forcing.check_iff m ho hy v).mpr rfl,h⟩

def ForceTest (φ : Form (Fin 7)) (M P R q t w y g s d b : Z) :=
  Forcing.forces M P R q φ ![t,w,y,g,s,d,b]

theorem forceTest_code {α : Type} (φ : Form (Fin 7)) (p r q t w y g s d b : α) :
    Expressible (fun M v => ForceTest φ M (v p) (v r) (v q)
      (v t) (v w) (v y) (v g) (v s) (v d) (v b)) := by
  have h := Forcing.forces_code φ p r q ![t,w,y,g,s,d,b]
  have eq (v : α → Z) :
      v ∘ ![t,w,y,g,s,d,b] = ![v t,v w,v y,v g,v s,v d,v b] := by
    funext i; fin_cases i <;> rfl
  simpa only [eq,ForceTest] using h

namespace Order
variable (a : Order M P R o Y) (b : Test M Y δ)

def Board (U N P : Z) := prod (prod U N) P

def verdictTest (φ : Form (Fin 7)) (M U N P R w y g s d b z : Z) :=
  ∃ r ∈ U, ∃ t ∈ N, ∃ p ∈ P, ∃ rt ∈ M,
    rt = P₂ r t ∧ z = P₂ rt p ∧ ForceTest φ M P R p t w y g s d b

def verdict (sign : Bool) :=
  (Board a.support a.names P).sep (verdictTest (signed b.φ sign) M a.support a.names P R
    (check o omegaZ) (check o Y) (check o (graphOn Y b.F)) (check o b.S)
    (check o δ.toZFSet) (check o ∅))

theorem verdict_in (sign : Bool) : a.verdict b sign ∈ M := by
  let v := ![a.support,a.names,P,R,check o omegaZ,check o Y,check o (graphOn Y b.F),
    check o b.S,check o δ.toZFSet,check o ∅]
  have hv : InModel M v := by
    have h := b.inside a a.top_mem
    intro i
    fin_cases i
    · exact a.support_mem
    · exact a.names_mem
    · exact a.base.order.conditions
    · exact a.base.order.order
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 5
    · exact h 6
  have ep : Expressible (fun W (u : Option (Fin 10) → Z) =>
      verdictTest (signed b.φ sign) W (u (some 0)) (u (some 1)) (u (some 2))
        (u (some 3)) (u (some 4)) (u (some 5)) (u (some 6)) (u (some 7)) (u (some 8))
        (u (some 9)) (u none)) := by
    unfold verdictTest
    iterate 3 apply Expressible.bounded
    apply Expressible.bound
    apply Expressible.conj
    · apply Expressible.ordered
    apply Expressible.conj
    · apply Expressible.ordered
    apply forceTest_code
  exact ep.sep a.m (a.m.product (a.m.product a.support_mem a.names_mem)
    a.base.order.conditions) v hv

theorem verdict_iff (r : El a.support) (s : Bool) :
    P₂ (P₂ r.val t) p ∈ a.verdict b s ↔ t ∈ a.names ∧ p ∈ P ∧
      Forcing.forces M P R p (signed b.φ s) (b.args o t) := by
  constructor
  · intro h
    obtain ⟨_,_,_,ht,_,hp,_,_,rfl,e,k⟩ := (mem_sep.mp h).2
    obtain ⟨eq,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact ⟨ht,hp,k⟩
  · rintro ⟨ht,hp,k⟩
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨r.property,ht⟩,hp⟩,_,r.property,
      _,ht,_,hp,_,a.m.ordered (a.m.trans _ a.support_mem r.property)
      (a.m.trans _ a.names_mem ht),rfl,rfl,k⟩

def readingTest (M U N P R o ω Y z : Z) :=
  ∃ r ∈ U, ∃ t ∈ N, ∃ p ∈ P, ∃ n ∈ ω, ∃ y ∈ Y, ∃ rt ∈ M, ∃ rtp ∈ M, ∃ rtpn ∈ M,
    rt = P₂ r t ∧ rtp = P₂ rt p ∧ rtpn = P₂ rtp n ∧ z = P₂ rtpn y ∧ Read M P R o t p n y

def reading :=
  (prod (prod (Board a.support a.names P) omegaZ) Y).sep
    (readingTest M a.support a.names P R o omegaZ Y)

theorem reading_in : a.reading ∈ M := by
  let v := ![a.support,a.names,P,R,o,omegaZ,Y]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact a.support_mem
    · exact a.names_mem
    · exact a.base.order.conditions
    · exact a.base.order.order
    · exact a.top_mem
    · exact a.m.omega_mem
    · exact a.inside
  have ep : Expressible (fun W (u : Option (Fin 7) → Z) =>
      readingTest W (u (some 0)) (u (some 1)) (u (some 2)) (u (some 3))
        (u (some 4)) (u (some 5)) (u (some 6)) (u none)) := by
    unfold readingTest
    iterate 5 apply Expressible.bounded
    iterate 3 apply Expressible.bound
    iterate 4
      apply Expressible.conj
      · apply Expressible.ordered
    apply read_code
  exact ep.sep a.m (a.m.product (a.m.product (a.m.product (a.m.product a.support_mem
    a.names_mem) a.base.order.conditions) a.m.omega_mem) a.inside) v hv

theorem reading_iff (r : El a.support) (n : ℕ) (y : El Y) :
    P₂ (P₂ (P₂ (P₂ r.val t) p) (natZ n)) y.val ∈ a.reading ↔
    t ∈ a.names ∧ p ∈ P ∧
      Forcing.forces M P R p readForm ![t,check o (natZ n),check o y.val] := by
  have rel := read_iff (P := P) (R := R) (t := t) (p := p) a.m a.top_mem
    (natZ_mem a.m n) (a.m.trans _ a.inside y.property)
  constructor
  · intro h
    obtain ⟨_,_,_,ht,_,hp,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,e,k⟩ := (mem_sep.mp h).2
    obtain ⟨e1,rfl⟩ := pair_inj.mp e
    obtain ⟨e2,rfl⟩ := pair_inj.mp e1
    obtain ⟨e3,rfl⟩ := pair_inj.mp e2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e3
    exact ⟨ht,hp,rel.mp k⟩
  · rintro ⟨ht,hp,k⟩
    have rt := a.m.ordered (a.m.trans _ a.support_mem r.property) (a.m.trans _ a.names_mem ht)
    have rtp := a.m.ordered rt (a.base.point hp)
    have rtpn := a.m.ordered rtp (natZ_mem a.m n)
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr
      ⟨pair_mem_prod.mpr ⟨r.property,ht⟩,hp⟩,natZ_in_omega n⟩,y.property⟩,
      _,r.property,_,ht,_,hp,_,natZ_in_omega n,_,y.property,_,rt,_,rtp,_,rtpn,
      rfl,rfl,rfl,rfl,rel.mpr k⟩

end Order
end
end UniversalDet.Search.Code.Small
