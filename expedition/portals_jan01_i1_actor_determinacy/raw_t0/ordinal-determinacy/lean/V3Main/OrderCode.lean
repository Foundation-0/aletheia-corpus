import V3Main.Weave
import V3Reflection.Oracle
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

namespace Tracks

/-- A total Baire code records the pulled-back strict order, allowing repeated
    values of the enumeration. -/
def mark (M w L F E t : Z) :=
  ∃ i ∈ w, ∃ j ∈ w, ∃ p ∈ M, p = pair i j ∧ pair t p ∈ F ∧
    ∃ a ∈ L, ∃ b ∈ L, pair i a ∈ E ∧ pair j b ∈ E ∧ a ∈ b

def code (M L F E : Z) := filterPairs (prod w₀ w₀) fun t d =>
  (mark M w₀ L F E t ∧ d = natZ 1) ∨ (¬ mark M w₀ L F E t ∧ d = natZ 0)

theorem code_mem (m : ModelsZF M) (l : L ∈ M) (f : F ∈ M) (e : E ∈ M) :
    code M L F E ∈ V3Reflection.reals M := by
  refine word.mpr ⟨?_,by unfold code filterPairs; exact sep_subset,?_⟩
  · let w := fun i : Fin 6 => some (some (some i))
    have y : Expressible (fun M (v : Forcing.Three (Fin 6) → Z) =>
        (mark M (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (some none)) ∧ v none = v (w 4)) ∨
        (¬ mark M (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (some none)) ∧ v none = v (w 5))) := by
      unfold mark; firstOrder
    have a : InModel M ![w₀,L,F,E,natZ 1,natZ 0] := by
      intro i; fin_cases i <;> first | exact m.omega_mem | exact natZ_mem m _ | assumption
    exact Long.filter_in m (m.product m.omega_mem m.omega_mem) y a (fun _ _ _ => Iff.rfl)
  intro t b
  by_cases h : mark M w₀ L F E t
  · refine ⟨natZ 1,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,natZ_in_omega _⟩,.inl ⟨h,rfl⟩⟩,?_⟩
    intro y d
    exact (pair_filterPairs.mp d).2.elim And.right (fun n => (n.1 h).elim)
  · refine ⟨natZ 0,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,natZ_in_omega _⟩,.inr ⟨h,rfl⟩⟩,?_⟩
    intro y d
    exact (pair_filterPairs.mp d).2.elim (fun n => (h n.1).elim) And.right

def orderData (M w F R o i j : Z) :=
  ∃ t ∈ w, ∃ p ∈ M, p = pair i j ∧ pair t p ∈ F ∧ pair t o ∈ R

def matchesData (M w L F R o E : Z) :=
  IsFunc w L E ∧ (∀ a ∈ L, ∃ i ∈ w, pair i a ∈ E) ∧
  ∀ i ∈ w, ∀ j ∈ w, ∀ a ∈ L, ∀ b ∈ L, pair i a ∈ E → pair j b ∈ E →
    (a ∈ b ↔ orderData M w F R o i j)

theorem coding (m : ModelsZF M) (c : Referee.Chart M w₀ F) (s : Approx.Surjects w₀ L E) :
    matchesData M w₀ L F (code M L F E) (natZ 1) E := by
  refine ⟨s.1,s.2,?_⟩
  intro i hi j hj a ha b hb p q
  obtain ⟨all,u⟩ := Referee.chart_full m m.omega_mem c
  have ij := m.ordered (m.trans _ m.omega_mem hi) (m.trans _ m.omega_mem hj)
  constructor
  · intro h
    obtain ⟨t,ht,v⟩ := all _ hi _ hj
    exact ⟨t,ht,_,ij,rfl,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ht,natZ_in_omega _⟩,
      .inl ⟨⟨i,hi,j,hj,_,ij,rfl,v,a,ha,b,hb,p,q,h⟩,rfl⟩⟩⟩
  rintro ⟨t,_,_,_,rfl,d,v⟩
  rcases (pair_filterPairs.mp v).2 with ⟨⟨i',_,j',_,_,_,rfl,d',x,_,y,_,p',q',h⟩,_⟩ | ⟨_,ee⟩
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp (u d d')
    obtain rfl := isFunc_unique s.1 p p'
    obtain rfl := isFunc_unique s.1 q q'
    exact h
  · exact (Nat.one_ne_zero (natZ_inj.mp ee)).elim

theorem comparison (h : a.IsOrdinal) (t : b.IsOrdinal) : a ∈ b ∨ a = b ∨ b ∈ a := by
  rw [← h.toZFSet_rank_eq,← t.toZFSet_rank_eq]
  rcases lt_trichotomy a.rank b.rank with l|l|l
  · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  · exact .inr (.inl (congrArg Ordinal.toZFSet l))
  · exact .inr (.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))

theorem data_unique (o : ∀ a ∈ L, a.IsOrdinal)
    (r : matchesData M w₀ L F R (natZ 1) E) (s : matchesData M w₀ L F R (natZ 1) G) :
    E = G := by
  have same (a) (ha : a ∈ L) : ∀ i ∈ w₀, pair i a ∈ E → pair i a ∈ G := by
    induction a using mem_wf.induction with
    | h a ih =>
      intro i hi e
      obtain ⟨b,g,_⟩ := s.1.2 i hi
      have hb := (pair_mem_prod.mp (s.1.1 g)).2
      rcases comparison (o _ ha) (o _ hb) with l|rfl|l
      · obtain ⟨j,hj,t⟩ := s.2.1 _ ha
        obtain ⟨x,d,_⟩ := r.1.2 j hj
        have hx := (pair_mem_prod.mp (r.1.1 d)).2
        have xa := (r.2.2 j hj i hi x hx a ha d e).mpr ((s.2.2 j hj i hi a ha b hb t g).mp l)
        exact ((mem_irrefl a) (isFunc_unique s.1 (ih x xa hx j hj d) t ▸ xa)).elim
      · exact g
      · obtain ⟨j,hj,t⟩ := r.2.1 _ hb
        have u := (r.2.2 j hj i hi b hb a ha t e).mp l
        exact ((mem_irrefl b) ((s.2.2 j hj i hi b hb b hb (ih b l hb j hj t) g).mpr u)).elim
  ext p
  constructor
  · intro v
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp (r.1.1 v)
    exact same a ha i hi v
  intro v
  obtain ⟨i,hi,a,_,rfl⟩ := mem_prod.mp (s.1.1 v)
  obtain ⟨b,h,_⟩ := r.1.2 i hi
  obtain rfl := isFunc_unique s.1 v (same b (pair_mem_prod.mp (r.1.1 h)).2 i hi h)
  exact h

end Tracks
end
end V3Main
