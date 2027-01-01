import Comparison.Stop
import Comparison.LeastPoint

/-! Reflection of both kinds of responses and of any conflict.
The input to the response test omits the point being captured. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Cut
variable {R S P n k j x y p q r l G K W E O : Z} {w : Weak.Program D X}

open Tape
variable {u v : Tape.Stream B C} {cut : Weak.Program D (Sets D I)}


def Reply (W ω X B E I i k A z : Z) :=
  ∃ l ∈ W, ∃ r ∈ W, k = pair l r ∧ ∃ q ∈ B, ∃ y ∈ X, z = pair q y ∧
    Offer W ω X E l r A z ∧ (y = I ↔ i = I)

def Possible (W ω X B E I i k A : Z) :=
  ∃ z ∈ W, Reply W ω X B E I i k A z

def Conflict (W ω X B E I zero k A : Z) :=
  Possible W ω X B E I zero k A ∧ Possible W ω X B E I I k A

def reflectsBit (D I X B E K i H : Z) :=
  ∀ k ∈ K, k ∈ H → ∀ A ∈ X, A ∈ H → Possible D omegaZ X B E I i k A →
    ∃ z ∈ H, Reply D omegaZ X B E I i k A z

theorem reflect_bit (m : ModelsZF D) (dc : DC D) (hi : I ∈ D) (hx : X ∈ D)
    (hb : B ∈ D) (he : E ∈ D) (hk : K ∈ D) (t : i ∈ D) :
    Prepare D (fun _ H => reflectsBit D I X B E K i H) := by
  have q : Formula3 (k := 6) (fun W v => Reply W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
    intro β g k A z
    unfold Reply Offer Adjoins
    firstOrder
  have v : InModel D ![omegaZ,X,B,E,I,i] := by
    intro j; fin_cases j
    exact m.omega_mem
    exact hx
    exact hb
    exact he
    exact hi
    exact t
  apply (Prepare.solve m dc hk hx (m.product hb hx) (@q) v).refine_of
  rintro _ _ _ H _ _ p k e kh A a ah ⟨z,_,f⟩
  have yz : z ∈ prod B X := by
    obtain ⟨_,_,_,_,_,_,b,_,x,rfl,_⟩ := f
    exact pair_mem_prod.mpr ⟨b,x⟩
  obtain ⟨y,hy,u⟩ := p _ e kh _ a ah ⟨_,yz,f⟩
  exact ⟨_,(mem_inter.mp hy).1,u⟩

def taken (D I X B E k : Z) := X.sep (Possible D omegaZ X B E I ∅ k)

theorem reflect_conflict (m : ModelsZF D) (hi : I ∈ D) (hx : X ∈ D)
    (hb : B ∈ D) (he : E ∈ D) (hk : K ∈ D) :
    Prepare D (fun _ H => ∀ k ∈ K, k ∈ H → ∀ A ∈ X, Conflict D omegaZ X B E I ∅ k A →
      ∃ A ∈ H ∩ X, Conflict D omegaZ X B E I ∅ k A) := by
  have p : Definable (α := Fin 6) (fun W v => Conflict W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
    intro β g k A
    unfold Conflict Possible Reply Offer Adjoins
    firstOrder
  have v : InModel D ![omegaZ,X,B,E,I,(∅ : Z)] := by
    intro j; fin_cases j
    exact m.omega_mem
    exact hx
    exact hb
    exact he
    exact hi
    exact m.empty
  apply (Prepare.requests m (internal_pairs m (m.product hk hx) (@p) v)).refine_of
  intro _ _ _ H _ _ f k e kh A a c
  obtain ⟨_,uh,y⟩ := f _ kh A (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,a⟩,c⟩)
  obtain ⟨t,g⟩ := pair_filterPairs.mp y
  exact ⟨_,mem_inter.mpr ⟨uh,(pair_mem_prod.mp t).2⟩,g⟩

theorem taken_set (m : ModelsZF D) (hi : I ∈ D) (hx : X ∈ D)
    (hb : B ∈ D) (he : E ∈ D) (hk : K ∈ D) :
    Prepare D (fun _ H => ∀ k ∈ K, k ∈ H → taken D I X B E k ∈ H) := by
  have p : Definable (α := Fin 6) (fun W v => Possible W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
    intro β g k A
    unfold Possible Reply Offer Adjoins
    firstOrder
  have v : InModel D ![omegaZ,X,B,E,I,(∅ : Z)] := by
    intro j; fin_cases j
    exact m.omega_mem
    exact hx
    exact hb
    exact he
    exact hi
    exact m.empty
  exact Prepare.sets m hk hx (@p) v

theorem one_bit (m : ModelsZF D) (hx : X ∈ D) {n : ℕ}
    (hl : IsFunc (natZ n) X l) (hr : r ∈ w.state) (ha : A ∈ X) (ne : I.Nonempty) :
    Possible D omegaZ X w.state w.rule I ∅ (pair l r) A ∨
    Possible D omegaZ X w.state w.rule I I (pair l r) A := by
  obtain ⟨p,_,e⟩ := posZ_onto (Tuples.appended hl ha).1
  obtain ⟨z,hz⟩ := w.total p ⟨r,hr⟩
  obtain ⟨t,u⟩ := mem_sep.mp hz
  rw [e] at u
  have hf := (offer_iff m hx w.instructions hl ha).mpr u
  have hd := m.trans _ (m.product w.states hx) t
  obtain ⟨q,hq,y,hy,rfl⟩ := mem_prod.mp t
  have h (i : Z) (eq : y = I ↔ i = I) :
      Possible D omegaZ X w.state w.rule I i (pair l r) A :=
    ⟨_,hd,_,m.trans _ (positions_in m hx) (Tuples.as_position m hx hl),
      _,m.trans _ w.states hr,rfl,_,hq,_,hy,rfl,hf,eq⟩
  by_cases b : y = I
  · exact Or.inr (h _ (iff_of_true b rfl))
  · exact Or.inl (h _ (iff_of_false b (fun e => by obtain ⟨i,t⟩ := ne; rw [← e] at t; exact notMem_empty _ t)))
end Cut

end
end UniversalDet.TA
