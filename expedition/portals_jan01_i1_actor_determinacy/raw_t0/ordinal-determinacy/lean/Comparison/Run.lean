import Comparison.View

/-! Full-history DC for definable policies with access to the raw tape.
A missing reply at a reached position is exposed, never silently
replaced by a claim of a correct infinite play. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Iteration Companion
namespace Tape
variable {q : Z} {k : ℕ}

abbrev Rule (k : ℕ) := Z → (Fin k → Z) → Z → Z → Z → Z → Z → Prop
def Coded (P : Rule k) :=
  ∀ {β : Type} (g : Fin k → β) (n p l r z : β),
    Expressible (fun W v => P W (v ∘ g) (v n) (v p) (v l) (v r) (v z))

def read (P : Rule k) : Binary (Fin (k+6)) := fun W v p z =>
  ∃ n ∈ v 0, ∃ l ∈ W, ∃ r ∈ v 3,
    View (v 1) (v 2) (v 3) (v 4) (v 5) p n l r ∧
      P W (fun j => v j.succ.succ.succ.succ.succ.succ) n p l r z

theorem read_code {P : Rule k} (c : Coded P) : Definable (read P) := by
  intro β g p z
  unfold read View Succ
  firstOrder
  exact c (fun j => some (some (some (g j.succ.succ.succ.succ.succ.succ)))) (some (some none))
    (some (some (some p))) (some none) none (some (some (some z)))

def step (P : Rule k) (D : Z) (v : Fin k → Z) (q : Z) (y : Stream B X) (i : ℕ) :=
  P D v (natZ i) (posZ (prefixAt y i)) (posZ (prefixAt (visible y) i)) (state q y i)

theorem run {P : Rule k} {v : Fin k → Z} (m : ModelsZF D) (dc : DC D)
    (hb : B ∈ D) (hx : X ∈ D) (hq : q ∈ B) (ne : X.Nonempty)
    (c : Coded P) (hv : InModel D v) :
    ∃ y : Stream B X, playZ y ∈ D ∧ ∀ i,
      (∃ z ∈ prod B X, step P D v q y i z) → step P D v q y i (y i).val := by
  let w : Fin (k+6) → Z := Fin.cases omegaZ (Fin.cases (natZ 0)
    (Fin.cases (prod B X) (Fin.cases B (Fin.cases X (Fin.cases q v)))))
  have hp := m.product hb hx
  have hw : InModel D w := Fin.cases m.omega_mem (Fin.cases (natZ_mem m 0)
    (Fin.cases hp (Fin.cases hb (Fin.cases hx (Fin.cases (m.trans _ hb hq) hv)))))
  have hr := internal_pairs m (m.product (positions_in m hp) hp) (read_code (@c)) hw
  obtain ⟨x,a⟩ := ne
  obtain ⟨y,hy,e⟩ := attempt m dc hp ⟨_,pair_mem_prod.mpr ⟨hq,a⟩⟩ hr
  refine ⟨y,hy,?_⟩
  intro i ex
  obtain ⟨z,hz,h⟩ := ex
  have ok := e i ⟨z,hz,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨position m hp _,hz⟩,
    _,natZ_in_omega i,_,posZ_internal m hx (prefixAt (visible y) i),_,state_mem hq y i,
    (view_iff _ _).mpr ⟨rfl,rfl,rfl⟩,h⟩⟩
  obtain ⟨_,n,_,l,_,r,_,u,t⟩ := pair_filterPairs.mp ok
  obtain ⟨rfl,rfl,rfl⟩ := (view_iff (q := q) y i).mp u
  exact t

end Tape

end
end UniversalDet.TA
