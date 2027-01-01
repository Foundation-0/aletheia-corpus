import Continuum.PmaxOrder

namespace CanonicalContinuum.Star.Pmax
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open UniversalDet.Search.Code
open CanonicalContinuum.Star CanonicalContinuum.Star.Iterate
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r S : Z}
variable {Φ : Theory}

/-- A rendering of (*) for the displayed Pmax presentation. -/
def Statement (Φ : Theory) (V : Z) :=
  ∃ α P R G, Presentation Φ (LR V) P R ∧ Witness V α P R G

def WithFilter (Φ : Theory) (V : Z) :=
  ∃ α P R G, Presentation Φ (LR V) P R ∧ Witness V α P R G ∧
    ∃ A ∈ space V α.toZFSet, GoodFilter V α.toZFSet A P G

theorem forget (w : WithFilter Φ V) : Statement Φ V := by
  obtain ⟨α,P,R,G,p,z,_⟩ := w
  exact ⟨α,P,R,G,p,z⟩

theorem countable_conditions (s : Presentation Φ (LR V) P R) (m : ModelsZF V) : P ⊆ HC V := by
  intro p k
  obtain ⟨T,a,t,h,l⟩ := (member (model m)).mp ((s.carrier p).mp k).1
  exact (member m).mpr ⟨T,included a,t,h,Gap.enlarge l included⟩

theorem same_order (w : ListsFrom K V ρ) (v : ListsFrom K B ρ)
    (d : Long.CommonData K V) (b : Long.CommonData K B) (s : Presentation Φ (LR V) P R) :
    Presentation Φ (LR B) P R := by
  rw [same_LR v.ground v.outer.1 b,← same_LR w.ground w.outer.1 d]
  exact s

theorem wide (w : ListsFrom K V β) (v : ListsFrom K B β)
    (d : Long.CommonData K V) (b : Long.CommonData K B)
    (a : Next V Ω₀ α) (n : Next V α β) (s : Canonical.ContinuumTwo V)
    (h : Statement Φ V) : Statement Φ B := by
  obtain ⟨i,P,R,G,p,z⟩ := h
  obtain rfl := Rows.next_unique a z.first
  obtain ⟨_,g,_⟩ := Star.wide w v d b n s (countable_conditions p w.outer.1) z
  exact ⟨_,P,R,G,same_order w v d b p,g⟩

theorem both (w : ListsFrom K V ρ) (v : ListsFrom K B ρ)
    (d : Long.CommonData K V) (b : Long.CommonData K B)
    (a : Next V Ω₀ α) (e : α ≤ ρ) (h : WithFilter Φ V) : WithFilter Φ B := by
  obtain ⟨i,P,R,G,p,z,A,j,k⟩ := h
  obtain rfl := Rows.next_unique a z.first
  obtain ⟨_,g,u,r⟩ := Iterate.transfer w v d b e z (countable_conditions p w.outer.1) j k
  exact ⟨_,P,R,G,same_order w v d b p,g,A,u,r⟩

theorem wide_iff (w : ListsFrom K V β) (v : ListsFrom K B β)
    (d : Long.CommonData K V) (b : Long.CommonData K B)
    (a : Next V Ω₀ α) (n : Next V α β) (s : Canonical.ContinuumTwo V) :
    Statement Φ V ↔ Statement Φ B := by
  have x := (w.successor w.ground.omega_mem w.infinite).mpr a
  have e := (n.above w.outer.1 a.mem).le
  have y := (w.successor x.mem e).mpr n
  exact ⟨wide w v d b a n s,wide v w b d ((v.successor v.ground.omega_mem v.infinite).mp x)
    ((v.successor x.mem e).mp y) (Long.keep_two w v a n s)⟩

end
end CanonicalContinuum.Star.Pmax
