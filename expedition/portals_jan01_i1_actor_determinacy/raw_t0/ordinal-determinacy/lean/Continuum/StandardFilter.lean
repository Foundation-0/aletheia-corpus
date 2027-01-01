import Continuum.RealGround

namespace CanonicalContinuum.Star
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

def Standard (M : Z) (α : Ord) (P G : Z) :=
  ∃ A ∈ space M α.toZFSet, ∃ φ : Form (Fin 3), ∀ p ∈ P,
    p ∈ G ↔ Holds (hereditary M α.toZFSet) φ ![p,A,α.toZFSet]

theorem separate (m : ModelsZF M) (u : H ∈ M) (a : A ∈ M) (b : I ∈ M)
    (p : P ∈ M) (g : G ⊆ P) (φ : Form (Fin 3))
    (r : ∀ x ∈ P, x ∈ G ↔ Holds H φ ![x,A,I]) : G ∈ M := by
  let v := ![H,A,I]
  let j : Fin 3 → Option (Fin 3) := ![none,some 1,some 2]
  let ψ := Limit.relativize (some (0 : Fin 3)) j φ
  have q : G = P.sep (fun x => Holds M ψ (bindVar x v)) := by
    ext x
    rw [mem_sep,Limit.sat_relativize (fun _ k => m.trans _ u k) φ _ _ _ (show
      bindVar x v (some 0) = H from rfl)]
    have e : bindVar x v ∘ j = ![x,A,I] := by funext i; fin_cases i <;> rfl
    rw [e]
    exact ⟨fun h => ⟨g h,(r x (g h)).mp h⟩,fun h => (r x h.1).mpr h.2⟩
  rw [q]
  exact (pure_expr ψ id).sep m p v (by intro i; fin_cases i; exact u; exact a; exact b)

theorem standard_ground (w : ListsFrom K V ρ) (d : Long.CommonData K V) (e : α ≤ ρ)
    (z : Witness V α P R G) (s : Standard V α P G) : G ∈ K := by
  obtain ⟨A,a,φ,h⟩ := s
  rw [subsets w e] at a
  rw [same w e] at h
  have i := (Reflection.Bounds.below w e).1
  have p := z.base.order.conditions
  rw [same_LR w.ground w.outer.1 d] at p
  exact separate w.ground (hereditary_mem w.ground i) (in_space.mp a).2 i
    (included p) (fun _ k => z.generic.cond _ k) φ h

theorem standard_transfer (w : ListsFrom K V ρ) (v : ListsFrom K B ρ)
    (d : Long.CommonData K V) (b : Long.CommonData K B) (e : α ≤ ρ)
    (z : Witness V α P R G) (s : Standard V α P G) :
    Witness B α P R G ∧ Standard B α P G := by
  refine ⟨transport w v d b e z (v.sub (standard_ground w d e z s)),?_⟩
  unfold Standard
  rw [subsets v e,← subsets w e,← common w v e]
  exact s

theorem short_ground (w : ListsFrom K V ρ) (d : Long.CommonData K V)
    (z : Witness V α P R G) (s : Lists V Κ P) : G ∈ K := by
  have p := z.base.order.conditions
  rw [same_LR w.ground w.outer.1 d] at p
  exact w.sets z.filter (fun _ k => w.ground.trans _ (included p) (z.generic.cond _ k))
    (s.adjust (fun _ k => k) (fun _ k => z.generic.cond _ k))

end
end CanonicalContinuum.Star
