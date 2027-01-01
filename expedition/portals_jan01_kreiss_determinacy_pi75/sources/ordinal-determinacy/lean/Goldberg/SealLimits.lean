import Goldberg.LedgerEdge

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

def EdgeStable (D L R : Z) := ∀ {x z y} {f g h : ℕ → Z},
  x ∈ sequences D L → z ∈ Cantor D → y ∈ sequences D L →
  DataLim f x → RealLim g z → DataLim h y →
  (∀ i, pair (pair (f i) (g i)) (h i) ∈ R) → pair (pair x z) y ∈ R

theorem edge_closed (m : ModelsZF D) (dc : DC D) (r : R ∈ D)
    (h : EdgeStable D L R) : ClosedEdges D L R := by
  intro x a z b y c s
  let P := fun i t => SameTo i x (left (left t)) ∧ Prefix (right (left t)) z i ∧
    SameTo i y (right t) ∧ t = pair (pair (left (left t)) (right (left t))) (right t)
  have u : Pred₂ D P := by
    have l := (stream.mp a).1
    have k := (stream.mp c).1
    have w := (mem_powers.mp b).1
    have e := m.empty
    have p : Fn D left := by unfold left; model
    have q : Fn D right := by unfold right; model
    unfold Pred₂ P SameTo Prefix
    generalize left = p' at p ⊢
    generalize right = q' at q ⊢
    repeat' first | apply p.use | apply q.use | modelStep
  obtain ⟨F,_,v,j⟩ := choices m dc r u (by
    intro i t
    obtain ⟨_,_,_,_,_,_,l,p,q,k⟩ := s _ t
    exact ⟨_,l,by simp only [P,left_pair,right_pair,p,q,k,and_self]⟩)
  apply h (f := fun i => left (left (ev F (natZ i))))
    (g := fun i => right (left (ev F (natZ i)))) (h := fun i => right (ev F (natZ i))) a b c
  · intro i t
    obtain ⟨i,rfl⟩ := omegaZ_cases t
    exact ⟨i+1,fun _ l => ((j _ (natZ_in_omega _)).1 _ (natZ_lt.mpr l)).symm⟩
  · intro i t
    obtain ⟨i,rfl⟩ := omegaZ_cases t
    exact ⟨i+1,fun _ l => (j _ (natZ_in_omega _)).2.1 _ (natZ_lt.mpr l)⟩
  · intro i t
    obtain ⟨i,rfl⟩ := omegaZ_cases t
    exact ⟨i+1,fun _ l => ((j _ (natZ_in_omega _)).2.2.1 _ (natZ_lt.mpr l)).symm⟩
  intro i
  exact (j _ (natZ_in_omega i)).2.2.2 ▸ value v (natZ_in_omega i)

end
end VerificationMaster.Goldberg
