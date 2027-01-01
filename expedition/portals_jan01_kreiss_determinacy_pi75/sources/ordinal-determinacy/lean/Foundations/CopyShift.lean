import Foundations.CopyInternal

/-! A shift between the small models is presented by its action on
the internal power set in the host, and by generation of the target.
The host embedding carries that action to an elementary scale. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

structure Shift (Q R D I J : Z) (j : Z → Z) : Prop where
  source : ModelsZFC Q
  host : ModelsZFC R
  target : ModelsZFC D
  lo : I ∈ Q
  mid : I ∈ J
  hi : J ∈ R
  dom : Level omegaZ I
  cod : Lift.Rich R J
  same : ambient Q I = ambient R I
  elem : Elementary (fun _ => False) Q D j
  act : Elementary (fun _ => False) (ambient Q I) (ambient R J) j
  graph : graphOn (ambient Q I) j ∈ R
  fixed : ∀ a ∈ I, j a = a
  support : j I = J
  gen : Generates Q D J j

structure Compatible (Q R P S I : Z) (σ τ : Z → Z) : Prop where
  src : Elementary (fun _ => False) Q P σ
  host : Elementary (fun _ => False) R S τ
  same : ambient P (τ I) = ambient S (τ I)
  agree : ∀ A ∈ ambient Q I, σ A = τ A

namespace Shift
variable (h : Shift Q R D I J j)
include h

theorem inner : I ∈ R := h.host.1.trans _ h.hi h.mid
theorem bound : J ∈ D := h.support ▸ h.elem.maps h.lo
theorem small : I ∈ ambient Q I := small_mem h.lo (fun _ l => l)

theorem copy_map (s : ModelsZF S) (e : Elementary (fun _ => False) R S τ) :
    ∃ k, graphOn (ambient S (τ I)) k ∈ S ∧
      Elementary (fun _ => False) (ambient S (τ I)) (ambient S (τ J)) k ∧
      k (τ I) = τ J ∧ (∀ x ∈ τ I, k x = x) ∧ ∀ A ∈ ambient Q I, k (τ A) = τ (j A) := by
  have a : ambient Q I ∈ R := h.same.symm ▸ h.host.1.power _ h.inner
  have b : ambient R J ∈ R := h.host.1.power _ h.hi
  have l := (encodes_iff e h.host.1.trans s.trans a b h.graph).mp (encode h.act)
  have eq : τ (ambient Q I) = ambient S (τ I) := by
    rw [h.same,power e h.host.1 s h.inner]
  rw [eq,power e h.host.1 s h.hi] at l
  obtain ⟨k,g,t⟩ := decode l
  have y (A) (i : A ∈ ambient Q I) : k (τ A) = τ (j A) := by
    have z := e.entry h.host.1.trans s.trans h.graph (pair_graphOn.mpr ⟨i,rfl⟩)
    rw [g] at z
    exact (pair_graphOn.mp z).2.symm
  refine ⟨_,g ▸ e.maps h.graph,t,(y _ h.small).trans (congrArg _ h.support),?_,y⟩
  have c : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 0, pair x x ∈ v 1) := by firstOrder
  have f : ∀ x ∈ τ I, pair x x ∈ τ (graphOn (ambient Q I) j) :=
    (c.transfer e h.host.1.trans s.trans ![I,graphOn (ambient Q I) j]
      (by intro n; fin_cases n; exact h.inner; exact h.graph)).mp
      (fun _ i => pair_graphOn.mpr ⟨Tower.lower h.source.1 h.lo h.dom.trans i,(h.fixed _ i).symm⟩)
  rw [g] at f
  exact fun _ i => (pair_graphOn.mp (f _ i)).2.symm

theorem scale (p : ModelsZFC P) (s : ModelsZF S) (w : Compatible Q R P S I σ τ) :
    ∃ k, Lift.Scale P (τ I) S (τ J) k ∧ graphOn (ambient P (τ I)) k ∈ S ∧
      ∀ A ∈ ambient Q I, k (σ A) = τ (j A) := by
  obtain ⟨_,g,v,y,f,e⟩ := h.copy_map s w.host
  have i := w.src.maps h.lo
  rw [w.agree _ h.small] at i
  rw [← w.same] at g v
  exact ⟨_,⟨p,s,i,w.host.maps h.hi,(level w.host h.host.1 s.trans h.inner).mp h.dom,
    (level w.host h.host.1 s.trans h.hi).mp h.cod.level,v,y,f⟩,g,
    fun _ a => by rw [w.agree _ a,e _ a]⟩

end Shift
end
end UniversalDet.Foundations.Copy
