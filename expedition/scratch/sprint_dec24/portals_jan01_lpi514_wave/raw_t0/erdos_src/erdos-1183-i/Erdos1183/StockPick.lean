import Erdos1183.StockCounts
import Erdos1183.WorldHeader
import Erdos1183.CleanLidStore

/-! Fixed representatives depend only on the exterior geometry. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type*} {R : α → Record} {G : Finset Ray} {A H e c w h q Q : ℕ}
    {M : Finset ℕ} {r : Ray}
variable {o : ℕ} {b : P.phase.Alphabet S J 0} {z : Cut}

def pool (P : World) (S : Finset ℕ) (J i m o k : ℕ) (b : P.phase.Alphabet S J 0) :=
  (P.rays S i).filter (fun r => r.n = m ∧ r.n = r.size P ∧
    P.octave r = o ∧ P.phase.name J 0 (r.point k) = b.val)

theorem mem_pool : r ∈ pool P S J i m o k b ↔
    r.i = i ∧ r.n = m ∧ r.Full P S ∧
    P.octave r = o ∧ P.phase.name J 0 (r.point k) = b.val := by
  rw [pool,mem_filter,mem_rays]
  exact ⟨fun ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ => ⟨h₁,h₃,⟨h₂,h₄⟩,h₅⟩,
    fun ⟨h₁,h₃,h₂,h₅⟩ => ⟨⟨h₁,h₂.toFits⟩,h₃,h₂.exactLen,h₅⟩⟩

def stamp (P : World) (J i m : ℕ) (r : Ray) (j : Fin m) :=
  P.phase.name J (group i+1) (r.point j)

theorem pick_exists (P : World) (J i m : ℕ) (G : Finset Ray) :
    ∃ D ⊆ G, Set.InjOn (stamp P J i m) ↑D ∧
      D.image (stamp P J i m) = G.image (stamp P J i m) := by
  let F := stamp P J i m
  obtain ⟨I,hs,hI,hv⟩ := ((G : Set Ray).surjOn_image F).exists_subset_injOn_image_eq
  lift I to Finset Ray using G.finite_toSet.subset hs
  exact ⟨I,coe_subset.mp hs,hI,coe_injective (by simpa [F] using hv)⟩

def pick (P : World) (J i m : ℕ) (G : Finset Ray) :=
  (pick_exists P J i m G).choose

abbrev batch (P : World) (S : Finset ℕ) (J i m o k : ℕ) (b : P.phase.Alphabet S J 0) :=
  pick P J i m (pool P S J i m o k b)

theorem same {r' : Ray} (ha : stamp P J i m r = stamp P J i m r')
    (hf : epoch P.B J = J) (hj : j < m) :
    P.Sight (exacted J) (group i+1) (r.point j) (r'.point j) := by
  obtain ⟨hh,hx⟩ := (P.phase.positive (Nat.succ_pos (group i))).mp (congrFun ha ⟨j,hj⟩)
  change P.book.W _ (exacted (epoch P.B J)) _ =
    P.book.W _ (exacted (epoch P.B J)) _ at hh
  rw [hf] at hh
  exact ⟨hh,hx⟩

theorem slice (hf : epoch P.B J = J) (hk : k < m)
    (hn : (batch P S J i m o k b).Nonempty) (z : Cut) :
    Slice P S (fun r : Ray => (r,z)) (batch P S J i m o k b) i (exacted J)
      m (2^(o+1)) k (group i+1) := by
  have hh := (pick_exists P J i m (pool P S J i m o k b)).choose_spec
  have hs (r : Ray) (hr : r ∈ batch P S J i m o k b) := mem_pool.mp (hh.1 hr)
  refine ⟨hn,fun r hr => (hs r hr).2.2.1,fun r hr => (hs r hr).1,
    fun r hr => (hs r hr).2.1,?_,hk,?_,?_⟩
  · intro r hr
    exact (P.octave_eq r).trans (by rw [(hs _ hr).2.2.2.1])
  · intro r hr r' hr'
    have hw := P.phase.zero.mp ((hs _ hr).2.2.2.2.trans (hs _ hr').2.2.2.2.symm)
    change P.book.W P.top (exacted (epoch P.B J)) (P.atPos (r.point k)) =
      P.book.W P.top (exacted (epoch P.B J)) (P.atPos (r'.point k)) at hw
    rw [hf] at hw
    exact hw
  · intro r hr r' hr' ha
    apply hh.2.1 hr hr'
    funext j
    exact (ha j j.isLt).ordinary (by rw [hf]) le_rfl
end Stock
end World
end
end Erdos1183
