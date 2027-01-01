import Erdos1183.WorldAnchor
import Erdos1183.SieveRows
import Erdos1183.Menu

/-! Count readings at a fixed anchor. -/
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
open Word.Layout.Rows

variable {z : Cut}
    (v : Slice P S (fun r : Ray => (r,z)) G i e m w k (group i+1))

def tape (P : World) (e k m : ℕ) (z : Cut) :=
  stream (P.book.W P.top e) (tick (n := m) k)
    (P.center (fun r : Ray => (r,z)) k) (step (fun r : Ray => (r,z)))

def fast (P : World) (l : ℕ) (r : Ray) :=
  ((P.atPos r.x) % ((channels l).period:ℤ),(r.d:ℤ) % ((channels l).period:ℤ))

theorem few_fast (P : World) (l : ℕ) (G : Finset Ray) :
    Few G (fast P l) ((channels l).period * (channels l).period) := by
  have hh := (valid l).positive
  exact (Layout.few_residue (fun r : Ray => P.atPos r.x) hh).pair
    (Layout.few_residue (fun r : Ray => (r.d:ℤ)) hh)

include v
theorem count {D : Finset Ray} (hd : D ⊆ G) (hc : Few D (tape P e k m z) q) :
    D.card ≤ q * ((channels (group i+1)).period * (channels (group i+1)).period) := by
  suffices Few D id (q * ((channels (group i+1)).period * (channels (group i+1)).period)) by
    simpa using this.card
  apply (hc.pair (few_fast P _ D)).of_fibers
  intro x hx y hy he
  obtain ⟨hs,hf⟩ := Prod.mk.inj he
  obtain ⟨hx₀,hx₁⟩ := Prod.mk.inj hf
  refine v.unique x (hd hx) y (hd hy) ?_
  intro j hj
  have hw := congrFun hs ⟨j,hj⟩
  unfold tape at hw
  rw [at_tick,at_tick] at hw
  refine Sight.of_residues hw ?_
  change Int.ModEq _ (x.place P j) (y.place P j)
  rw [Ray.at_eq,Ray.at_eq]
  exact Int.ModEq.add hx₀ (Int.ModEq.mul_left _ hx₁)

theorem total :
    Few G (tape P e k m z) (factor P.book i w *
      freshOverhead P.book (back i) e i (border i) (pad i) m) := by
  have hh := (v.rows G Subset.rfl).anchored v.tier_step
  rwa [Fintype.card_fin] at hh

def witness (P : World) (i : ℕ) (r : Ray) (b : ℕ × (ℕ ⊕ ℕ)) : Prop :=
  match b.2 with
  | Sum.inl y => b.1 ≠ y ∧ P.coarse i (r.point b.1) = P.coarse i (r.point y)
  | Sum.inr y => P.coarse i (r.point b.1) = P.coarse i y

omit v in
theorem has_witness (h : ¬ Sieve.clean (P.coarse i) r.point M T) :
    ∃ y ∈ M ×ˢ (M.disjSum T), witness P i r y := by
  by_cases hh : Set.InjOn (P.coarse i ∘ r.point) ↑M
  · have hn : ¬ (∀ j ∈ M, ∀ x ∈ T, P.coarse i (r.point j) ≠ P.coarse i x) :=
      fun h' => h ⟨hh,h'⟩
    push Not at hn
    obtain ⟨j,hj,x,hx,he⟩ := hn
    exact ⟨(j,.inr x),mem_product.mpr ⟨hj,inr_mem_disjSum.mpr hx⟩,he⟩
  unfold Set.InjOn at hh
  push Not at hh
  obtain ⟨j,hj,x,hx,he,hne⟩ := hh
  exact ⟨(j,.inl x),mem_product.mpr ⟨hj,inl_mem_disjSum.mpr hx⟩,hne,he⟩

theorem rejected (hm : M ⊆ range m) (hk : k ∉ M) (T : Finset ℕ)
    {D : Finset Ray} (hd : D ⊆ G)
    (hb : ∀ r ∈ D, ¬ Sieve.clean (P.coarse i) r.point M T) :
    Few D (tape P e k m z) (M.card*(M.card + T.card) *
        repeatCost P.book (back i) e i (border i) (pad i) m) := by
  rw [← card_disjSum M T,← card_product]
  apply few_cases _ (witness P i) (fun r hr => has_witness (hb _ hr))
  rintro ⟨j,x⟩ hh' D' he hh
  obtain ⟨hj,hx⟩ := mem_product.mp hh'
  let a : Fin m := ⟨j,mem_range.mp (hm hj)⟩
  have hb := v.rows _ (he.trans hd)
  cases x with
  | inl x =>
    rcases D'.eq_empty_or_nonempty with h₀|⟨r,hr⟩
    · exact ⟨∅,by simp,by simp [h₀]⟩
    let b : Fin m := ⟨x,mem_range.mp (hm (inl_mem_disjSum.mp hx))⟩
    have hjx : j ≠ x := (hh _ hr).1
    have ht : tick k a ≠ tick k b := fun h => hjx (congrArg Fin.val (tick_inj _ _ h))
    have ha := hb.repeated ht (fun y hy => by
      rw [at_tick,at_tick]
      exact (hh _ hy).2)
    rw [Fintype.card_fin] at ha
    exact ha.mono (le_max_left ..)
  | inr x =>
    have ht : tick k a ≠ 0 := by
      have hn : j ≠ k := fun h => hk (h ▸ hj)
      simp only [tick,a]
      omega
    have ha := hb.extra_main ht (fun y hy y' hy' => by
      dsimp only
      rw [at_tick,at_tick]
      exact Eq.trans (show P.coarse i (y.point j) = P.coarse i x from hh _ hy)
        (Eq.symm (hh _ hy')))
    rw [Fintype.card_fin] at ha
    exact ha.mono (le_max_right ..)
end Stock
end World
end
end Erdos1183
