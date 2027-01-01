import Exclusion.Orbit

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B j k x y z a b q r : Z}
set_option maxHeartbeats 1900000

/-- If the common closure is the rank of N, no mixture of strictly earlier
measures indexed by U can give N. The family need only be earlier almost surely. -/
theorem exclude (m : ModelsZF D) (t : Theta D T) (c : Coding.Covers D)
    (ad : AD D) (l : L ∈ T) (w : omegaZ ∈ L)
    (h : r ∈ D) (i : TA.Index (measures D K) T r)
    (less : ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
      (Ketonen D K P Q ↔ ev r P ∈ ev r Q))
    (n : IsMeasure D K N) (u : IsMeasure D L U) (s : X ∈ CountableIn D T)
    (e : ev r N = ⋃₀ X) (b : ∀ j ∈ X, cut D K L T r U j ⊆ ⋃₀ X) :
    NoLimit D K L N U := by
  intro F f q lim
  have a := f.1
  have small : AE U fun x => ev r (ev F x) ∈ ⋃₀ X := by
    rw [← e]
    exact q.mono u fun x v d => (less _ _ (f.atIndex v) n).mp d
  obtain ⟨j,d,k⟩ := one_level m u s t.1 (by model) small
  have p := (countable_parts s).2 d
  obtain ⟨G,g,v⟩ := coded m u n i h (m.trans _ t.1 p) f k lim
  have a := (cut_spec m t c ad (dom n) l w h u p).2.2 _ g
  rw [v] at a
  have z := b _ d (a (value i.fn (measures_iff.mpr n)))
  rw [e] at z
  exact mem_irrefl _ z

/-- Simultaneous exclusion for two measures. Only an internal index with
the stated range and order law is assumed about the Ketonen order. -/
theorem closure (m : ModelsZF D) (t : Theta D T) (c : Coding.Covers D)
    (ad : AD D) (l : L ∈ T) (w : omegaZ ∈ L)
    (h : r ∈ D) (i : TA.Index (measures D K) T r)
    (onto : ∀ j ∈ T, ∃ N ∈ measures D K, ev r N = j)
    (less : ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
      (Ketonen D K P Q ↔ ev r P ∈ ev r Q))
    (n₀ : IsMeasure D K N₀) (u : IsMeasure D L U) (v : IsMeasure D L V) :
    ∃ N, IsMeasure D K N ∧ Ketonen D K N₀ N ∧
      NoLimit D K L N U ∧ NoLimit D K L N V := by
  have k := dom n₀
  have a := cut_fn m k (dom u) t.1 h u.internal
  have b := cut_fn m k (dom v) t.1 h v.internal
  let f (j : Z) := cut D K L T r U j ∪ cut D K L T r V j
  have p : Fn D f := by
    unfold f
    generalize cut D K L T r U = g at a ⊢
    generalize cut D K L T r V = G at b ⊢
    model
  have grow (j) (q : j ∈ T) : f j ∈ T ∧ j ∈ f j := by
    obtain ⟨a,d,_⟩ := cut_spec m t c ad k l w h u q
    obtain ⟨b,_,_⟩ := cut_spec m t c ad k l w h v q
    refine ⟨?_,mem_union.mpr (.inl d)⟩
    unfold f
    rcases either_union (t.2.1.mem a) (t.2.1.mem b) with z|z <;> rwa [z]
  obtain ⟨S,s,x,y,q⟩ := orbit m t c (value i.fn (measures_iff.mpr n₀)) p grow
  obtain ⟨N,hn,e⟩ := onto _ x
  have n := measures_iff.mp hn
  refine ⟨N,n,(less _ _ n₀ n).mpr (by rwa [e]),?_,?_⟩
  · exact exclude m t c ad l w h i less n u s e fun j d _ z =>
      q j d (mem_union.mpr (.inl z))
  exact exclude m t c ad l w h i less n v s e fun j d _ z =>
    q j d (mem_union.mpr (.inr z))

theorem exclusion (lr : IsLR W D) (ad : AD D) (t : Theta D T)
    (l : L ∈ T) (w : Initial D L)
    (h : r ∈ D) (i : TA.Index (measures D K) T r)
    (onto : ∀ j ∈ T, ∃ N ∈ measures D K, ev r N = j)
    (less : ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
      (Ketonen D K P Q ↔ ev r P ∈ ev r Q))
    (n₀ : IsMeasure D K N₀) (u : IsMeasure D L U) (v : IsMeasure D L V) :
    ∃ N, IsMeasure D K N ∧ Ketonen D K N₀ N ∧
      NoLimit D K L N U ∧ NoLimit D K L N V :=
  closure lr.1.1 t (Support.covers lr) ad l w.1 h i onto less n₀ u v

end
end VerificationMaster.Exclusion
