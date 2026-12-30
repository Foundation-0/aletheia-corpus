module

public import AbcConjecture.Foundations.Spectral.CrossingUnitTensorsWire
public import AbcConjecture.Foundations.Spectral.Plane

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open SpectralArray

namespace Liouville

theorem exists_finite_net {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → E2) (e : Leg → Λ) (π : E2 → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = axisEnd l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, hts, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E2) 1) hκ
  set S : Finset E2 := ht.toFinset ∪ univ.image axisEnd
  let e : Leg → S := fun l => ⟨axisEnd l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have hnear : ∀ p : E2, ∃ q : S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q : E2)‖ ≤ 1 := fun p => by
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (hts hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using hnear
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩

theorem axisEnd_injective : Function.Injective axisEnd := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p : E2 => p 0) h
  have h1 := congrArg (fun p : E2 => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [axisEnd]

theorem dist_sq_axisEnd (b c : Bool) : dist (axisEnd (0, b)) (axisEnd (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [axisEnd, Real.dist_eq] <;> norm_num

variable {Λ : Type} {pos : Λ → E2} {e : Leg → Λ}

def OffAxes (e : Leg → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem offAxes_side (he : ∀ l, pos (e l) = axisEnd l) (b c : Bool) : OffAxes e (e (0, b)) (e (1, c)) := by
  have hinj : ∀ l l', e l = e l' → l = l' := fun l l' h => axisEnd_injective (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)

theorem axes_le (he : ∀ l, pos (e l) = axisEnd l) (f : PFun Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, OffAxes e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ 128 * s ^ 2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.d_nonneg ..) (h _ _ (offAxes_side he b c)) 2
    rwa [mul_pow, he, he, dist_sq_axisEnd, mul_comm] at h1
  have hq := f.quad (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.d_comm (e (1, true)) (e (0, false)), f.d_comm (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem val_wires_le_sum_dist_mul_log (f : PFun Λ) (e : Leg → Λ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (at' (crossingWiresTensor Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have h : Res (crossingWiresTensor Q) (wireSystem (fun (i : Fin 2) b => ((i, !b) : Leg)) fun _ => Q) :=
    Res.sub' (fun _ x _ => x) fun _ => by simp [crossingWiresTensor, wireSystem]
  refine (f.res h e).trans_eq ?_
  rw [f.wireSystem, sum_mul]
  rfl

theorem three_cases (F : Flat) {ι : Type} (l : ι → Placed E2) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ : ℝ}
    (hκ : 0 < κ) (hκδ : ∀ i, 4 * (κ * (l i).nats) ≤ δ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → E2) (e : Leg → Λ)
      (π : E2 → Λ), (∀ l, pos (e l) = axisEnd l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : Placed E2) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.nats ≤ N →
        (∀ G : Flat, G.MonotoneModOne → G.Homog → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : PFun Λ, f.MonotoneModOne → (∀ p q, OffAxes e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (at' (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤ f.val (at' (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (at' x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hret⟩ := retraction κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN hv f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := hret Λ pos e he _ f hf hd h1.le
  have below : ∀ (z : Placed E2) (M : ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.nats ≤ M →
      G.val z ≤ f.val (at' z.T (π ∘ z.y)) + 2 * κ * M := fun z M hz hM => by
    have hn := z.natsLe_nats.mono hM
    have a := hle (at' z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.move_nats (x := at' z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.eucl, dist_comm]; exact (hπ _ (hz u)).1
    have c : G.val z ≤ f.val (at' z.T (π ∘ z.y)) + κ * M + κ * M := b.trans (add_le_add_left a _)
    linarith
  have hGl : ∀ i, G.val (l i) ≤ F.val (l i) + δ := fun i => by
    have a : F.val (at' (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).nats :=
      F.move_nats (l i).natsLe_nats (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.eucl]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, hκδ i]
  linarith [hv G hG hG' hGl, below x N hx hN]

end Liouville

end AbcFoundations
