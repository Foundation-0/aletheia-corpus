module

public import AbcConjecture.Foundations.Spectral.Substitution
import AbcConjecture.Foundations.Spectral.Liouville.Duality

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open SpectralArray

def homogMod1 : Set Flat := {G | G.MonotoneModOne ∧ G.Homog}

theorem exists_net (F : Flat) (hF : F ∈ homogMod1) (L : List (Placed E2)) (δ κ : ℝ) (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → E2) (e : Leg → Λ) (π : E2 → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = axisEnd l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : Placed E2) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.nats ≤ N →
        (∀ G ∈ homogMod1, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          TensorLeModOne ThresholdClass.any (push e (crossingWiresTensor (Fin w))) (kr (pw ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (at' b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : Placed E2 := at' (fun _ : Unit → Unit => (1 : ℚ)) fun _ => 0
  have hone : one.T ≠ 0 := fun h => one_ne_zero (congrFun h fun _ => ())
  have hmem : ∀ i, (one :: L).get i = one ∨ (one :: L).get i ∈ L := fun i => List.mem_cons.1 (List.get_mem _ i)
  have hball : ∀ l, l = one ∨ l ∈ L → ∀ v, ‖l.y v‖ ≤ 1 := by
    rintro l (rfl | hl)
    exacts [fun _ => by simp [one], hL l hl]
  have : Subsingleton ((one :: L).get ⟨0, L.length.succ_pos⟩).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hϱ, hB, h⟩ := Liouville.exists_net_family F hF.1 hF.2 (one :: L).get
    (fun i => hball _ (hmem i)) (i₀ := ⟨0, L.length.succ_pos⟩) hone hδ hκ
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, B, he, hπ, hϱ, hB, fun x N v hx h0 hy hN hn hv =>
    h x N v hx h0 hy hN hn fun G hG hG' hl => hv G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem one hl')
  exact hl i

theorem liouville_nats (F : Flat) (hF : F ∈ homogMod1) (L : List (Placed E2)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) : ∃ C : ℝ, ∀ (x : Placed E2) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.nats ≤ N →
      (∀ G ∈ homogMod1, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.RealApprox x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hϱ, hB, H1⟩ := exists_net F hF L δ (κ / 3) hL hδ (by positivity)
  refine ⟨10 * B + 1, fun x N v s H hx h0 hy hN hn hv ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hle, hY, hb', hw', hval⟩ := H1 x N v hx h0 hy hN hn hv
  have hϱ' : (1 : ℝ) ≤ ϱ := by exact_mod_cast hϱ
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have a1 := ha.move (N := N) (r := κ / 3) hn (pos ∘ π ∘ x.y) (by positivity) fun u => by
    rw [F.eucl]; exact hπ _ (hy u)
  have hε : 0 < min (κ / 3) 1 := by positivity
  have a2 := (PFun.RealApprox.push (π ∘ x.y) (y := pos) a1).pw (hx.push _) hϱ hε
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hX : ∑ _p : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have hne : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      obtain ⟨z, -⟩ := Function.ne_iff.1 h0
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    have h1 : Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) = ϱ * x.nats := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      push_cast
      rw [Real.log_pow, Real.log_prod fun u _ => hne u, Placed.nats]
    rw [sum_const, card_univ, nsmul_eq_mul, h1, ← mul_assoc, mul_comm _ (ϱ : ℝ)]
    exact mul_le_mul hB hn x.natsLe_nats.nonneg hB0
  have hc : 10 * (B * N) ≤ ϱ * ((10 * B + 1) * N) - min (κ / 3) 1 := by
    have h1 : 0 ≤ (10 * B + 1) * N := by positivity
    nlinarith [min_le_right (κ / 3) 1]
  have := F.subst hF.1 pos e he hb hle hX hY hb' (by simpa using hw') hc a2
  rw [Fintype.card_fin] at this
  have h2 : min (κ / 3) 1 ≤ ϱ * (κ / 3 * N) := by
    have h3 : κ / 3 * 1 ≤ κ / 3 * N := by gcongr
    nlinarith [min_le_left (κ / 3) 1]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le hϱ')
  linarith

theorem PlaneMod.liouvilleClass (h : PlaneMod1) : Nonempty LiouvilleClass := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G₀, h1, -, h2⟩ := F₀.germ
  have hK : IsClosed homogMod1 := (isClosed_mod _).inter isClosed_homog
  obtain ⟨F, hF, hmin⟩ := exists_minimal_flat hK ⟨G₀, h2 _ hF₀, h1⟩
  refine ⟨⟨homogMod1, hK, fun _ hG => hG.2, F, hF, hmin, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := liouville_nats F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx h0 hy hN hn hS hv ha => ?_⟩
  obtain ⟨A, hA, -, hE⟩ := Placed.NatsLe.exists_small (T := x.T) (y := x.y) hn
  have := hC (at' (fun z : ∀ u, A u => x.T fun u => z u) x.y) N v _ _ (fun z => hx _) (hE.1.res.ne_zero h0) hy hN
    (by simpa [Placed.nats] using hA) (fun G hG hl => (hv G hG hl).trans_eq (G.congr hE x.y))
    ((ha.realApprox hx hS (half_pos hκ)).restrict A)
  nlinarith

end AbcFoundations
