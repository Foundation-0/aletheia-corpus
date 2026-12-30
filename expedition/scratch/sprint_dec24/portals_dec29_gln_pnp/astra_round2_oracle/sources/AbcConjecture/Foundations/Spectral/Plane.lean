module

public import AbcConjecture.Foundations.Spectral.Blowup
public import AbcConjecture.Foundations.Spectral.GeodesicHull
import AbcConjecture.Foundations.Spectral.Plane.Tripod
import AbcConjecture.Foundations.Spectral.Plane.Strainer

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

theorem NonTree.plane {O : ThresholdClass} (h : NonTree O) : PlaneMod O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.hull_mod hF
  refine Plane.plane_of_angle (fun hno => hlt.not_ge ?_) hG
  simpa only [PFun.comap_d, G.d_comm (i 2) (i 3)] using hno.four_point (i 0) (i 1) (i 2) (i 3)

noncomputable def axisEnd (l : Fin 2 × Bool) : E2 :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem axisEnd_fst (b : Bool) : axisEnd (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [axisEnd]

private theorem axisEnd_snd (b : Bool) : axisEnd (1, b) = !₂[0, -3 + if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [axisEnd]

private theorem axisEnd_injective : Function.Injective axisEnd := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [axisEnd])

private theorem one_lt_norm_axisEnd (l : Fin 2 × Bool) : 1 < ‖axisEnd l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (axisEnd l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [axisEnd]

private theorem dist_axisEnd_sq (b c : Bool) : dist (axisEnd (1, b)) (axisEnd (0, c)) ^ 2 = 128 := by
  rw [axisEnd_fst, axisEnd_snd, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]

private theorem axisEnd_add (i : Fin 3) : axisEnd (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → E2) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [axisEnd]

private theorem norm_axisEnd_le (l : Fin 2 × Bool) : ‖axisEnd l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := Plane.dist_le_coords 0 (-3) 0 0
  rw [show (!₂[0, 0] : E2) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith

private theorem retraction_geo {Λ Q : Type} (pos : Λ → E2) (e : Fin 2 × Bool → Λ) (he : ∀ l, pos (e l) = axisEnd l)
    (G : GeoPFun Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (hδε : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.Mod O → F'.Mod O) ∧ F'.Homog ∧ ∀ (x : Placed Λ) (N : ℝ), x.NatsLe N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : Function.Injective e := fun l l' h => axisEnd_injective (by rw [← he, ← he, h])
  have hside : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← dist_axisEnd_sq b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.d_nonneg ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.d_comm] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, hder, hnear⟩ := Plane.strainer_near_right_angle G _ _ _ _ hδ hδ1 (hside true false) (hside true true)
    (hside false false) (hside false true) hs
  obtain ⟨F', hF1, hF2, hF3⟩ := G.halfPlane _ _ _ r θ hr hθ hab hq hder _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', hF2, hF1, fun x N hN hx => ?_⟩
  choose l hl hl1 hlp using fun v => Plane.exists_bary _ (hx v)
  have h1 := hF3 { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, hl1 v⟩) fun v => by
    refine (Plane.defect_le (R := 12) (hl v) (hl1 v) hnear (fun _ => G.d_nonneg ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [hlp, ← axisEnd_add, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (one_lt_norm_axisEnd (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [hlp, ← axisEnd_add, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (norm_axisEnd_le _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.move_nats (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.eucl, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← hlp]
  exact Plane.dist_bary_le (hl v) (hl1 v) hnear

theorem retraction (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → E2) (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = axisEnd l) → ∀ (O : ThresholdClass) (G : PFun Λ), G.Mod O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.Mod O ∧ F'.Homog ∧ ∀ (x : Placed Λ) (N : ℝ), x.NatsLe N → (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨min (1 / 2) (min (κ / 34) ((κ / 2) ^ 2 / 816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.hull_mod hG
  simp only [PFun.comap_d] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := retraction_geo pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)

end AbcFoundations
