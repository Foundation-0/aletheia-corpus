/- Reading edition
Proves monotonicity of several size predicates and iterated growth estimates, then
combines numerical Ackermann inequalities and component inputs into the top-level explicit
bound statement.
-/

import P.SpecialPoints.R.RationalHeightArithmetic
import P.SpecialPoints.C.CoreStatementInterfaces
import P.PureShimura.C.CongruenceActionPairSubgroup
import P.SpecialSubvarieties.A.AckermannLevelBounds
import P.SpecialSubvarieties.T.TopLevelAssemblyLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree
open Matrix PureShimura2
open Siegel2 (CoordinateFamily diagonal_equalizer_stable CongruentMod)
open GrowthBounds (ScaleAtLeast65536 E Le IsCutOutByThetaEquations le_E_succ_of_Le le_E_one_of_Le up le_E_of_le le_E)
open GrowthBounds.U (A)

theorem HasComponentBounds.mono {n : ℕ} {L : LieLattice2 n} {J Γ} {C C' : ℕ → ℕ} (h : HasComponentBounds L J Γ C) (l : ∀ δ, C δ ≤ C' δ) : HasComponentBounds L J Γ C' :=
  fun V v => ⟨(h V v).1, fun δ c => let ⟨a, b, d⟩ := (h V v).2 δ c
    ⟨a, b.trans (l δ), fun W w => let ⟨Z, ⟨T, t1, t2⟩, z⟩ := d W w
      ⟨Z, ⟨T, fun f m => (t1 f m).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t2⟩, z⟩⟩⟩
theorem IsBoundedApproximation.mono {D : Datum2} {R R' : ℕ} (h : IsBoundedApproximation D R) (l : R ≤ R') : IsBoundedApproximation D R' :=
  ⟨h.1.mono l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩,
    h.2.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 l)⟩⟩
theorem hermitianHeight_mono {n g m R R' : ℕ} {L : LieLattice2 n} {J} {c : HermitianTransfer.PeriodRepresentation L J g m} (h : hermitianDataHeightAtMost c R) (l : R ≤ R') : hermitianDataHeightAtMost c R' :=
  ⟨h.1.trans l, h.2.1.trans l, fun i a b => heightAtMost_mono (h.2.2.1 i a b) l, fun i a b => heightAtMost_mono (h.2.2.2 i a b) l⟩
theorem stepIndex {n R R' : ℕ} {L : LieLattice2 n} {J Γ} (h : Index2 L J Γ R) (l : R ≤ R') : Index2 L J Γ R' :=
  ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem coordForm {κ : Type} {a b : ℕ} {P : MvPolynomial κ ℂ} (h : GrowthBounds.CoordDual Set.univ a P) (l : a ≤ b) : GrowthBounds.CoordDual Set.univ b P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem iterated_step_bound {m x k a : ℕ} (boxFinset : ScaleAtLeast65536 x) (h : A m x k a) (j : ℕ) : A m x (k + 2 * j) (E j a) := by
  induction j with
  | zero => rwa [GrowthBounds.E_zero]
  | succ j ih => rw [add_comm j, ← GrowthBounds.E_comp, mul_add, add_comm (2 * 1), ← add_assoc]; exact ih.hKPow boxFinset
theorem ackermann_iterate_bound (M y : ℕ) (b : ScaleAtLeast65536 y) (l : M ≤ y) (n : ℕ) : A 3 y (3 * n) ((fun δ => ack 8 (δ + M + 3))^[n] y) := by
  induction n with
  | zero => exact A.pairSub le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (A.toSubmodule2 b (Le.add (Le.add (Le.pairSub ih) (Le.pairSub (A.pairSub l))) Le.discriminant_estimates_le_bound)).ack_step
theorem fin (x : ℕ) : ack 10 (x + 65536 + 400) ≤ ack 12 (x + 1) := by
  have a : x + 12 ≤ ack 12 x := (add_comm x 12).trans_le (add_lt_ack 12 x).le
  refine le_trans ?_ ((ack_le_ack (le_refl 11) a).trans_eq (ack_succ_succ 11 x).symm)
  refine GrowthBounds.U.ack_le_ack_succ_of_le 10 (y := x + 11) (le_trans ?_ (GrowthBounds.U.ack_le_ack_succ_of_le 10 (y := x + 10) (add_lt_ack _ _).le))
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 10 by norm_num) le_rfl)
  have := Nat.lt_two_pow_self (n := x)
  rw [ack_three, show 10 + 1 + (x + 10) + 3 = x + 24 by ring, pow_add]
  omega
theorem discriminant_estimates_le_bound {s g R M N q b Δ R' δ : ℕ} (g1 : g ≤ E 8 (s + 65536)) (r : R = E 8 (s + 65536) + E 20 (GrowthBounds.level2 g)) (m : M ≤ E 21 R) (n : N ≤ M)
    (cartanForm_map_one : q ≤ R) (b1 : b ≤ E 1 M) (d : Δ ≤ E 60 R) (r' : R' ≤ E 60 R) :
    E 1 (2 * q * b * ((fun δ => ack 8 (δ + M + 3))^[g ^ 2 + 2] (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) ^ (g ^ 2 + 2) + 4 ^ g) + R') ≤
      ack 12 (δ + s + 1) := by
  refine le_trans ?_ (fin (δ + s))
  have boxFinset : ScaleAtLeast65536 (δ + s + 65536) := Nat.le_add_left _ _
  have a0 : A 4 (δ + s + 65536) 16 (E 8 (s + 65536)) := iterated_step_bound boxFinset (A.pairSub (k := 0) (by omega)) 8
  have hBound16 : A 4 (δ + s + 65536) 16 g := g1.trans a0
  have a1 : A 4 (δ + s + 65536) 21 (GrowthBounds.level2 g) := A.toSubmodule2 boxFinset (Le.factorial3 (Le.pairSub (A.toSubmodule2 boxFinset (Le.add (Le.pairSub hBound16) Le.discriminant_estimates_le_bound)).ack_step))
  have a2 : A 4 (δ + s + 65536) 63 R := r.trans_le (A.toSubmodule2 boxFinset (Le.add (Le.pairSub a0.mono) (Le.pairSub (iterated_step_bound boxFinset a1 20))))
  have a3 : A 4 (δ + s + 65536) 183 (E 60 R) := iterated_step_bound boxFinset a2 60
  have am : A 4 (δ + s + 65536) 183 M := (up m).trans a3
  have hBound185 : A 4 (δ + s + 65536) 185 b := b1.trans (am.hKPow boxFinset)
  have hAckBound : A 4 (δ + s + 65536) 186 (ack 8 (Δ + M + 3)) := (A.toSubmodule2 boxFinset (Le.add (Le.add (Le.pairSub (d.trans a3)) (Le.pairSub am)) Le.discriminant_estimates_le_bound)).ack_step
  have hEBound : A 4 (δ + s + 65536) 187 (E 1 (δ + R')) := (A.toSubmodule2 boxFinset (Le.add (Le.pairSub (A.pairSub (by omega))) (Le.pairSub (r'.trans a3)))).hKPow boxFinset
  have l : M + 65536 ≤ ack 8 (Δ + M + 3) := by
    refine le_trans ?_ (GrowthBounds.U.ack_le_ack_succ_of_le 7 (y := Δ + M + 2) (GrowthBounds.U.ack_le_ack_succ_of_le 7 (y := Δ + M + 1) (add_lt_ack _ _).le))
    refine le_trans ?_ (ack_le_ack (show 3 ≤ 7 by norm_num) (add_lt_ack _ _).le)
    have := Nat.lt_two_pow_self (n := Δ + M)
    rw [ack_three, show 7 + (7 + 1 + (Δ + M + 1)) + 3 = Δ + M + 19 by ring, pow_add _ _ 19]
    omega
  have hSumBound : A 4 (δ + s + 65536) 189 (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) := A.toSubmodule2 boxFinset (Le.add (Le.mul (Le.pairSub
    (d.trans a3.mono)) (Le.mul (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hBound185.mono)) (Le.pairSub hEBound))) (Le.pairSub hAckBound.mono))
  have i := ackermann_iterate_bound M (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) (le_trans (by omega) (l.trans (Nat.le_add_left _ _)))
    (le_trans (by omega) (l.trans (Nat.le_add_left _ _))) (g ^ 2 + 2)
  have gg : ∀ k j, Le (j + 3) (ack (4 + 6) (δ + s + 65536 + (16 + k))) (g ^ 2 + 2) := fun k j =>
    Le.add (Le.pow (Le.pairSub (hBound16.mono (Nat.le_add_right _ _))) Le.discriminant_estimates_le_bound) Le.discriminant_estimates_le_bound
  have a7 := i.trans (A.toSubmodule2 boxFinset (Le.add (Le.pairSub hSumBound) (Le.mul Le.discriminant_estimates_le_bound (gg 173 _)))).ack_step
  exact ((A.toSubmodule2 boxFinset (Le.add (Le.mul (Le.mul (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (cartanForm_map_one.trans a2.mono))) (Le.pairSub hBound185.mono)) (Le.add (Le.pow (Le.pairSub a7)
    (gg 176 _)) (Le.pow Le.discriminant_estimates_le_bound (Le.pairSub hBound16.mono)))) (Le.pairSub (r'.trans a3.mono)))).hKPow boxFinset).mono

theorem top (pt : HermitianTransfer.DomainPointsHaveHermitianLifts) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) : uniformFromCore := fun hMainStatement bal hConvexOn den sep hDefectIdeal hJExists mul general_type_of_base_change forms_descend_holds fib hLiftInput hUnmatchedCard hLevelVanishing hComponentBounds finiteIndex good exists_cell_projection_bound
    n L J₀ Γ s g₀ m₀ c₀ h₀ h₁ h₂ h₃ h₄ => by
  let D : Datum2 := ⟨n, L, J₀, h₀⟩
  have n0 : IsBoundedApproximation D (s + 65536) := ⟨Nat.le_add_left _ _, ⟨h₁.1.trans (Nat.le_add_right _ _), fun i j k => (h₁.2 i j k).trans
    (Nat.cast_le.2 (Nat.le_add_right _ _))⟩, h₄.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩⟩
  obtain ⟨g, m, c, q, q0, cartanForm_map_one, cs, hBalance⟩ := bal D g₀ m₀ c₀ _ n0 (hermitianHeight_mono h₃ (Nat.le_add_right _ _))
  obtain ⟨y, u, tr, -⟩ := hMainStatement D _ n0
  choose! τ ignoreExtra using on g _ m _ _ c D.mem
  obtain ⟨R, hR⟩ : ∃ R, R = E 8 (s + 65536) + E 20 (GrowthBounds.level2 g) := ⟨_, rfl⟩
  have r1 : E 8 (s + 65536) ≤ R := (Nat.le_add_right _ _).trans_eq hR.symm
  have r2 : E 20 (GrowthBounds.level2 g) ≤ R := (Nat.le_add_left _ _).trans_eq hR.symm
  have n1 := n0.mono ((le_E 8 _).trans r1)
  have b := n1.1
  have c1 := hermitianHeight_mono cs r1
  have hGood := good g _ (Nat.factorial_pos _) dvd_rfl
  have hInvPos : (0 : ℝ) < 1 / Siegel2.N.reduce2 g := one_div_pos.2 (by exact_mod_cast Siegel2.N.siegelConstant_pos g)
  have hInvLe : (1 / Siegel2.N.reduce2 g : ℝ)⁻¹ ≤ R := by rw [one_div, inv_inv]; exact_mod_cast hGood.red.2.2.trans r2
  have hAllE : ∀ k, SiegelReductionBound g (E k R) := fun k => ⟨_, hInvPos, GrowthBounds.real_le_E_of_le_base k hInvLe, fun σ h => (hGood.red.1 σ h).imp fun _ => hGood.red.2.1 _⟩
  obtain ⟨B, b1, hBSpec⟩ := hConvexOn D g m c R n1 c1 q τ q0 hBalance ignoreExtra
  obtain ⟨N₀, d1, d2⟩ := den D g m c R n1 c1
  obtain ⟨N, hNBound, hNLe, sp⟩ := sep D g m c R n1 c1 (GrowthBounds.E_zero R ▸ hAllE 0) τ ignoreExtra
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N * GrowthBounds.level2 g := ⟨_, rfl⟩
  have M0 : 0 < M := (Nat.mul_pos (Nat.mul_pos three_pos hNBound) (Nat.factorial_pos _)).trans_eq hM.symm
  have hMLe : M ≤ E 21 R := hM.trans_le (le_E_succ_of_Le b (.mul (.mul .discriminant_estimates_le_bound (.pairSub hNLe)) (.pairSub (le_E_of_le _ ((le_E 20 _).trans r2)))))
  have M2 : ∀ k, E k M ≤ E (k + 21) R := fun k => (GrowthBounds.E_mono k hMLe).trans_eq (GrowthBounds.E_comp _ _ _)
  have hDvdM : GrowthBounds.level2 g ∣ M := by rw [hM]; exact dvd_mul_left _ _
  obtain ⟨bM, hPeriodModel⟩ := GrowthBounds.U.large_and_ge_of_level_dvd M0 hDvdM
  obtain ⟨lv, hThreeBall, hLevelSpec⟩ := hUnmatchedCard g M M0 hDvdM
  obtain ⟨hMinActivity, cg⟩ := mul g M _ lv.1
  obtain ⟨𝒥, hJSpec⟩ := hJExists D g _ τ B q y u hBSpec tr
  have fx : ∀ v : Vec2 D.n ℝ, W.realSquareMatrix 1 *ᵥ v = v := fun v => by rw [show W.realSquareMatrix 1 = 1 from PureShimura2.L.realMatrix_one, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (IntGL D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ diagonal_equalizer_stable g M, IsEquivariantLift τ γ δ :=
    ⟨(SubdataAndModularForms.R.pairConsistencyIndicator hBSpec 1 ⊓ (diagonal_equalizer_stable g M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have lm : logBalancedWordCount τ M Λ := ⟨hΛ, fun δ d x hx x' hx' e => by
    have hNDvd : (N : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact ((dvd_mul_left N 3).mul_right _).mul_left 2)
    obtain k | k := (good g M M0 hDvdM).base.hLiftCongr δ d
    · exact sp δ (fun i j => hNDvd.trans (k i j)) x hx x' hx' e
    have hTopEq := fun x hx => Siegel4.Top.action_neg Siegel2.gram_bounds δ (ignoreExtra x hx).1.1
    obtain ⟨γ, t⟩ := sp ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => hNDvd.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (hTopEq x hx).symm)
    exact ⟨γ, t.1, fun x hx => (t.2 x hx).trans (hTopEq x hx)⟩⟩
  have hDefect := hDefectIdeal D g _ τ B q (2 * M ^ 2) (E 22 R) Λ (n1.mono (le_E _ _)) hBSpec (hAllE 22) (le_E_of_le _ c1.1) (up b1) (le_E_of_le _ (cartanForm_map_one.trans r1))
    (by positivity) (le_E_succ_of_Le b (.mul .discriminant_estimates_le_bound (.pow (.pairSub hMLe) .discriminant_estimates_le_bound))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => SubdataAndModularForms.R.isAut_unipotent_real k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩
  have ad := HermitianTransfer.B.scaleFilter Siegel2.local_uniformization (ignoreExtra _ EntrywiseAnalyticAt.P.base_point_mem_domain)
  obtain ⟨⟨Z, hZTrace, hZGram⟩, up'⟩ := hLiftInput g M _ _ _ lv ad (fib g M _ _ (E 44 R) N₀ _ _ (good g M M0 hDvdM) hThreeBall (up (M2 20)) (M2 23)
    ((exists_cell_projection_bound g _ R b c1.1 hInvPos hInvLe).mono (GrowthBounds.real_le_E_of_le_E le_rfl)) ad d2 (up d1))
  rw [GrowthBounds.E_comp] at hDefect hZTrace up'
  have hFactPos : 0 < 8 * M ^ 2 * (Fintype.card (Siegel2.LayeredIndex g M)).factorial := by positivity
  have hFactLe : 8 * M ^ 2 * (Fintype.card (Siegel2.LayeredIndex g M)).factorial ≤ E 1 M := le_E_one_of_Le bM (.mul (.mul .discriminant_estimates_le_bound (.pow (.pairSub le_rfl) .discriminant_estimates_le_bound))
    (.factorial3 (.of_le2 (by simp) (.pow (.pairSub le_rfl) (.add (.pairSub hPeriodModel) (.pairSub hPeriodModel))))))
  have ev : Even (8 * M ^ 2 * (Fintype.card (Siegel2.LayeredIndex g M)).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (Siegel2.LayeredIndex g M)).factorial = β at hMinActivity hFactPos hFactLe ev
  have cm : Monotone fun δ => ack 8 (δ + M + 3) := fun _ _ h => ack_le_ack le_rfl (by omega)
  have am : Monotone fun k => E (2 + 44) R * (2 * β * k) + ack 8 (E (2 + 44) R + M + 3) := fun _ _ h => by beta_reduce; gcongr
  have hThreeDvd : 3 ∣ M := by rw [hM]; exact (dvd_mul_right 3 N).mul_right _
  refine HasComponentBounds.mono (finiteIndex D Λ Γ _ _ (b.E _) hDefect (stepIndex h₂ (le_E_of_le _ ((Nat.le_add_right _ _).trans ((le_E 8 _).trans r1)))) ?_
    (hComponentBounds D g m c τ M Λ _ (fun ω => 2 * q * β * (ω + 4 ^ g)) _ ignoreExtra lv lm am
      (fun x => (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (general_type_of_base_change D g m c τ M _ Λ _ β 𝒥 ignoreExtra lv.1 hThreeDvd lm (by omega) hFactPos ev hMinActivity hJSpec) (fun k f h => ?_) fun δ V v o =>
        hLevelVanishing g M _ _ _ V lv cm (fun x => le_trans (by omega) (lt_ack_right 8 _).le) hLevelSpec hZGram.1 (((hLevelSpec _ Z hZTrace).2.2 _ hZGram).imp fun _ k =>
          ⟨fun P p => coordForm (k.1 P p) (Nat.le_add_left _ _), k.2⟩) v o))
    fun δ => discriminant_estimates_le_bound cs.1 hR hMLe le_rfl (cartanForm_map_one.trans r1) hFactLe (up le_rfl) (up le_rfl)
  · exact fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (cm.iterate _ (am h)) _) _)
  obtain ⟨w, hWidthBound, hGeodesicDist⟩ := forms_descend_holds D g m c τ M _ Λ _ β 𝒥 ignoreExtra lv.1 hThreeDvd lm (by omega) hFactPos ev hMinActivity hJSpec k f h
  have e : τ '' frameZeroSet D f = {σ ∈ Siegel2.domain2 c.logHeight2 | w σ = 0} := Set.ext fun σ => ⟨by
    rintro ⟨x, hx, rfl⟩
    exact ⟨(ignoreExtra x hx.1).1, (hGeodesicDist x hx.1).2 hx⟩, fun ⟨h1, h2⟩ => by
      obtain ⟨x, hx, o⟩ := pt g _ m _ _ c D.mem σ h1
      obtain rfl : τ x = σ := (Siegel2.complex_structure_properties g).2.1 (ignoreExtra x hx).1.1 h1.1 ((ignoreExtra x hx).2.trans o.2.symm)
      exact ⟨x, (hGeodesicDist x hx).1 h2, rfl⟩⟩
  rw [e]
  exact ⟨(up' _ w hWidthBound).1, fun Y hOneLeY y2 hYSpec => ((up' _ w hWidthBound).2 Y hOneLeY y2 hYSpec).imp fun _ k => ⟨coordForm k.1 (Nat.le_add_right _ _), k.2⟩⟩

end PureShimuraBounds2.B
