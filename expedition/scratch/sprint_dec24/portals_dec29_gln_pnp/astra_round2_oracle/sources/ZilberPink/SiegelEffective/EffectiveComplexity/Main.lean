import ZilberPink.SiegelEffective.EffectiveComplexity.Markings
import ZilberPink.SiegelEffective.EffectiveComplexity.Descent
import ZilberPink.SiegelEffective.EffectiveComplexity.Estimate
import ZilberPink.SiegelEffective.EffectiveComplexity.PeriodTheorem
import ZilberPink.SiegelEffective.EffectiveSizes.IntegralProjector
import ZilberPink.MumfordTateComplexity.PeriodTheorem.Assembly

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem effective_complexity_bound (g7 : G7) (g9 : G9) : SiegelEffective.CXn := by
  intro g M R₀ hR hκ hM hMR est lt ht
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ SiegelEffective.powerTower (99 * r) R₀ ∧ ∀ (τ : Pt g) k, ThetaPointInField M k τ → Module.finrank ℚ (mt τ) < r →
      ∃ N, HasDerivedComplexity τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, ea⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := g9x a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, SiegelEffective.tw_step hR (by
        rw [ea]; have := SiegelEffective.le_tw (99 * r) R₀; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num), fun τ k hk hr => ?_⟩
      clear β
      have e := (g7 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, np, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := est τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow' (by positivity)
          (add_le_pow p2 (add_le_pow p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((g7 g τ hk.1).2.2.2.2 𝔫 np nm nn) nm n0 nd
        obtain ⟨N₁, c1, b1⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow' (by positivity) (add_le_pow p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast b1).trans
          (pow_le_pow' (by positivity) (add_le_pow p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((pow_le_pow' (by positivity)
          (add_le_pow p2 (add_le_pow p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (Mat g ℚ) + 1)
  replace β := β.trans (SiegelEffective.tw_le_E2 (SiegelEffective.step0 hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)))
  have β' : (8 * M ^ 2 + 2) ^ b ≤ SiegelEffective.E 3 R₀ := SiegelEffective.step (k := 2) hR (by have := SiegelEffective.up0 2 hMR; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)
  intro d τ hτ hd
  obtain ⟨d0, k, hk, dk⟩ := g9.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (mt τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (g7 g τ hτ).2.1 𝔥 a, D,
    hN.trans (le_trans ?_ (Nat.mul_le_mul β' (Nat.pow_le_pow_right d0 (SiegelEffective.up β))))⟩
  clear β β'
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem estx (l2 : L2) (l5 : L5) (l10 : TightHullExists) (d1b : D1b) (d2 : D2) (d0 : MumfordTateComplexity.D0) (d3 : MumfordTateComplexity.D3) (e5 : MumfordTateComplexity.E5n)
    (a4 : GaloisMarkingComposition) (c2 : MumfordTateComplexity.C2a) (g2 : G2) (g3 : G3) (g4 : G4) (g5 : SiegelEffective.G5n) (g7 : G7) (g8 : G8n) {g M R₀ : ℕ}
    (G : SiegelEffective.Good g M R₀) : ∃ e, e ≤ SiegelEffective.E 15 R₀ ∧ SiegelEffective.TateComplexityEstimateAt g M e := by
  obtain ⟨hR, hκ⟩ := SiegelEffective.good_big G
  obtain ⟨c, -, -, ec, c0, hcR, B, red, -⟩ := SiegelEffective.good_data G
  have hM := G.lvl.1
  have g1 := g1x a4 d1b c2 hM G.lvl.2.1 B G.gal
  generalize QuarterTransversals g M = 𝒯 at B
  replace g5 := g5 g M R₀ G
  rw [← ec] at g5
  obtain ⟨m, rfl⟩ := G.lvl.2.1
  obtain ⟨C, eC⟩ : ∃ C : ℝ, C = SiegelEffective.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, β1, hn⟩ : ∃ n : ℕ, n ≤ SiegelEffective.E 5 R₀ ∧ |C| + (g + Fintype.card (SymplecticIndex g)) < 2 ^ n := ⟨_, le_rfl,
    SiegelEffective.lt_two (SiegelEffective.le_E_succ_of_realScaleLe (k := 4) hR (by rw [eC]; have := le_refl (SiegelEffective.E 4 R₀); have := SiegelEffective.up (k := 4) (SiegelEffective.io1 hR hκ); have := SiegelEffective.up0 4 hκ; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num))⟩
  rw [← eC] at g5
  obtain ⟨κ, β2, g8⟩ := g8 g c c0 R₀ hR hκ hcR
  obtain ⟨a, β3, e5⟩ := e5 (SymplecticIndex g) _ (hR.E 1) (SiegelEffective.io1 hR hκ)
  rw [SiegelEffective.E_E] at β3
  suffices h : ∀ (τ : Pt g) k η, Reduced c τ → ThetaPointInField (4 * m) k τ → House (4 * m) k τ η → ∃ N, HasDerivedComplexity τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, SiegelEffective.step (k := 14) hR (by have := SiegelEffective.up (k := 14) β1; have := SiegelEffective.up (k := 14) β3; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num),
      fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (g4 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, act_inv l2 γ hk.1 ▸ (g4 g γ⁻¹ _).1 N cN, hN⟩
  clear β1 β2 β3 eC ec hcR hκ hR G
  intro τ k η hr hk hh
  have hJ := g5 τ k η hr hk hh
  obtain ⟨η0, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (g7 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (l5 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (d1b g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := ex_pow m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-cx τ) _ s s0).2.1 g (d2 g τ hk.1)) hI η0 (fun c => by
    have : (s • thR τ) (MumfordTateComplexity.half c) = s * thetaNull₂ (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [thetaNull₂, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [MumfordTateComplexity.half]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have d0' : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := e5 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (d1b g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (hJ i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((l10 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | cx τ ∈ rs 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-cx τ) _ _ t0).2.2 _ _ ((d0 _ _ (-cx τ) _ s s0).2.2 _ _ fun σ hσ N N0 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have dv : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (g3 g σ τ u N mk N0).1, fun ψ h i j => dv.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((g3 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => dv.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := g8 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have pe : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have px : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd pe px ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have pn : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have g0 : (0 : ℝ) ≤ g + Fintype.card (SymplecticIndex g) := by positivity
  refine pow_le_pow' (by positivity) (add_le_pow p2 (pow_le_pow' (by positivity) (add_le_pow p2 (add_le_pow p2
    (add_le_pow p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact add_le_pow p2 pe (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) px x0 (by positivity)

theorem exists_effective_ideal_descent (l2 : L2) (l4 : L4) (l9 : L9) (l11 : SpecialDomainsAdmissible) (l12 : LieTransportOfStructure) (lS : SiegelEffective.EffectiveProjectorSizeBound) (d1b : D1b) (a4 : GaloisMarkingComposition)
    (c2 : MumfordTateComplexity.C2a) (z2 : MumfordTateComplexity.Z2n) (g4 : G4) (g6 : G6n) (t1 : T1) (t2 : T2) (t3 : T3n) (t4 : T4n) (t5 : T5) {g M R₀ : ℕ}
    (G : SiegelEffective.Good g M R₀) : ∃ e, e ≤ SiegelEffective.E 16 R₀ ∧ SiegelEffective.TightIdealReductionAt g M e := by
  obtain ⟨hR, hκ⟩ := SiegelEffective.good_big G
  obtain ⟨c, -, -, ec, c0, hcR, B, red, -⟩ := SiegelEffective.good_data G
  have hM := G.lvl.1
  have g1 := g1x a4 d1b c2 hM G.lvl.2.1 B G.gal
  generalize QuarterTransversals g M = 𝒯 at B
  obtain ⟨C, A, β1, hA, lS⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ SiegelEffective.E 12 R₀ ∧ C ≤ A ∧ SiegelEffective.LemSat g c C :=
    ⟨_, _, le_rfl, le_rfl, lS g c R₀ hR hκ c0 hcR⟩
  obtain ⟨κ, β2, t3⟩ := t3 g c c0 R₀ hR hκ hcR
  obtain ⟨C₄, β3, t4⟩ := t4 g M c 𝒯 B hM R₀ hR G.le.1 G.le.2
  obtain ⟨κ', β4, t6⟩ := T.t6x l2 l4 l9 l11 l12 z2 g4 g6 c0 red hR hκ hcR
  refine ⟨C₄ + (Fintype.card (SymplecticIndex g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', SiegelEffective.step (k := 15) hR (by have := SiegelEffective.up (k := 15) β1; have := SiegelEffective.up (k := 15) β3; have := SiegelEffective.up (k := 15) β4; have := SiegelEffective.up (k := 15) (SiegelEffective.io1 hR hκ); repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num),
    fun τ₀ k 𝔫₀ X hk₀ ti₀ le₀ ne₀ de₀ => ?_⟩
  clear β1 β2 β3 β4 ec hcR hκ hR G
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((g4 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, e3⟩ := l12 g _ ((l2 g).2.1 γ).1
  obtain ⟨𝔫, cj⟩ := e1 𝔫₀
  have cm := (e2 τ₀ hk₀.1).1
  have ti := ((e3 _ _ cj).2.2 τ₀ hk₀.1).2.1 ti₀
  have de := (e3 _ _ cj).2.1 γ rfl X de₀
  have fm := (e3 _ _ cm).1
  have fn := (e3 _ _ cj).1
  rw [← (l2 g).1] at cm ti fm
  have back := fun N h => act_inv l2 γ hk₀.1 ▸ (g4 g γ⁻¹ (act γ.1 τ₀)).1 N h
  have iv : toQ γ.1 * toQ γ⁻¹.1 = 1 := mul_eq_one_comm.1 (toQ_inv γ)
  have le : 𝔫 ≤ mt (act γ.1 τ₀) := fun Y hY => by
    have e : toQ γ.1 * (toQ γ⁻¹.1 * Y * toQ γ.1) * (toQ γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv iv, ← mul_assoc, ← mul_assoc, iv, one_mul, mul_assoc, iv, mul_one]
    exact e ▸ (cm _).1 (le₀ ((cj _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine ne₀ (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (Mat g ℚ)
  generalize act γ.1 τ₀ = τ at *
  obtain ⟨v, hv, pv⟩ := lS 𝔫 τ X hr ti.1 de
  obtain ⟨τ₁, w, pin⟩ := t1 g 𝔫 τ X _ ti.1 de.1 (pv _).1 (pv _).2
  obtain ⟨S, cS, hS⟩ := t3 τ X (Fintype.card (SymplecticIndex g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := tr_app_le v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (hv p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := t4 τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨𝔫', t', τ', u', a1, a2, a3, a4, a5, a6⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk ti de w pin
    obtain ⟨δ, hδ⟩ := red τ' a4.tgt
    exact ⟨τ', u', δ, a4, hS 𝔫' t' τ' δ a1 a2 a3 a5 (by rw [a6]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((card_le cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), fm ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (mt τ₁).toSubmodule) (t := (mt τ).toSubmodule) (t5 g 𝔫 _ τ τ₁ ti le ne w pin), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := t6 𝔫 τ τ₁ X N₁ ti.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem G5n_holds : SiegelEffective.G5n := g5n (leaves.hF2 leaves.hC1)

theorem Z2n_holds : MumfordTateComplexity.Z2n := MumfordTateComplexity.Z.z2n leaves.hR1

theorem effective_complexity_bound_of_frame (f : Frame) : SiegelEffective.CXn := effective_complexity_bound (leaves.hG7 f.hL1 f.hL3 f.hL4 f.hL5 f.hL9 f.tightHullExists₂ f.specialDomainsAdmissible₃) leaves.hG9

theorem effectiveEstimate_of (f : Frame) (lN : SiegelEffective.LemNn) : SiegelEffective.EffectiveEstimate := fun g M R₀ G => by
  have h := leaves
  have c2 := h.firstComplexityImplication h.hA1
  have d := h.complexityFourthStepOfParts f.hL1 f.thetaBaseExists₂ (h.hD1 f.hL1)
  have lS := effectiveProjectorSizeBound_of f.hL1 f.hL5
  have g4 := h.hG4 f.hL2 f.lieTransportOfStructure₃
  have g6 := g6n f.hL5 lS
  have g7 := h.hG7 f.hL1 f.hL3 f.hL4 f.hL5 f.hL9 f.tightHullExists₂ f.specialDomainsAdmissible₃
  have P := MumfordTateComplexity.effectivePeriodTheorem_of h.hA1 (h.hC2 h.hA1 (h.hA3 h.hA2) (h.hB5 h.hB1 h.hB2 h.hB3 h.hB4) h.hC1 c2
    (h.secondComplexityImplication h.hC0 c2) h.thirdComplexityCondition) (h.hC4 h.hA1 (h.hA5 h.hA4)) (h.hC5 h.hA1)
  obtain ⟨a, a1, a2⟩ := estx f.hL2 f.hL5 f.tightHullExists₂ d h.hD2 (h.hD0 h.hA1) h.hD3
    (MumfordTateComplexity.e5n h.hC0 MumfordTateComplexity.Z.z1n Z2n_holds lN (h.hE2 h.hD5 h.hR1) (MumfordTateComplexity.e3n P h.hD5) (MumfordTateComplexity.e4n h.hD5 h.hR1)) f.galoisMarkingCompositionHyp c2
    (h.hG2 f.hL1 f.galoisMarkingInverseHyp h.hF0) (h.hG3 f.tightHullExists₂ f.weaklySpecialConjugate₂ d) g4 G5n_holds g7 (T.g8n f.hL4 f.specialDomainsAdmissible₃ d Z2n_holds g6 g7) G
  obtain ⟨b, b1, b2⟩ := exists_effective_ideal_descent f.hL2 f.hL4 f.hL9 f.specialDomainsAdmissible₃ f.lieTransportOfStructure₃ lS d f.galoisMarkingCompositionHyp c2 Z2n_holds g4 g6
    (h.hT1 f.hL1 f.hL3 f.hL5 f.hL6 f.hL7 f.hL8 f.hL9)
    (h.hT2 f.hL2 f.hL3 f.hL5 f.tightHullExists₂ f.lieTransportOfStructure₃ f.galoisMarkingInverseHyp f.weaklySpecialConjugate₂ (h.hK0 h.hR1) h.hK1)
    (T.t3n f.hL1 f.hL2 f.hL3 f.hL4 f.hL5 f.hL9 f.tightHullExists₂ f.lieTransportOfStructure₃ lS d Z2n_holds g6 (T.effectiveReducedPairBound_of_lemmas f.hL1 f.hL2 f.hL5 f.hS3)
      (h.secondDescentImplication f.hL1 f.hL3 f.hL4 f.hL9 f.specialDomainsAdmissible₃)) (T.t4n f.hL2 d (h.hF1 h.hC1)) (h.hT5 f.hL1 f.hL4 f.tightHullExists₂) G
  replace a1 := SiegelEffective.up (k := 30) a1
  replace b1 := SiegelEffective.up (k := 30) b1
  generalize SiegelEffective.E 30 R₀ = e at a1 b1 ⊢
  refine ⟨fun τ k η h1 h2 => (a2 τ k η h1 h2).imp fun N hN => ⟨hN.1, hN.2.trans (pow_le_pow_right₀
    (by linarith [h2.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]) a1)⟩,
    fun τ k 𝔫 X h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨τ₁, k₁, i1, i2, i3, i4⟩ := b2 τ k 𝔫 X h1 h2 h3 h4 h5
    exact ⟨τ₁, k₁, i1, i2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) b1)), i3, fun N₁ h =>
      (i4 N₁ h).imp fun N hN => ⟨hN.1, hN.2.trans (Nat.pow_le_pow_right (by omega) b1)⟩⟩

theorem T6n_of (f : Frame) (rd : N.SiegelReductionExplicit) : T6n := fun g R₀ hR hκ => by
  have := N.red_pos g
  obtain ⟨κ, β, H⟩ := T.t6x f.hL2 f.hL4 f.hL9 f.specialDomainsAdmissible₃ f.lieTransportOfStructure₃ Z2n_holds (leaves.hG4 f.hL2 f.lieTransportOfStructure₃)
    (g6n f.hL5 (effectiveProjectorSizeBound_of f.hL1 f.hL5)) (c := 1 / N.red g) (by positivity)
    (fun τ h => ((rd g).1 τ h).imp fun _ => (rd g).2 _) (hR.E 1) (SiegelEffective.up0 1 hκ) (by
      rw [one_div, inv_inv, N.red]; exact Nat.cast_le.2 (SiegelEffective.step0 hR (by repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)))
  rw [SiegelEffective.E_E] at β
  exact ⟨κ, SiegelEffective.up β, H⟩

end SiegelZilberPink.MumfordTateComplexityBound
