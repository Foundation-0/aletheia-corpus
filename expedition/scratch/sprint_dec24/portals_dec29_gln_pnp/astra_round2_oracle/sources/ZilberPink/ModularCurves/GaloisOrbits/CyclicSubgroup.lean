import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import ZilberPink.ModularCurves.JInvariant.InvariantsDetermineLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

open WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

theorem psi_facts (l : ℂ) (L : PeriodPair) (h : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) :
    (∀ a b : ℂ, psiL L l (a + b) = psiL L l a + psiL L l b) ∧
      (∀ z : ℂ, psiL L l z = 0 ↔ z ∈ L.lattice) ∧ Function.Surjective (psiL L l) :=
  IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg l L h

theorem psi_zsmul (l : ℂ) (L : PeriodPair) (h : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) (k : ℤ)
    (z : ℂ) : psiL L l ((k : ℂ) * z) = k • psiL L l z := by
  have := map_zsmul (IsogenyEstimate.TranscendenceArgument.UniformisationDescent.psiHom l L (psi_facts l L h).1) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem psi_nsmul (l : ℂ) (L : PeriodPair) (h : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) (n : ℕ)
    (z : ℂ) : psiL L l ((n : ℂ) * z) = n • psiL L l z := by
  have := psi_zsmul l L h n z
  rwa [Int.cast_natCast, natCast_zsmul] at this

theorem cast_psi {l m : ℂ} (h : m = l) (L : PeriodPair) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (IsogenyEstimate.Leg m).toAffine.Point) h) (psiL L m z) = psiL L l z := by
  subst h
  rfl

theorem mapFix_eq (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (L : PeriodPair)
    (P : (IsogenyEstimate.Leg l).toAffine.Point) (w'' : ℂ) (hP : legendrePointMap₃ σ l P = psiL L (σ l) w'') :
    mapFix σ l h P = psiL L l w'' := by
  unfold mapFix
  rw [hP]
  exact cast_psi h L w''

theorem pos_mul_mem (L : PeriodPair) (w : ℂ) (m : ℤ) (hm : m ≠ 0)
    (hmw : (m : ℂ) * w ∈ L.lattice) : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h] at hmw
    simpa using hmw
  · rw [h] at hmw
    have := neg_mem hmw
    simpa using this

theorem fin_order (L : PeriodPair) (β : ℂ) (hβ0 : β ≠ 0)
    (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (w : ℂ) (hw : β * w ∈ L.lattice) :
    ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hβL _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hβL _ L.ω₂_mem_lattice)
  have h1 : L.ω₁ ≠ 0 := IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.ω₁_ne_zero L
  have h2 : L.ω₂ ≠ 0 := by
    have := L.indep.ne_zero 1
    simpa using this
  have hq : β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    have e : (β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ)) * (L.ω₁ * L.ω₂) = 0 := by
      push_cast
      linear_combination (-(c : ℂ) * L.ω₁) * hab + (-(β - (a : ℂ)) * L.ω₁) * hcd
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd e (mul_ne_zero h1 h2)
  have hn : ((a * d - b * c : ℤ) : ℂ) * w ∈ L.lattice := by
    have hm1 : ((a + d : ℤ) : ℂ) * (β * w) ∈ L.lattice := by
      have := Submodule.smul_mem L.lattice (a + d) hw
      rwa [zsmul_eq_mul] at this
    have hm2 : β * (β * w) ∈ L.lattice := hβL _ hw
    have := sub_mem hm1 hm2
    have e : ((a * d - b * c : ℤ) : ℂ) * w = ((a + d : ℤ) : ℂ) * (β * w) - β * (β * w) := by
      linear_combination w * hq
    rw [e]
    exact this
  by_cases hn0 : a * d - b * c = 0
  · have hb : β = ((a + d : ℤ) : ℂ) := by
      have : β * (β - ((a + d : ℤ) : ℂ)) = 0 := by
        rw [hn0] at hq
        push_cast at hq ⊢
        linear_combination hq
      rcases mul_eq_zero.mp this with e | e
      · exact absurd e hβ0
      · exact sub_eq_zero.mp e
    refine pos_mul_mem L w (a + d) ?_ (by rw [← hb]; exact hw)
    intro h0
    apply hβ0
    rw [hb, h0]
    simp
  · exact pos_mul_mem L w _ hn0 hn

def scalePair (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    refine LinearIndependent.pair_iff.mp L.indep a b ?_
    rw [Complex.real_smul, Complex.real_smul] at hab ⊢
    have e : s * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = 0 := by
      rw [← hab]
      ring
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hs
    · exact e

theorem mem_scalePair (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    z ∈ (scalePair L s hs).lattice ↔ s⁻¹ * z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    rw [← e]
    simp only [scalePair]
    field_simp
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    simp only [scalePair]
    have : z = s * (s⁻¹ * z) := by field_simp
    rw [this, ← e]
    ring

theorem invariants_eq_of_cubic_eq_legendre (l : ℂ) (L : PeriodPair) (h : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) :
    L.g₂ = 4 * (IsogenyEstimate.a2 l ^ 2 / 3 - l) ∧
      L.g₃ = 4 * (IsogenyEstimate.a2 l ^ 3 / 27 - L.g₂ * IsogenyEstimate.a2 l / 12) := by
  have e := IsogenyEstimate.TranscendenceArgument.U.latticeCubicCurve_eq_leg L l h
  have e4 := congrArg WeierstrassCurve.a₄ e
  have e6 := congrArg WeierstrassCurve.a₆ e
  simp only [IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve, IsogenyEstimate.Leg] at e4 e6
  constructor
  · linear_combination (-4) * e4
  · linear_combination (-4) * e6

theorem sigma_g (σ : ℂ →+* ℂ) (l : ℂ) (hσ : σ l = l) (L : PeriodPair)
    (h : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) : σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
  obtain ⟨h2, h3⟩ := invariants_eq_of_cubic_eq_legendre l L h
  have ha : σ (IsogenyEstimate.a2 l) = IsogenyEstimate.a2 l := by
    simp [IsogenyEstimate.a2, hσ]
  have e2 : σ L.g₂ = L.g₂ := by
    rw [h2]
    simp [map_div₀, ha, hσ, map_ofNat]
  refine ⟨e2, ?_⟩
  rw [h3]
  simp [map_div₀, ha, e2, map_ofNat]

theorem g_congr (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  unfold PeriodPair.g₂ PeriodPair.g₃
  rw [IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.G_congr L L' h 4, IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.G_congr L L' h 6]
  exact ⟨rfl, rfl⟩

theorem cmCyclicSubgroupStable_aux (hG : G1a) : CMCyclicSubgroupStable := by
  intro F l β hl hβF hβ0 L hcub hβL w hw σ hF
  have hσl : σ l = l := hF l hl
  have hσβ : σ β = β := hF β hβF
  have hbw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  obtain ⟨N, hN, hNw⟩ := fin_order L β hβ0 hβL w hbw
  obtain ⟨L', hL'⟩ := IsogenyEstimate.TranscendenceArgument.LegendreLatticeField.latOver L w N hN hNw
  have hcub' : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 (σ l)) = IsogenyEstimate.f (σ l) := by rw [hσl]; exact hcub
  obtain ⟨-, hker, -⟩ := psi_facts l L hcub
  obtain ⟨-, hker', hsurj'⟩ := psi_facts (σ l) L hcub'
  obtain ⟨w'', hw''⟩ := hsurj' (legendrePointMap₃ σ l (psiL L l w))
  have hNw'' : (N : ℂ) * w'' ∈ L.lattice := by
    rw [← hker', psi_nsmul (σ l) L hcub' N w'', hw'', ← map_nsmul, ← psi_nsmul l L hcub N w,
      (hker _).2 hNw, map_zero]
  obtain ⟨L'', hL''⟩ := IsogenyEstimate.TranscendenceArgument.LegendreLatticeField.latOver L w'' N hN hNw''
  obtain ⟨e2, e3⟩ := hG σ l L L hcub hcub' w N hN hNw L' hL' w'' hw'' L'' hL''
  have hb' : β⁻¹ ≠ 0 := inv_ne_zero hβ0
  have hLb : L'.lattice = (scalePair L β⁻¹ hb').lattice := by
    ext z
    rw [hL' z, mem_scalePair, inv_inv, ← hw z]
  obtain ⟨f2, f3⟩ := g_congr L' _ hLb
  obtain ⟨s2, s3⟩ := IsogenyEstimate.TranscendenceArgument.U1scale_holds L (scalePair L β⁻¹ hb') β⁻¹ hb' rfl rfl
  obtain ⟨t2, t3⟩ := sigma_g σ l hσl L hcub
  have hlat : L''.lattice = L'.lattice := by
    refine ZilberPinkModularCurves.J.invariantsDetermineLattice_holds L'' L' ?_ ?_
    · rw [e2, f2, s2, map_mul, map_pow, map_inv₀, map_inv₀, hσβ, t2]
    · rw [e3, f3, s3, map_mul, map_pow, map_inv₀, map_inv₀, hσβ, t3]
  have hw''L : w'' ∈ L'.lattice := by
    rw [← hlat]
    exact (hL'' w'').2 ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := (hL' w'').1 hw''L
  rw [mapFix_eq σ l (hF l hl) L (psiL L l w) w'' hw''.symm]
  obtain ⟨hadd, -, -⟩ := psi_facts l L hcub
  have e : w'' = (k : ℂ) * w + (w'' - (k : ℂ) * w) := by ring
  rw [e, hadd, psi_zsmul l L hcub, (hker _).2 hk, add_zero]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩

end

end ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

namespace ZilberPinkModularCurves.G

theorem cmCyclicSubgroupStable_of_invariantsTransport (hG : G1a) : CMCyclicSubgroupStable := PolynomialNormAndLatticeGenerators.cmCyclicSubgroupStable_aux hG

end ZilberPinkModularCurves.G
