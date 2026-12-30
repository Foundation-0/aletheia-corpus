import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.LegendreParameterAndFactorials

noncomputable section

open IsogenyEstimate.TranscendenceArgument.U in
theorem intCast_mul_mem_lattice (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) :
    (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem coord_zero (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have hi := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ) (by
    simp only [Complex.real_smul, Complex.ofReal_intCast]; exact h)
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

theorem div_mem_dvd (L : PeriodPair) (p : ℕ) (hp : 0 < p) (x y : ℤ)
    (h : ((x : ℂ) * L.ω₁ + (y : ℂ) * L.ω₂) / p ∈ L.lattice) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  obtain ⟨c, e, he⟩ := PeriodPair.mem_lattice.mp h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : ((x - p * c : ℤ) : ℂ) * L.ω₁ + ((y - p * e : ℤ) : ℂ) * L.ω₂ = 0 := by
    rw [eq_div_iff hp0] at he
    push_cast
    linear_combination -he
  obtain ⟨h3, h4⟩ := coord_zero L _ _ h2
  exact ⟨⟨c, by linarith⟩, ⟨e, by linarith⟩⟩

theorem not_div_sub (L M : PeriodPair) (v : ℂ) (hM : ZilberPinkModularCurves.G.IsLatticeAdjoin L M v) (p : ℕ) (hp : p.Prime)
    (hsub : ∀ z ∈ L.lattice, z / p ∈ M.lattice) : False := by
  have hp0 := hp.pos
  obtain ⟨a, ha⟩ := (hM _).1 (hsub _ L.ω₁_mem_lattice)
  obtain ⟨b, hb⟩ := (hM _).1 (hsub _ L.ω₂_mem_lattice)
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h; have := Int.eq_one_of_dvd_one (by positivity) h; norm_cast at this; exact hp.one_lt.ne' this
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have : (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      simpa using ha
    exact hp1 (div_mem_dvd L p hp0 1 0 this).1
  have hg : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr (by tauto)
  set g : ℤ := (Int.gcd a b : ℤ) with hgdef
  have hga : a = g * (a / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have hgb : b = g * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd (a / g) (b / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a0 := a / g
  set b0 := b / g
  have hz := L.lattice.sub_mem (intCast_mul_mem_lattice L b0 ha) (intCast_mul_mem_lattice L a0 hb)
  have hz' : ((b0 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
    have e : (b0 : ℂ) * (L.ω₁ / p - (a : ℂ) * v) - (a0 : ℂ) * (L.ω₂ / p - (b : ℂ) * v) =
        ((b0 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p := by
      rw [hga, hgb]; push_cast; ring
    rw [← e]; exact hz
  obtain ⟨h1, h2⟩ := div_mem_dvd L p hp0 _ _ hz'
  have h3 := Int.dvd_gcd (dvd_neg.mp h2) h1
  rw [hcop] at h3
  exact hp1 (by exact_mod_cast h3)

theorem cast_psi (L : PeriodPair) (m l : ℂ) (h : m = l) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (IsogenyEstimate.Leg m).toAffine.Point) h) (ZilberPinkModularCurves.G.psiL L m z) =
      ZilberPinkModularCurves.G.psiL L l z := by
  subst h; rfl

theorem psi_zsmul (l : ℂ) (L : PeriodPair) (hcub : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) (k : ℤ)
    (z : ℂ) : ZilberPinkModularCurves.G.psiL L l ((k : ℂ) * z) = k • ZilberPinkModularCurves.G.psiL L l z := by
  obtain ⟨hadd, -, -⟩ := IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg l L hcub
  have := map_zsmul (IsogenyEstimate.TranscendenceArgument.UniformisationDescent.psiHom l L hadd) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem unit_of_div (L M : PeriodPair) (v : ℂ) (hM : ZilberPinkModularCurves.G.IsLatticeAdjoin L M v) (c : ℤ) (hc : c ≠ 0)
    (hsub : ∀ z ∈ L.lattice, z / c ∈ M.lattice) : c.natAbs = 1 := by
  by_contra hne
  set p := c.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime hne
  obtain ⟨q, hq⟩ := Nat.minFac_dvd c.natAbs
  refine not_div_sub L M v hM p hp fun z hz => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (c : ℂ) = (k : ℂ) * p := by
    rcases Int.natAbs_eq c with h | h
    · exact ⟨q, by rw [h, hq]; push_cast; ring⟩
    · exact ⟨-q, by rw [h, hq]; push_cast; ring⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hk0 : (k : ℂ) ≠ 0 := by rintro h; rw [h, zero_mul] at hk; exact hc' hk
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have e2 : z / p = (k : ℂ) * (z / c) := by
    rw [hk]; field_simp
  rw [e2]
  exact intCast_mul_mem_lattice M _ (hsub z hz)

theorem stab_of (hG1a : ZilberPinkModularCurves.G.G1a) : ZilberPinkModularCurves.G.G3stab := by
  intro F l hl L hcub hnocm w N hN hNw L' hL' hjF σ hF
  have hs : σ l = l := hF l hl
  have hcubσ : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 (σ l)) = IsogenyEstimate.f (σ l) := by rw [hs]; exact hcub
  obtain ⟨-, hker, -⟩ := IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg l L hcub
  obtain ⟨-, hkerσ, hsurjσ⟩ := IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg (σ l) L hcubσ
  set P := ZilberPinkModularCurves.G.psiL L l w with hPdef
  obtain ⟨w'', hw''⟩ : ∃ w'', ZilberPinkModularCurves.G.psiL L (σ l) w'' = ZilberPinkModularCurves.G.legendrePointMap₃ σ l P := hsurjσ _
  have hNP : (N : ℤ) • P = 0 := by
    rw [hPdef, ← psi_zsmul l L hcub]
    exact (hker _).2 (by exact_mod_cast hNw)
  have hNw'' : (N : ℂ) * w'' ∈ L.lattice := by
    have e := psi_zsmul (σ l) L hcubσ N w''
    rw [hw'', ← map_zsmul, hNP, map_zero] at e
    exact_mod_cast (hkerσ _).1 e
  obtain ⟨L'', hL''⟩ := IsogenyEstimate.TranscendenceArgument.LegendreLatticeField.latOver L w'' N hN hNw''
  obtain ⟨hg2, hg3⟩ := hG1a σ l L L hcub hcubσ w N hN hNw L' hL' w'' hw'' L'' hL''
  have hj : ZilberPinkModularCurves.P.latticeJInvariant L'' = ZilberPinkModularCurves.P.latticeJInvariant L' := by
    have : ZilberPinkModularCurves.P.latticeJInvariant L'' = σ (ZilberPinkModularCurves.P.latticeJInvariant L') := by
      unfold ZilberPinkModularCurves.P.latticeJInvariant; rw [hg2, hg3]; simp [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
    rw [this, hF _ hjF]
  obtain ⟨s, hs0, hsL⟩ := ZilberPinkModularCurves.J.latticeJInvariant_holds.2.2 L' L'' hj.symm
  have hmem : ∀ z, z ∈ L''.lattice ↔ ∃ z' ∈ L'.lattice, s * z' = z := by
    intro z
    have := congrArg (fun S : Set ℂ => z ∈ S) hsL
    simpa using this
  have hLL' : ∀ z ∈ L.lattice, z ∈ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have hLL'' : ∀ z ∈ L.lattice, z ∈ L''.lattice := fun z hz => (hL'' z).2 ⟨0, by simpa using hz⟩
  have hNL'' : ∀ z ∈ L''.lattice, (N : ℂ) * z ∈ L.lattice := by
    intro z hz
    obtain ⟨k, hk⟩ := (hL'' z).1 hz
    have e : (N : ℂ) * z = ((N : ℤ) : ℂ) * (z - k * w'') + (k : ℂ) * ((N : ℂ) * w'') := by
      push_cast; ring
    rw [e]
    exact L.lattice.add_mem (intCast_mul_mem_lattice L _ hk) (intCast_mul_mem_lattice L _ hNw'')
  obtain ⟨n, hn⟩ := hnocm ((N : ℂ) * s) (fun z hz => by
    rw [mul_assoc]
    exact hNL'' _ ((hmem _).2 ⟨z, hLL' z hz, rfl⟩))
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hn0 : n ≠ 0 := by
    rintro rfl; rw [Int.cast_zero] at hn; exact hs0 ((mul_eq_zero.mp hn).resolve_left hN0)
  have hg : 0 < Int.gcd n N := Int.gcd_pos_iff.mpr (Or.inl hn0)
  set g : ℤ := (Int.gcd n N : ℤ)
  have hga : n = g * (n / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left n N)).symm
  have hgb : (N : ℤ) = g * ((N : ℤ) / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right n N)).symm
  have hcop : Int.gcd (n / g) ((N : ℤ) / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a := n / g
  set b := (N : ℤ) / g
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hgz : g ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hgz
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hga; exact hn0 hga
  have hb0 : b ≠ 0 := by rintro h; rw [h, mul_zero] at hgb; exact hN.ne' (by exact_mod_cast hgb)
  have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have hb0' : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
  have hsab : s = (a : ℂ) / b := by
    have e1 : (N : ℂ) * s = (g : ℂ) * a := by rw [hn]; exact_mod_cast hga
    have e2 : (N : ℂ) = (g : ℂ) * b := by exact_mod_cast hgb
    rw [e2, mul_assoc] at e1
    have e3 := mul_left_cancel₀ hg0 e1
    rw [eq_div_iff hb0']
    linear_combination e3
  have huv' : (u : ℂ) * a + (v : ℂ) * b = 1 := by exact_mod_cast huv
  have hA : (a.natAbs) = 1 := by
    refine unit_of_div L L' w hL' a ha0 fun z hz => ?_
    obtain ⟨z', hz', hzz⟩ := (hmem z).1 (hLL'' z hz)
    have hz2 : z = (a : ℂ) * z' / b := by rw [← hzz, hsab]; ring
    have h1 : (a : ℂ) * z' / b / a = z' / b := by field_simp
    have e : z / a = (u : ℂ) * z + (v : ℂ) * z' := by
      calc z / a = z' / b := by rw [hz2, h1]
        _ = z' / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (u : ℂ) * ((a : ℂ) * z' / b) + (v : ℂ) * z' := by
          rw [mul_add]; congr 1
          · ring
          · field_simp
        _ = (u : ℂ) * z + (v : ℂ) * z' := by rw [← hz2]
    rw [e]
    exact L'.lattice.add_mem (intCast_mul_mem_lattice L' u (hLL' z hz)) (intCast_mul_mem_lattice L' v hz')
  have hB : (b.natAbs) = 1 := by
    refine unit_of_div L L'' w'' hL'' b hb0 fun z hz => ?_
    have hsz : s * z ∈ L''.lattice := (hmem _).2 ⟨z, hLL' z hz, rfl⟩
    have e : z / b = (v : ℂ) * z + (u : ℂ) * (s * z) := by
      calc z / b = z / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (v : ℂ) * z + (u : ℂ) * (s * z) := by
          rw [hsab, mul_add, add_comm]; congr 1
          · field_simp
          · ring
    rw [e]
    exact L''.lattice.add_mem (intCast_mul_mem_lattice L'' v (hLL'' z hz)) (intCast_mul_mem_lattice L'' u hsz)
  have hw''L'' : w'' ∈ L''.lattice := (hL'' w'').2 ⟨1, by simp⟩
  obtain ⟨z', hz', hzz⟩ := (hmem _).1 hw''L''
  have hw''L' : w'' ∈ L'.lattice := by
    have hs1 : s = 1 ∨ s = -1 := by
      rw [hsab]
      rcases Int.natAbs_eq_iff.mp hA with h1 | h1 <;> rcases Int.natAbs_eq_iff.mp hB with h2 | h2 <;>
        simp [h1, h2]
    rcases hs1 with h | h
    · rw [← hzz, h, one_mul]; exact hz'
    · rw [← hzz, h, neg_one_mul]; exact L'.lattice.neg_mem hz'
  obtain ⟨k, hk⟩ := (hL' w'').1 hw''L'
  have hfix : ZilberPinkModularCurves.G.mapFix σ l hs P = ZilberPinkModularCurves.G.psiL L l w'' := by
    show cast _ (ZilberPinkModularCurves.G.legendrePointMap₃ σ l P) = _
    rw [← hw'']
    exact cast_psi L (σ l) l hs w''
  rw [hfix]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
  obtain ⟨hadd, -, -⟩ := IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg l L hcub
  have e : w'' = (k : ℂ) * w + (w'' - k * w) := by ring
  rw [e]
  show _ = IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L (IsogenyEstimate.a2 l) (IsogenyEstimate.Leg l) ((k : ℂ) * w + (w'' - k * w))
  rw [hadd, (hker _).2 hk, add_zero]
  exact (psi_zsmul l L hcub k w).symm

end

end ZilberPinkModularCurves.G.LegendreParameterAndFactorials

namespace ZilberPinkModularCurves.G

theorem stableCyclicSubgroup_of_galoisTransport (h : G1) : G3stab := LegendreParameterAndFactorials.stab_of h.1

end ZilberPinkModularCurves.G
