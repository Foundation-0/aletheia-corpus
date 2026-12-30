import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements

open scoped NNReal
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E
open AbcNumberFields.E.FreeScale (eta lamOf)

private theorem twenty_le_t {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScale.FreeScaleData d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.hBig.t_ge.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem t_pow_le_J {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScale.FreeScaleData d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.hBig.b_ge
  exact (pow_le_pow_right₀ (by linarith [twenty_le_t W]) (by omega)).trans W.hBig.pow_b

private theorem card_biUnion_bad_le {n : ℕ} {t J : ℝ} (ht : 0 < t) (hJ : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * LiftSum.primes J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (LiftSum.primes J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * LiftSum.primes J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have hsum_le : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have htinv : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [htinv]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (LiftSum.primes J))
  have hJ4 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hJ5 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) hsum_le
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * LiftSum.primes J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (LiftSum.primes J : ℝ) / 50 + J ^ 5 := by linarith

private theorem liftDegreeError_nonneg_and_le {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScale.FreeScaleData d n) :
    0 ≤ W.aLW ∧ W.aLW ≤ ((lamOf W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.hBig
  have hb := hB.b_ge
  have ht20 := twenty_le_t W
  have ht0 : 0 ≤ W.t := by linarith
  have ht1 : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have haL : W.aLW = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold FreeScale.FreeScaleData.aLW
    ring
  rw [haL]
  refine ⟨by positivity, ?_⟩
  have hb19 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg ht0 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ ht1 (by omega)
  have hJ31 : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg ht0 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := t_pow_le_J W (by norm_num)
  exact FreeScale.FreeScaleData.lift_constantTerm_bound W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ ht1 hb19
    (pow_nonneg ht0 _) hB.pow_C hJ31 hc₀ hB.t_ge.2.2 FreeScale.le_lamOf

theorem exists_lev_window (hWin : GoodWindowPrimes) (hLi : FreeScale.LevLifts) (hCb : FreeScale.WindowCurveBound)
    (hZ : FreeScale.LevZeta) (hK : FreeScale.KapNum)
    {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScale.FreeScaleData d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : Lev d n, Num S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ windowPrimes W.J ∧ S.κ' = WittJets.windowFirstMoment (eta W.t) W.Λ ∧ S.lam = (lamOf W.b W.t : ℝ≥0) := by
  have hB := W.hBig
  have hb := hB.b_ge
  have ht20 := twenty_le_t W
  have ht0 : 0 ≤ W.t := by linarith
  have htpos : 0 < W.t := by linarith
  have hJpos : 0 < W.J := by linarith [hB.J_ge]
  have hJ1 : 1 ≤ W.J := by linarith [hB.J_ge]
  have hJgeSq : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) ht20 4
    have := t_pow_le_J W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have ht2J : W.t ^ 2 ≤ 2 * W.J := by linarith [t_pow_le_J W (i := 2) (by norm_num)]
  have ht3J : W.t ^ 3 ≤ W.J := t_pow_le_J W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y W.ρLW ∧
        d.D y ≤ (1 + W.hLW) * ((j : ℕ) + 1) * FreeScale.kap W.t W.Λ * z + W.aLW ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * LiftSum.primes W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ windowPrimes W.J, P ∉ B → ∃ E,
          HatAt ((P : ℕ) ^ n) (fun _ : Unit => JetTheory.sized z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.eLW := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := hLi W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := hLi W j (W.t ^ 2) le_rfl ht2J
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyB using hlift
  set bad : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have hbad : (bad.card : ℝ) ≤ (LiftSum.primes W.J : ℝ) / 50 + W.J ^ 5 :=
    card_biUnion_bad_le htpos hJpos ht3J hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := hyB z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, hwin⟩ := hWin W.J hJgeSq bad hbad
  have hsub : windowPrimes W.J \ bad ⊆ windowPrimes W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := windowPrimes W.J \ bad
    pmin := ⌈W.J ^ 10⌉₊
    lP := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, hlog⟩ := hwin P (hsub hP)
      exact ⟨hceil, hlog.trans (by linarith [hB.log_le])⟩
    lam := (lamOf W.b W.t : ℝ≥0)
    κ := FreeScale.kap W.t W.Λ
    κ₁ := FreeScale.kap₁ W.t W.Λ
    κ' := WittJets.windowFirstMoment (eta W.t) W.Λ
    κ_nonneg := le_trans (by positivity) hKW.1
    eX := W.eXW
    ζ := W.ζ
    ζ' := W.ζ'
    isZeta := fun P hP => (hZ W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := hZ W P (hsub hP)
      exact hunit
    exact := fun P hP => (hZ W P (hsub hP)).2.1
    near := fun P hP => by
      obtain ⟨-, -, hnear, -⟩ := hZ W P (hsub hP)
      exact hnear
    eCB := W.freeScaleCurveBoundError
    cb := fun P hP => (hCb W).1 P (hsub hP)
    sizes := 𝔖
    sizes_nonneg := fun z hz => le_trans (pow_nonneg ht0 2) (h𝔖 z hz).1
    ρL := W.ρLW
    hL := W.hLW
    aL := W.aLW
    eL := W.eLW
    πL := W.J⁻¹ ^ 4
    lift := y
    liftConditions := by
      intro z hz j
      obtain ⟨hfin, hlab, hdeg, -, hnear⟩ := hyB z j (h𝔖 z hz)
      refine ⟨hfin, hlab, hdeg,
        fun P hP => hnear P (hsub hP) fun hPB => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hPB⟩⟩
    Rm := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    Dm := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    η_pos := pow_pos (inv_pos.2 hJpos) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      win := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := hwin P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      lP := rfl
      c₀ := hB.t_ge.2.2
      lam := NNReal.coe_natCast _
      kap := ?_
      eX := ?_
      eCB := ?_
      ρL := Nat.floor_le (pow_nonneg ht0 _)
      hL := rfl
      aL := ?_
      eL := ?_
      πL := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      Rm := rfl
      Dm := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold FreeScale.FreeScaleData.eXW eta
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (hCb W).2
  · exact liftDegreeError_nonneg_and_le W
  · unfold FreeScale.FreeScaleData.eLW
    have hb5 : 5 ≤ W.b := by omega
    refine FreeScale.FreeScaleData.lift_error_bound W.t _ (W.b - 5) ht20 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hb5]
    exact FreeScale.le_lamOf

end AbcNumberFields.DegreeFree
