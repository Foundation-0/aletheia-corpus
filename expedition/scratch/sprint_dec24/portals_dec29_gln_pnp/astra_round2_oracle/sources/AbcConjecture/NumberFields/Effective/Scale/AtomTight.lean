import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

theorem phi_le_of_deg_eq (t2 : T2) {A : Arith} (d : Degree A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).vol p = 0) {T T' : A.M.Sub Unit} (hdeg : d.deg T' = d.deg T) :
    Phi d q p T - Real.log (q : ℕ) * (√(ValLat.d1 T T') * dist p Chain.o) ≤ Phi d q p T' := by
  have h := (t2 A d q p p hp hp).2.2.1 T T'
  have hlog : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 hlog
  rw [mul_sub] at hb
  simp only [Phi, hdeg]
  linarith

theorem log_mul_sqrt_le {A : Arith} {d : Degree A} {n : ℕ} {K : Ctx d n} (hN : K.Nums) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.er 7 * K.J := by
  have hQ := hN.pow_pos' 15
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have hlog : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hJ := hN.J_pos
  have hl := hN.lam_pos
  have h8 : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h8' := (hN.pow_pos' 8).ne'
  have h7' := (hN.pow_pos' 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg hlog hr0) (by positivity)
    _ = K.er 7 * K.J := by
        rw [Ctx.er, Ctx.lam, h8]
        field_simp

theorem d1_le_of_track (tw : TrackWords) {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : Anchor K dep τ) (hN : K.Nums)
    (hS : Shape K dep τ) {T T' : A.M.Sub Unit} {U : UniformFamilySubobject₂ A n (BlockVariableName dep)}
    (h : a.WordReducesWithinAuxPrime T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.WordReducesWithinAuxPrime T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    ValLat.d1 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.nat_mul_pow_le (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (tw a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h60 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.pow_pos' 32) (hN.pow_le_pow (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 := hN.mul_div_le zero_le_one (by norm_num)
  have h30 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.pow_pos' 30) (hN.pow_le_pow (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.pow_pos' 32)).le
  linarith

theorem er_mul_J_sum_le {A : Arith} {d : Degree A} {n : ℕ} {K : Ctx d n} (hN : K.Nums) :
    K.er 4 * K.J + K.er 7 * K.J + K.er 10 * K.J ≤ K.er 2 * K.J := by
  have h1 := hN.er_anti_of_le (i := 4) (j := 7) (by norm_num)
  have h2 := hN.er_anti_of_le (i := 7) (j := 10) (by norm_num)
  have h3 := hN.hundred_mul_er_le_of_lt (i := 2) (j := 4) (by norm_num)
  have h4 := hN.errorUnit_pos₂ 4
  have h := mul_le_mul_of_nonneg_right (show K.er 4 + K.er 7 + K.er 10 ≤ K.er 2 by linarith) hN.J_pos.le
  rw [add_mul, add_mul] at h
  exact h

theorem atomTightOf : AtomTightOf := by
  intro kits tw tv A d n ι _ _ K dep τ a hN hS V z x hz hx hcase
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  set l := V.lev x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have htight : -(K.er 4 * K.J) ≤ Phi d a.q a.Λ T₀ := V.tight _ _ _ hb
  have hadm0 : a.Adm 0 := fun i => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := tv a hN hS V
  have hone : ∀ T, mvS A (a.mv 0) T = T := fun T => by
    rw [a.mv_zero]
    exact A.act.one Unit T
  have hword : A.Word T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.mv_off 0 hadm0)).1.1
    rwa [hone] at this
  have hinv : ∀ g : GG, Phi d a.q (g • a.Λ) (mvS A g T₀) = Phi d a.q a.Λ T₀ :=
    fun g => (kits.exact.t1 A d a.q g a.Λ).2.1 T₀ hword
  have hdeg : ∀ g : GG, d.deg (mvS A g T₀) = d.deg T₀ := fun g => d.act g T₀ hword
  have hvol : ∀ g : GG, (A.pl a.q).vol (g • a.Λ) = 0 := fun g => (A.vol_smul a.q g a.Λ).1.trans a.vol
  have hsum := er_mul_J_sum_le hN
  have hJ := hN.J_pos
  have he7 := hN.errorUnit_pos₂ 7
  have he10 := hN.errorUnit_pos₂ 10
  have h10J := mul_pos he10 hJ
  show -(K.er 2 * K.J) ≤ Phi d a.q (a.mv z • a.Λ) (mvS A (a.mv x.y) T₀)
  rcases hcase with hy | ⟨hy, hst⟩ | ⟨hz0, hsm⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, hone]
    have hT1 := (hv1 (a.mv z) z x.s x.t l hW (a.mv_off z hz)).2 hst
    have hT0 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.mv_off 0 hadm0)).2 hst
    rw [hone] at hT0
    have hd : ValLat.d1 (mvS A (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 := d1_le_of_track tw a hN hS hT1 hT0
    have hc := phi_le_of_deg_eq kits.exact.t2 d (hvol (a.mv z)) (T := mvS A (a.mv z) T₀) (T' := T₀)
      (hdeg (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) Chain.o = dist a.Λ Chain.o := by
      calc dist (a.mv z • a.Λ) Chain.o = dist (a.mv z • a.Λ) (a.mv z • (Chain.o : A.X a.q)) := by
            rw [(A.vol_smul a.q (a.mv z) Chain.o).2]
        _ = dist a.Λ Chain.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) Chain.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.lip
    have hm : Real.log (a.q : ℕ) * (√(ValLat.d1 (mvS A (a.mv z) T₀) T₀) * dist (a.mv z • a.Λ) Chain.o) ≤
        K.er 7 * K.J := log_mul_sqrt_le hN hd dist_nonneg hlip
    have hc' : Phi d a.q a.Λ T₀ - Real.log (a.q : ℕ) * (√(ValLat.d1 (mvS A (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) Chain.o) ≤ Phi d a.q (a.mv z • a.Λ) T₀ := hc
    clear hv1 hT1 hT0 hc hlip hdist hinv hdeg hvol hone hword
    linarith
  · rw [hz0, a.mv_zero, one_smul]
    obtain ⟨h, hhd, hoff⟩ := a.small x.y hsm
    have hTh := (hv1 h x.y x.s x.t l hW hoff).1
    have hTg := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.mv_off x.y hxa)).1
    have hd : ValLat.d1 (mvS A h T₀) (mvS A (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      d1_le_of_track tw a hN hS hTh hTg
    have hc := phi_le_of_deg_eq kits.exact.t2 d a.vol (T := mvS A h T₀) (T' := mvS A (a.mv x.y) T₀)
      ((hdeg (a.mv x.y)).trans (hdeg h).symm)
    have hm := log_mul_sqrt_le hN hd dist_nonneg a.lip
    have hmove := (kits.exact.t2 A d a.q a.Λ (h • a.Λ) a.vol (hvol h)).1 (mvS A h T₀)
    rw [hinv, dist_comm] at hmove
    have hmv := (abs_le.1 hmove).1
    clear hv1 hTh hTg hoff hinv hdeg hvol hone hword hmove
    linarith

end AbcNumberFields.E.Scale
