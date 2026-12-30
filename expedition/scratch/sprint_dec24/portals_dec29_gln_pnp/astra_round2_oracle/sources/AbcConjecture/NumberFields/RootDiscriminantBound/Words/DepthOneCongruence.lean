import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas
import AbcConjecture.Foundations.WittJets.LiouvillePoints.Locality

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep wtN AdmissibleWeights)
open AbcNumberFields.G (Blk BlockVariableName)

namespace Congruence

private theorem exists_unique_blk {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : Blk dep, G.Blk.l b₀ = l ∧ G.Blk.j b₀ = 0 ∧ ∀ β : Blk dep, G.Blk.l β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

private theorem natWeight_eq_orderClassWeight {n o : ℕ} (ho : o < n) (i : ℕ) :
    (wtN (n := n) o i : Fin n → ℝ≥0) = orderClassWeight ⟨o, ho⟩ i := by
  funext j
  unfold wtN orderClassWeight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

variable {A : Host} {n : ℕ}

private theorem val_add (K : Ctx A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [Ctx.val, add_mul, Finset.sum_add_distrib]

private theorem val_zero (K : Ctx A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [Ctx.val]

private theorem val_single (K : Ctx A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.O) := by
  simp [Ctx.val, Pi.single_apply, K.mon_empty]

private theorem shear_frame_eq_frame {ι : Type} [DecidableEq ι] (K : Ctx A n) {dep : ι → ℕ} {l : ι}
    {b₀ : Blk dep} (hb₀ : G.Blk.l b₀ = l) (huniq : ∀ β : Blk dep, G.Blk.l β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.O) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (hval : K.val (z' l) = K.val (z l) + c) :
    shearO (fun _ : Unit => ((b₀, false) : BlockVariableName dep)) (fun _ => (b₀, true)) (fun _ => c)
      (frW K dep z) = frW K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [shearO, frW, G.fr]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [shearO, frW, G.fr, hb₀, hval, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.Blk.l β ≠ l := fun h => hβ (huniq β h)
      have hne : ((b₀, false) : BlockVariableName dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [shearO, frW, G.fr, hne, hoff _ hl]

private theorem rel_le_one (X Y : A.M.Sub Unit) : ValLat.rel X Y ≤ 1 := by
  have mass : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have h₁ := RkLat.val_le_mass X
  have h₂ := RkLat.val_nonneg (X ⊓ Y)
  rw [ValLat.rel]
  linarith

private theorem logHouse_val_le (house : HouseFacts) (K : Ctx A n) (hN : K.Nums) (c : K.C → ℤ) (X : ℝ)
    (hX : 0 ≤ X) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp X) :
    lh (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have hJQ : 0 ≤ K.J / K.Q := div_nonneg hN.J_pos.le hN.Q_pos.le
  have hterm : ∀ I, lh ((c I : A.O) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.O) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.O) 0).2.2.2.2.2.2.1 (c I) X hX (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.O) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.O) * K.mon I)
    (X + K.J / K.Q) (by positivity) hterm).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hpow : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 hpow
    have hr := hN.field.2.1
    linarith
  simp only [Ctx.val]
  linarith

private theorem node_bound {K : Ctx A n} (hN : K.Nums) {len G lu r : ℝ}
    (hlen : len ≤ G * lu * r) (hG0 : 0 ≤ G) (hGQ : G ≤ K.Q * K.lam) (hlu0 : 0 ≤ lu)
    (hlu : lu ≤ K.zX) (hr : r ≤ 1) : len ≤ 3 * K.er 2 * K.J := by
  have hJpos := hN.J_pos
  have hzX : K.zX ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.zs.2.1, hN.zs.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.er 59 * K.J := by
    rw [Ctx.Nums.geomScale_eq_div_pow]
    have := (hN.pow_pos' 59).ne'
    field_simp
  have h₁ : G * lu * r ≤ G * K.zX := by
    have := mul_le_mul_of_nonneg_left hlu hG0
    have h0 : 0 ≤ G * lu := mul_nonneg hG0 hlu0
    nlinarith
  have h₂ : G * K.zX ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul hGQ hzX (by linarith [hN.zs.1]) (mul_nonneg hN.Q_pos.le hN.lam_pos.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.geomScale_antitone (i := 2) (j := 59) (by norm_num)) hJpos.le
  have h₄ := mul_pos (hN.geomScale_pos 2) hJpos
  linarith

private theorem mid_bound {K : Ctx A n} (hN : K.Nums) {mid Lw Dx Df hg mg : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.er 4 ≤ Lw)
    (hcL : Lw * mid ≤ K.k * Dx - Df + mg) (hHL : K.k * (hg - 3 * K.er 9 * K.lam * K.J) ≤ Df)
    (hDx : Dx ≤ hg + K.er 60 * K.lam * K.J) (hmg : mg ≤ K.J) : mid ≤ 5 * K.er 5 * K.J := by
  have hkR : (0 : ℝ) < K.k := one_pos.trans_le hk
  have hJpos := hN.J_pos
  have hprod : K.er 4 * K.er 5 = K.er 9 * K.lam := Ctx.Nums.geomScale_mul_geomScale 4 5
  have hk9 : K.J ≤ K.k * K.er 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.er 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.one_le_geomScale (by norm_num))) hN.one_le_lam
    exact le_mul_of_one_le_left hJpos.le h₂
  have h60 : (K.k : ℝ) * (K.er 60 * K.lam * K.J) ≤ K.k * (K.er 9 * K.lam * K.J) := by
    have h₁ := hN.geomScale_antitone (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.lam_pos.le) hJpos.le
    exact mul_le_mul_of_nonneg_left h₂ hkR.le
  have hDk := mul_le_mul_of_nonneg_left hDx hkR.le
  have hLw : (K.k : ℝ) * K.er 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.er 4 * mid ≤ (K.k : ℝ) * K.er 4 * (5 * K.er 5 * K.J) := by
    have e : (K.k : ℝ) * K.er 4 * (5 * K.er 5 * K.J) = 5 * (K.k * K.er 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.er 4 * (5 * K.er 5 * K.J) = 5 * (K.k * (K.er 4 * K.er 5) * K.J) by
        ring, hprod]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos hkR (hN.geomScale_pos 4))

private theorem ends_bound {K : Ctx A n} (hN : K.Nums)
    {lXY lXF lFY lFS lSY G r₁ r₂ d₁ d₂ : ℝ} (t₁ : lXY ≤ lXF + lFY) (t₂ : lFY ≤ lFS + lSY)
    (l₁ : lXF ≤ G * r₁) (l₂ : lSY ≤ G * r₂) (hmid : lFS ≤ 5 * K.er 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.er 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (dB : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.er 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : lXY ≤ 3 * K.er 2 * K.J := by
  have hJpos := hN.J_pos
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.mul_div_le (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.mul_div_le (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.pow_pos' 4).ne'
  have hl0 := hN.lam_pos.ne'
  have hr₁' : 2 * (2 * K.er 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [Ctx.Nums.geomScale_eq_div_pow]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.er 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [Ctx.Nums.geomScale_eq_div_pow]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at dB
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have hQJ : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.Q_pos
    have := hN.lam_pos
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) hQJ
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.er 3 * K.J := by
    rw [Ctx.Nums.geomScale_eq_div_pow]
    have := (hN.pow_pos' 3).ne'
    field_simp
    ring
  have hfin : 90 * K.er 3 * K.J + 5 * K.er 5 * K.J ≤ 3 * K.er 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.hundred_mul_geomScale_le (i := 2) (j := 3) (by norm_num)) hJpos.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.hundred_mul_geomScale_le (i := 2) (j := 5) (by norm_num)) hJpos.le
    have h₄ := mul_pos (hN.geomScale_pos 2) hJpos
    linarith
  linarith

end Congruence

theorem congruenceOf : CongruenceOf := by
  intro house mildClosure standardRepLaws₂ rowFacts stdRepFrame translateCurveRep heightLower trackStep trackWords trackVal A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz hdep hv hu hGlog hgQ hG₁ hG₂ hs
  obtain ⟨b₀, hb₀l, hb₀j, hb₀u⟩ := Congruence.exists_unique_blk hdep
  have hsb : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hb₀l]
    · have hβl : G.Blk.l β ≠ l := fun h => hβ (hb₀u β h)
      simp [hβ, hβl]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : Blk dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hsb β]
    constructor
    · split_ifs <;> simp
    · simp
  have hwok : AdmissibleWeights s (0 : Blk dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hsb b₀]; simp)⟩
  have mk := mildClosure K hN
  obtain ⟨-, hframe⟩ := rowFacts K
  have laws := K.S.laws
  obtain ⟨hslim, hrpx, hDx, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, AbcFoundations.JetTheory.Loc (a.F α) := a.conf.1
  have hQPositive := hN.Q_pos
  have hJpos := hN.J_pos
  have hk2 : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.nat_mul_pow_le (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have hkpos : 0 < K.k := by omega
  have hkR : (0 : ℝ) < K.k := by exact_mod_cast hkpos
  have hkexp : (K.k : ℝ) ≤ Real.exp K.zX := hN.nodes.2.2.2.2.1
  have hzX12 : K.zX ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left hJpos.le (hN.pow_pos' 12)
      (hN.pow_le_pow (i := 12) (j := 60) (by norm_num))
    linarith [hN.zs.2.1, hN.zs.2.2.1]
  have hsig : K.sig ≤ K.lam := by linarith [hN.sig_bounds.2, hN.lam_pos]
  have hsigpos := hN.sig_pos
  have hGQ : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul hgQ hsig hsigpos.le hQPositive.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hv (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have hlenLe := laws.len.le a.q (u ^ G₀)
  have hlenUG : ∀ X Y : A.M.Sub Unit,
      A.B.lenOff a.q (u ^ G₀) X Y ≤ G₀ * logNorm u * ValLat.rel X Y := by
    intro X Y
    rw [← hGlog]
    exact (hlenLe X Y huG).2
  have hadm2 : ∀ z' : ι → K.C → ℤ, a.Adm z' → IsAdmissibleNumerator K a.q a.Mx 2 z' := by
    intro z' h l' I
    have h₁ := h l' I
    have h₂ : (0 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.Mx l' * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
      positivity
    simp only [Nat.cast_one, one_mul] at h₁
    push_cast
    linarith
  have hlu0 : 0 ≤ logNorm u := (house u 0).1
  let zv : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let Nv : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have hN0 : ∀ v, Nv v ≠ 0 := fun v => by simp only [Nv]; omega
  by_cases hnode : ∃ v, -K.val (z l) = ((Nv v : ℤ) : A.O)
  ·
    obtain ⟨v, hv'⟩ := hnode
    have hval' : K.val (z l) = ((-(Nv v) : ℤ) : A.O) := by rw [Int.cast_neg, ← hv', neg_neg]
    have hsmall : logNorm u ≤ K.zX := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hv hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.O) 0).2.2.2.2.2.2.1 (-(Nv v)) K.zX (by linarith [hN.zs.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [Nv]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [hval'] at h₁ h₂
      linarith
    exact Congruence.node_bound hN (hlenUG _ _) (Nat.cast_nonneg G₀) hGQ hlu0 hsmall
      (Congruence.rel_le_one _ _)
  simp only [not_exists] at hnode
  have hzv : ∀ v, IsAdmissibleNumerator K a.q a.Mx 2 (zv v) := by
    intro v l' I
    have h₁ := hz l' I
    have hq1 : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.Mx l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.zX ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 hzX12
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have hsingle : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.Mx l' * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((zv v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [zv, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.Mx l' * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by linarith
  have hvalv : ∀ v, K.val (zv v l) = K.val (z l) + ((Nv v : ℤ) : A.O) := by
    intro v
    simp only [zv, Nv, Pi.add_apply, Pi.single_eq_same]
    rw [Congruence.val_add, Congruence.val_single]
  have hpull : ∀ v, Off (mvF (a.mv (zv v)) a.F) (app (frV K dep (zv v)) a.F) K.π ∧
      Pulls (frV K dep (zv v)) (K.rows (BlockVariableName dep))
        (shearO (fun _ : Unit => ((b₀, false) : BlockVariableName dep)) (fun _ => (b₀, true))
          (fun _ => ((Nv v : ℤ) : A.O)) (frW K dep z)) := by
    intro v
    refine ⟨a.mv_off _ (hzv v), ?_⟩
    have hp := (hframe dep (zv v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [Congruence.shear_frame_eq_frame K hb₀l hb₀u z (zv v) _ (fun l' hl' => by
      simp [zv, Pi.single_eq_of_ne hl']) (hvalv v)]
  have hil : Interlace (fun j : Fin n => G.wt dep s 0 (((b₀, false) : BlockVariableName dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : BlockVariableName dep), j)) := by
    have ho : G.Blk.j b₀ < n := by rw [hb₀j]; exact hN.n_pos
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : BlockVariableName dep), j)) =
        wtN (G.Blk.j b₀) (0 + 1) := by
      funext j
      simp [G.wt, wtN, hb₀j, hsb]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : BlockVariableName dep), j)) =
        wtN (G.Blk.j b₀) 0 := by
      funext j
      simp [G.wt, wtN, hb₀j]
    rw [e₁, e₀, Congruence.natWeight_eq_orderClassWeight ho, Congruence.natWeight_eq_orderClassWeight ho]
    exact interlace_orderClassWeight _ 0
  obtain ⟨C, hCD, hCfib⟩ := translateCurveRep K hN a.F (K.rows (BlockVariableName dep)) (frW K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) Nv (fun v => a.mv (zv v)) (fun v => frV K dep (zv v))
    hloc (by simp) hil (fun v w h => by simpa [Nv, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [Nv]
      rw [abs_of_nonneg (by positivity)]
      omega)
    hslim hrpx (fun P => (hframe dep z z).2.2.2.2.1 P) hpull
  have hlh0 : lh (0 : A.O) ≤ 3 * K.J := by
    have := (house (0 : A.O) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have hcastN : ∀ v, (0 : A.O) ≠ ((Nv v : ℤ) : A.O) := fun v h => by
    have h' : ((Nv v : ℤ) : A.O) = 0 := h.symm
    exact hN0 v (by exact_mod_cast h')
  have hlogq : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hlhz : lh (K.val (z l)) ≤ 3 * K.J := by
    have hX : 0 ≤ a.Mx l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by positivity
    have hb := Congruence.logHouse_val_le house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
      rwa [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hq _)])
    have h₁ := (a.mx l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left hJpos.le (by norm_num) hN.Q_ge'
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left hJpos.le hQPositive
        (by simpa using hN.pow_le_pow (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.J_ge
      have := hN.mul_pow_le (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.Q_ge']
    linarith
  have hlogu : logNorm u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hv hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have hshear0 := Congruence.shear_frame_eq_frame K hb₀l hb₀u z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have hshearS := Congruence.shear_frame_eq_frame K hb₀l hb₀u z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, Congruence.val_zero, add_neg_cancel])
  have hlhs : lh (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact hlhz
  have hrp₀ := hCfib 0 hlh0 hcastN
  rw [hshear0] at hrp₀
  have hrpS := hCfib (-K.val (z l)) hlhs hnode
  rw [hshearS] at hrpS
  have hcond : ∀ β, s β ≤ (0 : Blk dep → ℝ≥0) β ∨
      Function.update z l 0 (G.Blk.l β) = (0 : ι → K.C → ℤ) (G.Blk.l β) := by
    intro β
    by_cases hβ : G.Blk.l β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have hrpS' := stdRepFrame K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ hcond hrpS
  have rk := standardRepLaws₂ K hN a.F (frW K dep z)
  have rkR := standardRepLaws₂ K hN a.F (K.rows (BlockVariableName dep))
  have rk0 := standardRepLaws₂ K hN a.F (frW K dep 0)
  have hpullb := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at hpullb
  have hback := rk.back (frV K dep z) (frV K dep (-z)) (K.rows (BlockVariableName dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.mv_off z (hadm2 z hz)) ((hframe dep z z).2.2.1) hpullb hrp₀
  have he50 : (K.k : ℝ) * (2 * K.er 60) ≤ K.k * K.er 50 := by
    have h₁ := hN.hundred_mul_geomScale_le (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.geomScale_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) hkR.le
  have he52 : (K.k : ℝ) * (2 * K.er 60) ≤ K.k * K.er 52 := by
    have h₁ := hN.hundred_mul_geomScale_le (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.geomScale_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) hkR.le
  have hQ10 : 2 ≤ K.Q ^ 10 := by
    have := hN.nat_mul_pow_le (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := heightLower a hN shape K.k s 0 ((a.mv z)⁻¹ • C.fib 0) hkpos hwk
    (rkR.mono _ _ _ _ _ _ _ _ hback he50 (by norm_num) hQ10)
  rw [(mk.mv (a.mv z)⁻¹ (C.fib 0) hrp₀.1.1).1] at hHL
  have hce := hN.ceil_geomScale_four_bounds
  obtain ⟨c, hc₁, hc₂, hcL⟩ := laws.curve.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.er 4⌉₊)
    ((K.k : ℤ) * V.lev s 0 b - ((K.k * ⌈K.er 4⌉₊ : ℕ) : ℤ)) hk2 (neg_ne_zero.2 hv)
    (dvd_neg.2 hu) hN0 hnode (Nat.mul_pos hkpos hce.2.2.1)
  have hsumD : ∑ v, A.D (a.mv (zv v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [hsumD] at hcL
  have hc₁' : (K.k : ℤ) * V.lev s 0 b - (K.k : ℤ) * (⌈K.er 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hc₂' : c ≤ (K.k : ℤ) * V.lev s 0 b := by
    push_cast at hc₂
    linarith
  have hcR₁ : (K.k : ℝ) * (V.lev s 0 b : ℝ) - (K.k : ℝ) * (⌈K.er 4⌉₊ : ℝ) < c := by
    exact_mod_cast hc₁'
  have hcR₂ : (c : ℝ) ≤ (K.k : ℝ) * (V.lev s 0 b : ℝ) := by exact_mod_cast hc₂'
  have hdev : -(⌈K.er 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.lev s 0 b ∧
      (c : ℝ) / K.k - V.lev s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.lev s 0 b = ((c : ℝ) - K.k * V.lev s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hkR]
      linarith
    · rw [div_le_iff₀ hkR]
      linarith
  have hdev₁ : |(c : ℝ) / K.k - V.lev s 0 b| ≤ 2 * K.er 4 := by
    rw [abs_le]
    constructor <;> linarith [hdev.1, hdev.2, hce.2.1]
  have hw₁ := V.win s 0 b
  have hw₂ := V.win s 0 (b - g)
  have ecast : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have hdev₂ : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.lev s 0 (b - g)| ≤
      5 * K.er 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [ecast]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.one_le_geomScale (i := 4) (by norm_num)
    constructor <;> linarith [hdev.1, hdev.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := trackStep a hN shape K.k 2 z s 0 (C.fib 0) c (V.lev s 0 b) (2 * K.er 4) hkpos hwok
    (rk.mono _ _ _ _ _ _ _ _ hrp₀ he52 (by norm_num) le_rfl) hdev₁
  have ts₂ := trackStep a hN shape K.k 2 0 s 0 (C.fib (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.lev s 0 (b - g)) (5 * K.er 4) hkpos hwok
    (rk0.mono _ _ _ _ _ _ _ _ hrpS' he52 (by norm_num) le_rfl) hdev₂
  rw [ecast] at ts₂
  have hadm0 : a.Adm 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have tv₁ := ((trackVal a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hwok⟩).1
  have tv₂ := ((trackVal a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hadm0, hwok⟩).1
  have hQ9 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.nat_mul_pow_le (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (trackWords a hN shape).2 _ _ _ _ _ _ _ tv₁ ts₁ hQ9.1
  have dB := (trackWords a hN shape).2 _ _ _ _ _ _ _ ts₂ tv₂ hQ9.2
  have hmid := Congruence.mid_bound hN (by exact_mod_cast hkpos) (hlenLe _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 hkR.le) hcL hHL hDx
    hN.nodes.2.2.2.2.2.1
  have hGlu : (G₀ : ℝ) * logNorm u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul hGQ hlogu hlu0 (mul_nonneg hQPositive.le hN.lam_pos.le)
  have hd₁ := ValLat.rel_le_d1 (V.val ⟨z, s, 0, b⟩) ((C.fib 0).step c)
  have hd₂ := ValLat.rel_le_d1 ((C.fib (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact Congruence.ends_bound hN (laws.len.tri _ _ _ _ _ huG) (laws.len.tri _ _ _ _ _ huG)
    (hlenUG _ _) (hlenUG _ _) hmid hGlu (ValLat.rel_nonneg _ _) (ValLat.rel_nonneg _ _) hd₁ hd₂
    dA dB

end AbcNumberFields.DegreeFree.Layer.Bounded
