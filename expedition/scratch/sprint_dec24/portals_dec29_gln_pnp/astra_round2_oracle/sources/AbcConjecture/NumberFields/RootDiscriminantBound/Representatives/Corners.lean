import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar)
open AbcNumberFields.G (Blk BlockVariableName)

private theorem le_smul_step_zero {L : Type*} [RkLat L] (c : ℝ≥0) (x : Fil L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [HCone.zero_smul, Fil.zero_step]
    simp
  · rw [Fil.smul_step hc, zero_div]
    exact h

private theorem le_box_step_zero {L : Type*} [RkLat L] (x y : Fil L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := Fil.inf_step_le_box x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem sum_ite_val_eq_le_one (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem wt_zero_insert {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : Blk dep → ℝ≥0) (c : Blk dep) (s : Finset (Blk dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, bo⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem exists_rep_box_corners {A : Host} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : Ctx A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → IVar}
    {w : BlockVariableName dep → 𝒜 → A.O} (hR : StandardRepLaws K F w) (hfr : ∀ P, FrameAt P w) (x : Blk dep → A.M.F)
    (r : Blk dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.IsStandardRep F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (Blk dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.IsStandardRep F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (Blk dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [Fil.zero_step]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.IsStandardRep F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [wt_zero_insert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact le_box_step_zero _ _ (le_smul_step_zero _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem sum_abs_wt_sub_le_one {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : Blk dep → ℝ≥0) (α : BlockVariableName dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_ite_val_eq_le_one n (G.Blk.j α.1))
  obtain ⟨β, bo⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem cornerOf : CornerOf := by
  intro gramBounds rungCombinatoricsOf₂ standardRepLaws₂ rowFacts boxMoves rpDist A n ι _ _ K dep τ a hN hS V t ht
  have hRL := rungCombinatoricsOf₂ K dep τ hN hS
  have hR : StandardRepLaws K a.F (K.rows (BlockVariableName dep)) := standardRepLaws₂ K hN a.F (K.rows (BlockVariableName dep))
  have hw : ∀ P, FrameAt P (K.rows (BlockVariableName dep)) := ((rowFacts K).1 (BlockVariableName dep)).frame
  have hNm : Fintype.card (BlockVariableName dep) ≤ K.Q ^ 15 := hRL.card.2.2
  have hBlk : Fintype.card (Blk dep) ≤ K.Q ^ 15 := by
    have h := hNm
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with hNdef
  have hN1 : 1 ≤ N := hN.nat_one_le_pow 20
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hQ21 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.nat_mul_pow_le (i := 20) (j := 21) (by norm_num)
    omega
  have hc59 : (Fintype.card (Blk dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (Blk dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.nat_mul_pow_le (i := 15) (j := 16) (by norm_num)
      have := hN.nat_one_le_pow 15
      omega
    calc (Fintype.card (Blk dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ hQ21
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.Q_ge; omega) (by norm_num)
  have hc60 : Fintype.card (Blk dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (hc59.trans (Nat.pow_le_pow_right (by have := hN.Q_ge; omega) (by norm_num)))
  let r : Blk dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.IsStandardRep a.F (K.rows (BlockVariableName dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.er 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, hstep⟩ := exists_rep_box_corners hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.er 60) (hN.geomScale_pos 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact hc60)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.IsStandardRep a.F (K.rows (BlockVariableName dep)) (G.wt dep 0 t) (V.x 0 t) (K.er 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have hNx := hR.smul _ _ _ _ _ N hxt
    have fam : K.S.Fam a.F ((10 : ℕ) * K.π) :=
      ((boxMoves K hN).2 a.F a.zF a.conf hNm).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (rpDist K hN a.F _ _ _ _ _ _ _ _ _ _ _ fam hNx hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (gramBounds K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : BlockVariableName dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (sum_abs_wt_sub_le_one N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hNm
    set u := K.er 10 with hu
    have hu1 : 1 ≤ u := hN.one_le_geomScale (by norm_num)
    have hlam : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.pow_mul_geomScale (a := 10) (i := 0) (j := 10) rfl, Ctx.Nums.geomScale_zero]
    have hgd' : gd K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : gd K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.n_mul_kap_le
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : BlockVariableName dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [hlam]
        have hQ := hN.Q_pos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have hE40 : (N : ℝ) * K.er 60 = K.er 40 := by
      rw [hNdef, Nat.cast_pow]
      exact hN.pow_mul_geomScale (a := 20) rfl
    have hE25 : (K.Q : ℝ) ^ 15 * K.er 40 = K.er 25 := hN.pow_mul_geomScale (a := 15) rfl
    have hcardR : (Fintype.card (Blk dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hBlk
    have hE : ((Finset.univ : Finset (Blk dep)).card : ℝ) * (N * K.er 60 + 1) ≤
        K.er 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, hE40, ← hE25]
      have := mul_le_mul_of_nonneg_right hcardR (by linarith [hN.geomScale_pos 40] : (0 : ℝ) ≤ K.er 40 + 1)
      linarith
    have h40 : K.er 40 ≤ u := hN.geomScale_antitone (by norm_num)
    have h25 : K.er 25 ≤ u := hN.geomScale_antitone (by norm_num)
    have hP15 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.one_le_pow 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.mul_pow_le (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.mul_pow_le (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have hDle : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) hP15
      have hdist' : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          gd K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.er 60 + ((Finset.univ : Finset (Blk dep)).card : ℝ) * (N * K.er 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [hE40] at hdist'
      rw [hE40] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, HCone.dist_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNpos]
    have hNR : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hNdef, Nat.cast_pow]
    rw [hNR]
    exact hDle
  ·
    refine le_smul_step_zero _ _ (hstep S fun b _ => ?_)
    have h := hS' b
    have hval : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.lev 0 (Pi.single b 1) 0) := by
      change A.mvS (a.mv 0) _ = _
      rw [a.mv_zero]
      exact A.act.one Unit _
    rw [hval] at h
    have hl : (0 : ℝ) ≤ (V.lev 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.win 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end AbcNumberFields.DegreeFree.Layer.Bounded
