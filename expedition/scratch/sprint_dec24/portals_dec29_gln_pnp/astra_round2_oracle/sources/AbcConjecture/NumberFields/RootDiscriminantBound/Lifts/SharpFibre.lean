import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.AllDegrees.SingleScale.SharpFibre

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone Hadamard AbcNumberFields.DegreeFree.Layer.LiftSharp
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

set_option maxHeartbeats 1000000 in
theorem halfLabelUnits {A : Host} {n : ℕ} {L : LiftScale A n} (h : L.Units) : LiftSharp.Units L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, nU⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, mg, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, lP, -, -⟩, ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1 : (1 : ℝ) ≤ L.U := by linarith
  have pw : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1 hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have m6 : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [pw (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (m6.trans (pow_le_pow_right₀ U1 hi))
  have lam0 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lam1 : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have J1 : 1 ≤ L.J := (one 36).trans J
  have rg : m * L.ρ ≤ L.S.Rm := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have rg' : (m : ℝ) * L.ρ ≤ L.S.Rm := by exact_mod_cast rg
  have ρ4 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [pw (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have R1 : (1 : ℝ) ≤ L.S.Rm := by exact_mod_cast L.S.one_le
  have c0 := L.S.laws.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.Rm : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) rg' 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.Rm → L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have X0 : 0 ≤ L.S.c₀ * (L.S.Rm : ℝ) ^ 3 := by positivity
  have lg : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have mρ : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have hJ : L.J ≤ L.h := by
    rw [LiftScale.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ U1 (show 3 ≤ 30 by norm_num)]) (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftScale.top, LiftScale.h]; field_simp
  have μ0 : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have eε : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftScale.ε]; field_simp
  have ε25 : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← eε, ← pow_add]; exact lam) (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ rg, ?_, ?_, by exact_mod_cast ρ4⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, μ0⟩, ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [pw (show 6 < 7 by norm_num), pw (show 7 < 8 by norm_num), pw (show 8 < 9 by norm_num), pw (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.lP - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [pw (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) lP]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [pw (show 1 < 4 by norm_num)]
  · rw [← hm, twistedFiberError]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12) (mul_nonneg (by linarith) (lg (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) R1)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((lg (by linarith)).2.trans (by linarith)) (lg (by linarith)).1 (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (lg (by linarith)).1 ((lg (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [pw (show 0 < 12 by norm_num)]) rg' (by positivity) (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (pw (show 18 < 60 by norm_num)) X0
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, curveMargin, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) mρ
    have t := term (i := 60) (lg one').1 ((lg one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ U1 (show 6 ≤ 60 by norm_num)]) rg' (by positivity) (by positivity)))
    have hT : L.J ≤ L.top := hJ.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [pw (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have T0 : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.η_pos.le
    have a₁ := mul_le_mul_of_nonneg_right rg' T0
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [pw (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith) (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ U1 (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) μ0) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.η_pos.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨lam0.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ U1 (show 6 ≤ 30 by norm_num)]
  · intro r e r0 e0 he r₁ r₂
    rw [eK, LiftScale.κ₁, ← hε] at *
    have nU' : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) r0 two_ne_zero).1 (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ r0 (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.κ_nonneg (by positivity)) (by positivity)
        _ = _ := by rw [eε]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [eε]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [eε]; ring
    have Uε : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le U1
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [pw (show 5 < 25 by norm_num), one 5]) (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) lam0.le).trans_eq (by rw [eε]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 := fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (pw hij) (sq_nonneg ε))
    have w₆ := w (show 6 < 9 by norm_num)
    have w₇ := w (show 7 < 9 by norm_num)
    have w₈ := w (show 8 < 9 by norm_num)
    have w₉ := w (show 9 < 10 by norm_num)
    have p₉ : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (pw (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨lam0, lo, by linarith, by linarith, by linarith⟩

theorem liftSharpOf : LiftSharpOf := by
  intro most house point move boxes fibreRed half finish A n L hN 𝒜 _ _ z z' w j u D c ok gap u0 hu lift Z conf
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.O) = plane w 0 := by
    funext b l
    cases b <;> cases l <;> simp [plane]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z conf
  obtain ⟨K, un⟩ : ∃ K, LiftSharp.Units L K := ⟨_, halfLabelUnits hN⟩
  have M := most L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have cU : (c : ℝ) ≤ L.U := by exact_mod_cast ok.cnt
  have π0 := hN.prob.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have fam : L.S.Fam Z L.π := fun P hP => ((boxes Z _ L.x conf).1 L.S ok.big P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.prob.1)⟩
  obtain ⟨N, hNv⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [hNv]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), hNv]
    omega
  have moves : ∀ v, ∃ g : GG, Off (mvF g Z) (app (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((boxes Z _ L.x conf).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.prob.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [gap α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using moves
  have pieces : ∀ v : Fin (K + 2), ∃ y', A.Obj L.ρ (share v * A.D y) y' ∧ dist y' (share v • y) ≤ 2 := fun v => by
    unfold share
    split_ifs
    · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, near⟩ := A.exists_round_smul fin lab.within 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, near⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj near using pieces
  obtain ⟨C⟩ := L.S.laws.curve.exist (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [hNv, hNv] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.mv _, TameOperations.intLab_mv (obj v).2.1 _⟩
  have sumD : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.D_mv (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, sum_share]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.O) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have lhu : UniformInequality.lh (u : A.O) ≤ L.J := by
    have := (house (0 : A.O) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right cU un.height.1
  have red := fibreRed L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (sumD.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.lost.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.lost.1]) fun _ _ h => h
  have labels : ∀ P ∈ L.S.W, L.S.RepAt P Z (plane w 0) (planeWeight j) y (c * L.ε) (100 * L.π) → ∀ E,
      HatAt ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.reduceFiltration₂ P (g v • y)) (L.S.pt (plane w (N v)) (planeWeight j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.reduceFiltration₂ P (g v • p v)) (share v • A.reduceFiltration₂ P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ conf.1 (off v) (pulls_shift w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← Host.reduceFiltration_smul, show (share v • g v • y : A.M.F) = g v • share v • y from (A.toLeveledPartitionPartyModel.mv_smul _ _ _).symm]
      refine ((Host.lipschitzWith_reduceFiltration P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact near v⟩
  have frames : ∀ P ∈ L.S.W, FrameAt P (plane w 0) → ∀ t, FrameAt P (plane w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := fam P hP
    have := ((point L.S P _ E hP f hE.1).shear (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show shearO (fun _ : Unit => false) (fun _ => true) (fun _ => t) (plane w 0) = plane w t by
      funext b l; cases b <;> cases l <;> simp [plane, shearO]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), share v := ⟨_, rfl⟩
  have ek : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, sum_share]
  have track : ∀ P ∈ L.S.W, L.S.RepAt P Z (plane w 0) (planeWeight j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : Witt P.1))) ∧ dist (A.reduceFiltration₂ P (C.fib u))
        (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (g v • p v)) (residuePoint (P.2 u))) ≤ 1 → ∀ E, HatAt ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.reduceFiltration₂ P (C.fib u)) (k • L.S.pt (plane w u) (planeWeight j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := dist_fibre_le (x := A.reduceFiltration₂ P (C.fib u)) (s := (u : A.O)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (labels P hP h.1 E hE).1 (labels P hP h.1 E hE).2 h.2.2.2
      rw [ek, hk]
      linarith [un.track.2.2]
  have height : A.D (C.fib u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.exist good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.lost.2.2.2) un.lost.2.2.1)
    obtain ⟨E, hE₀⟩ := fam P hP
    have hE : HatAt ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨hE₀.1, hE₀.2.trans (by linarith)⟩
    have hx := hx.trans un.track.2.1
    have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.track.1.le
    have bounds := gramDist_planeWeight_sq_bounds j L.S
    obtain ⟨lam0, lo, small, G₁, G₂⟩ := un.gain (gd L.S (planeWeight j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right cU un.track.1.le)
      bounds.1 (bounds.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.κ_nonneg)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (planeWeight j) (planeWeight j)).2
    have moved : ∀ (a : GG) (x : A.M.F), nrm (a • x) = nrm x := fun a x =>
      (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 (by rw [← coneInner_self, ← coneInner_self]; exact A.toLeveledPartitionPartyModel.inner_move_move₃ a x x)
    have r0 := (half_pos lam0).trans_le lo
    have low := le_nrm_mul hP hE.1 h.1 inj unit (labels P hP h E hE).1 (labels P hP h E hE).2 hx half r0 small
      (fun v => (Host.norm_reduceFiltration P _).trans (moved _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have same : nrm (A.reduceFiltration₂ P (C.fib u)).ctr = nrm (C.fib u).ctr := by
      rw [Fil.ctr, Host.reduceFiltration_mean, ← Host.reduceFiltration_addConst, Host.norm_reduceFiltration, Fil.ctr]
    have up : nrm (C.fib u).ctr ≤ k * (gd L.S (planeWeight j) 0 + (c * L.ε + L.ε / 2)) := by
      have tri : nrm (A.reduceFiltration₂ P (C.fib u)) ≤ _ + HCone.nrm (k • L.S.pt (plane w u) (planeWeight j) P E) :=
        dist_triangle (A.reduceFiltration₂ P (C.fib u)) (k • L.S.pt (plane w u) (planeWeight j) P E) 0
      rw [Host.norm_reduceFiltration, nrm_smul, (hr u).1] at tri
      linarith [Fil.norm_centered_le hm (C.fib u), track P hP ⟨h, inj, unit, hx⟩ E hE]
    have sumN : ∑ v, nrm (g v • p v).ctr ≤ (2 + K / 2) * nrm y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (share v : ℝ) * nrm y + 2) fun v _ => ?_).trans_eq ?_
      · have tri : nrm (p v) ≤ _ + HCone.nrm (share v • y) := dist_triangle (p v) (share v • y) 0
        rw [nrm_smul] at tri
        linarith [Fil.norm_centered_le hm (g v • p v), moved (g v) (p v), near v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_share]
        simp
        ring
    rw [same] at low
    have k0 := L.S.κ_nonneg
    have gain := mul_sub_le (S := ∑ v, nrm (g v • p v).ctr) (nrm_nonneg _) k.coe_nonneg (by linarith [un.track.1]) lam0 lo up
      (by linarith [mul_le_mul_of_nonneg_right sumN r0.le]) (by positivity) G₁ G₂
    have law := L.S.laws.curve.gain C u u0 neg
    have := mul_le_mul_of_nonneg_left gain (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [ek] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', rep'⟩ := finish L hN Z Z id (plane w u) (plane w u) (planeWeight j) (C.fib u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, ek]; positivity) (L.S.laws.curve.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [Window.pt, (L.S.cont P hP).jets.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact track P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.track.2.1⟩ E hE⟩) fam conf.1
    (le_trans (show pr (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [JetTheory.pr]) π0.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at rep'

end AbcNumberFields.DegreeFree.Layer.Bounded
