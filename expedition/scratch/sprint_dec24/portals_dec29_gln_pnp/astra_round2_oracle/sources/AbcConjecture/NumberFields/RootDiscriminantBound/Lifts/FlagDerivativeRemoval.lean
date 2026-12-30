import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open NumberField UniformInequality

private theorem card_filter_card_le (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_filter_card_le r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_jetIndex_le (m r : ℕ) : Fintype.card (JetIndex m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (JetIndex m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_filter_card_le r m

private theorem sum_update_add {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sum_subtype_le {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

set_option maxHeartbeats 1000000 in
theorem liftStripOf : LiftStripOf := by
  intro hBuild hLower hBasic A n L hL H T G c₀ hF j hj
  have hUlarge : 100 ≤ L.U := hL.U_ge.1
  have hn : 0 < n := hL.U_ge.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have hLH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hJU : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hHJ : 4 * H ≤ L.J := hF.size.1
  have hℓ0 : 0 ≤ G.ℓ := G.weight.1
  have hℓr : G.ℓ * G.r ≤ H := G.weight.2
  have hcnt : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hUlarge
  have hU1 : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hℓ0 (Nat.cast_nonneg _)) hℓr
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hrP : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hjP : (G.r + 1) ^ j ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj
  have hK : Fintype.card (JetIndex j G.r) ≤ (G.r + 1) ^ n :=
    (card_jetIndex_le j G.r).trans hjP
  have hrU' : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := hrP
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := hcnt
  have hrU : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hrU'
  have hnP : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ hcnt
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have hU15 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ hU1 (by norm_num)
  have hU30 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ hU1 (by norm_num)
  have hU36 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ hU1 (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have hx15 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hU15 hx0; linarith
  have hx30 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hU30 hx0; linarith
  have hx36 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hU36 hx0; linarith
  have hrx : (4 * (G.r : ℝ) + 6) * L.x ≤ 5 * (L.U * L.x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * (G.r : ℝ) + 6 ≤ 5 * L.U) hx0
    linarith
  have hTc : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := hBuild L hL G c₀ hF Finset.univ 0 j (by rw [hTc]; omega) hj
  rw [hTc] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree

  let rows : Unit ⊕ JetIndex j G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective rows := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [rows, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [rows, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have hzero : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range rows →
      j - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [rows, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have hrow := ((hBasic L hL _ _ _ _ _).2 tree).2.2.2.1 rows hrows hzero
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let w2 : Unit ⊕ JetIndex j G.r → Finset (Fin G.r) → A.O := fun β J => jetRow G.s (rows β).1 J
  let S₀ : ℕ := ∑ I : JetIndex j G.r, (j - I.1.card)
  have hS₀ : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : JetIndex j G.r, j := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (JetIndex j G.r) * j := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have hsum2 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ rows) β
      = j + S₀ := by
    simp [Fintype.sum_sum_type, rows, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have norms_le_uniformBound : ∀ I : Finset (Fin G.r), L.x ≤ graded L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hℓ0) hℓr
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold graded
    nlinarith
  have hvar := ((hBasic L hL _ _ _ _ _).2 hrow).2.2.2.2.1 vars w2
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold form
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => norms_le_uniformBound I.1) hcard (fun β => (Nat.sub_le _ _).trans hj)
    (by rw [hsum2]; nlinarith)

  let fl := G.flag j hj
  let Gm : Matrix (Unit ⊕ JetIndex j G.r) (Unit ⊕ JetIndex j G.r) A.O :=
    Matrix.fromBlocks 1 0 0 fl.g
  have hdet : Gm.det = fl.g.det := by
    simp [Gm, Matrix.det_fromBlocks_zero₂₁]
  have hdet0 : Gm.det ≠ 0 := by rw [hdet]; exact fl.unit.ne_zero
  have hJ0 : 0 ≤ L.J := by linarith
  have hdetJ : logNorm Gm.det ≤ L.J := by
    rw [hdet]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : lp (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [lp, h]
    simp only [logNorm, h1, zero_div]
    exact hJ0
  have hadapt : ∀ β β', Gm β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ rows) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ rows) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [Gm] at h
    · simp [Gm] at h
    · have := fl.adapted I I' (by simpa [Gm] using h)
      simp only [Function.comp, rows, Sum.elim_inr]
      omega
  have hchg := ((hBasic L hL _ _ _ _ _).2 hvar).2.2.1 Gm (fun β => (Nat.sub_le _ _).trans hj)
    hdet0 hdetJ hadapt norms_le_uniformBound (by rw [Fintype.card_finset, Fintype.card_fin]; omega)

  let W := Gm * Matrix.of w2
  let zz : Finset (Fin G.r) → ℝ := graded L.J (G.ℓ + 4 * L.x)
  have hW0 : ∀ J, W (Sum.inl ()) J = jetRow G.s ∅ J := by
    intro J
    simp [W, Gm, w2, rows, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, form W (Sum.inl ()) v = value G.s v := by
    intro v
    simp only [form, value, hW0]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, form W (Sum.inr I) v = jetForm G.s fl.g I v := by
    intro I v
    simp only [form, jetForm, W, Gm, w2, rows, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

  let M : ℕ := Finset.univ.sup fl.rank + 1
  have hM : ∀ I, fl.rank I < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fl.rank) (Finset.mem_univ I))
  let rk : Unit ⊕ JetIndex j G.r → ℕ := Sum.elim (fun _ => M) fl.rank
  let ord : (JetIndex j G.r → ℕ) → Unit ⊕ JetIndex j G.r → ℕ := fun o => Sum.elim (fun _ => j) o
  let E₀ : ℝ := ∑ I : JetIndex j G.r, ((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)
  let Dof : (JetIndex j G.r → ℕ) → ℝ :=
    fun o => j * L.J + E₀ + ∑ I, (o I : ℝ) * (L.J - fl.wt I)
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ j - 3 + 1 + 1
  let cOf : (JetIndex j G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hcard0 : ∀ I : JetIndex j G.r, (I.1.card : ℝ) ≤ G.r := by
    intro I
    have := Finset.card_le_univ I.1
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hnPR : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by
    exact_mod_cast (by nlinarith : 24 * (n * (G.r + 1) ^ n) ≤ L.U)
  have hnnP : (n : ℝ) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hE₀ : |E₀| ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by
    calc |E₀| ≤ ∑ I : JetIndex j G.r, |((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : JetIndex j G.r, (n : ℝ) * (2 * H) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have hI : (I.1.card : ℝ) < j := by exact_mod_cast I.2.2
          have h1 : |(j : ℝ) - I.1.card| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
          have hw := abs_le.1 (fl.wt_le I)
          have h3 : G.ℓ * I.1.card ≤ H := le_trans (mul_le_mul_of_nonneg_left (hcard0 I) hℓ0) hℓr
          have h4 : 0 ≤ G.ℓ * I.1.card := mul_nonneg hℓ0 (Nat.cast_nonneg _)
          have h2 : |fl.wt I - G.ℓ * I.1.card| ≤ 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (Fintype.card (JetIndex j G.r) : ℝ) * ((n : ℝ) * (2 * H)) := by simp
      _ ≤ ((G.r + 1) ^ n : ℕ) * ((n : ℝ) * (2 * H)) := by gcongr
      _ = ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by push_cast; ring
  have hDof : ∀ o : JetIndex j G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |Dof o| ≤ L.U * L.J := by
    intro o ho
    have hQ0 : 0 ≤ ∑ I, (o I : ℝ) * (L.J - fl.wt I) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.1 (fl.wt_le I)).2])
    have hQ1 : ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
      calc ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ∑ I, (o I : ℝ) * (L.J + H) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.1 (fl.wt_le I)).1]) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * (L.J + H) := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
            gcongr
            exact_mod_cast ho.trans hS₀
    have hE := abs_le.1 hE₀
    have hJ1 : (j : ℝ) * L.J ≤ n * L.J := mul_le_mul_of_nonneg_right hjn hJ0
    have hj0 : 0 ≤ (j : ℝ) * L.J := mul_nonneg (Nat.cast_nonneg _) hJ0
    have hk : ((n * (G.r + 1) ^ n : ℕ) : ℝ) * H ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hk2 : (n : ℝ) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right hnnP hJ0
    have hk3 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right hnPR hJ0
    have hup : Dof o ≤ L.U * L.J / 4 := by simp only [Dof]; linarith
    have hlo : -(L.U * L.J / 4) ≤ Dof o := by simp only [Dof]; linarith
    have := abs_le.2 ⟨hlo, hup⟩
    linarith

  have hsumK : ∀ (a : ℕ) (o : JetIndex j G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + S₀ := by
    intro a o ho
    refine (sum_subtype_le (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have hq1 : (c₀ + 3) * (G.r + 1) ^ j ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by nlinarith
  have hq2 : 3 ≤ (c₀ + 3) * (G.r + 1) ^ j := by
    have : 1 ≤ (G.r + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have hcnt2 : c₁ + 8 * S₀ + 10 ≤ L.U := by
    have h2 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
      refine le_trans (le_of_eq ?_) hcnt; ring
    have h6 : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
      Nat.le_mul_of_pos_left _ hn
    simp only [c₁]
    omega
  have hroom : ∀ (a : ℕ) (o : JetIndex j G.r → ℕ), (∀ I, o I ≤ j) → ∑ I, o I ≤ S₀ →
      L.Room zz (fun β : {β // a ≤ rk β} => ord o β.1) (Dof o) (cOf o) := by
    intro a o hle ho
    refine ⟨?_, norms_le_uniformBound, ?_, ?_, hDof o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj
      · exact (hle I).trans hj
    · have := hsumK a o ho
      nlinarith
    · have : cOf o ≤ c₁ + 8 * S₀ := by simp only [cOf]; omega
      omega

  have hstep : ∀ (a : ℕ) (I : JetIndex j G.r) (o : JetIndex j G.r → ℕ), fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j) → ∑ I', o I' ≤ S₀ →
      L.Sharp zz (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (Dof o) (cOf o) →
      L.Sharp zz (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (Dof (Function.update o I (o I - 1))) (cOf (Function.update o I (o I - 1))) := by
    intro a I o hIa hI0 hlow hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hw := abs_le.1 (fl.wt_le I)
    have hY1 : (L.U : ℝ) ^ 15 * L.x ≤ L.J - fl.wt I - (4 * G.r + 6) * L.x := by linarith
    have hrx0 : 0 ≤ (4 * (G.r : ℝ) + 6) * L.x := by positivity
    have hY2 : L.J - fl.wt I - (4 * G.r + 6) * L.x ≤ 2 * L.J := by linarith
    have hlh : lh (fl.step I) ≤ L.J := by
      have h1 : lh (fl.step I) ≤ H := by
        unfold UniformInequality.lh
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact max_le (Real.one_le_exp hH0) (fl.step_ne I).2
      linarith
    have hmoves : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zz l)) ∧
          ∀ β : {β // a ≤ rk β}, form (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then N * fl.step I else 0 := by
      intro N hN
      obtain ⟨c, hval, hform, hhigh, hwtc⟩ := fl.shift I N
      refine ⟨c, fun l => ?_, fun β => ?_⟩
      · have hB : |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H ≤
            Real.exp (L.J - (4 * G.r + 5) * L.x) := by
          have h1 : |(N : ℝ)| * Real.exp (fl.wt I) ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) := by
            calc |(N : ℝ)| * Real.exp (fl.wt I)
                ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) * Real.exp (fl.wt I) := by
                  gcongr
              _ = Real.exp (L.J - (4 * G.r + 6) * L.x) := by rw [← Real.exp_add]; ring_nf
          have h2 : Real.exp H ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) :=
            Real.exp_le_exp.2 (by linarith)
          have h3 : (2 : ℝ) ≤ Real.exp L.x := by linarith [Real.add_one_le_exp L.x]
          calc |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H
              ≤ 2 * Real.exp (L.J - (4 * G.r + 6) * L.x) := by linarith
            _ ≤ Real.exp L.x * Real.exp (L.J - (4 * G.r + 6) * L.x) := by gcongr
            _ = Real.exp (L.J - (4 * G.r + 5) * L.x) := by rw [← Real.exp_add]; ring_nf
        have hl : (l.card : ℝ) ≤ G.r := by
          have := Finset.card_le_univ l
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have hlx : L.x * l.card ≤ L.x * G.r := mul_le_mul_of_nonneg_left hl hx0
        calc |(c l : ℝ)| * Real.exp (5 * L.x)
            = |(c l : ℝ)| * Real.exp (G.ℓ * l.card) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (L.J - (4 * G.r + 5) * L.x) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              gcongr
              exact (hwtc l).trans hB
          _ = Real.exp (L.J - (4 * G.r + 5) * L.x + (5 * L.x - G.ℓ * l.card)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (zz l) := by
              refine Real.exp_le_exp.2 ?_
              simp only [zz, graded]
              nlinarith
      · rcases β with ⟨⟨⟩ | I', hβ⟩
        · have hne : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [hne, ↓reduceIte]
          change form W (Sum.inl ()) c = 0
          rw [hWl, hval]
        · change form W (Sum.inr I') c = _
          rw [hWr]
          by_cases hII : I' = I
          · subst hII
            simp [α, hform]
          · have hne : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact hII this.symm
            simp only [hne, ↓reduceIte]
            refine hhigh I' (lt_of_le_of_ne ?_ fun h => hII (fl.rank_inj h).symm)
            have : a ≤ fl.rank I' := hβ
            omega
    have hlow1 := hLower L hL hF.base.1 zz (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α (fl.step I) (L.J - fl.wt I - (4 * G.r + 6) * L.x) (Dof o) (cOf o)
      (hroom a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := hsumK a o hsum; nlinarith) hI0 (fl.step_ne I).1 hlh hY1 hY2 hmoves hS
    have hsh := ((hBasic L hL _ _ _ _ _).2 hlow1).2.1
    have hord : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have hne : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne hne]
        rfl
      · by_cases hII : I' = I
        · subst hII
          simp [α, ord]
        · have hne : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact hII this
          rw [Function.update_of_ne hne]
          simp [ord, Function.update_of_ne hII]
    rw [hord] at hsh
    have hs1 := sum_update_add o I (o I - 1) (fun k _ => k)
    have hs2 := sum_update_add o I (o I - 1) (fun k I' => (k : ℝ) * (L.J - fl.wt I'))
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hs2
    refine ((hBasic L hL _ _ _ _ _).2 hsh).1 _ _ ?_ ?_
    · simp only [Dof]
      linarith
    · simp only [cOf]
      omega
  let Inv : ℕ → (JetIndex j G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j) ∧ ∑ I', o I' ≤ S₀ ∧
      L.Sharp zz (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (Dof o) (cOf o)
  have hstepInv : ∀ a I o, fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o hIa hI0 ⟨hlow, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hstep a I o hIa hI0 hlow hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact hlow I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := sum_update_add o I (o I - 1) (fun k _ => k)
      omega
  have hiter : ∀ a I (k : ℕ) o, fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o hIa hk h
      have h1 := hstepInv a I o hIa (by omega) h
      have h2 := ih _ hIa (by simp [hk]) h1
      rwa [Function.update_idem] at h2

  let oinit : JetIndex j G.r → ℕ := fun I => j - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j - x.1.card : ℕ) : ℝ) * graded L.J (G.ℓ + 4 * L.x) x.1 ≤ Dof oinit := by
    rw [← Fintype.sum_of_injective rows hrows
      (fun β => ((j - (rows β).1.card : ℕ) : ℝ) * graded L.J (G.ℓ + 4 * L.x) (rows β).1) _
      (fun x hx => by simp [hzero x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j - (rows (Sum.inl u)).1.card : ℕ) : ℝ) *
        graded L.J (G.ℓ + 4 * L.x) (rows (Sum.inl u)).1 = j * L.J := by
      simp [rows, graded]
    rw [Fintype.sum_sum_type, hinl]
    simp only [Dof, E₀, oinit]
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun I _ => ?_)
    have hI : I.1.card ≤ j := I.2.2.le
    have hI' : (I.1.card : ℝ) ≤ j := by exact_mod_cast hI
    have h0 : 0 ≤ ((j : ℝ) - I.1.card) * (L.x * I.1.card) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (Nat.cast_nonneg _))
    simp only [rows, Sum.elim_inr, graded]
    rw [Nat.cast_sub hI]
    nlinarith
  have init : Inv 0 oinit := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((hBasic L hL _ _ _ _ _).2 hchg).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hord : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ rows) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord oinit β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [rows, ord, oinit]
    rw [hord] at h0
    refine ((hBasic L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ M → ∃ o, Inv a o := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨oinit, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho⟩ := ih (by omega)
      obtain ⟨o', ho', hzero'⟩ : ∃ o', Inv a o' ∧ ∀ I, fl.rank I = a → o' I = 0 := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hiter a I _ o hI rfl ho, fun I' hI' => ?_⟩
          have : I' = I := fl.rank_inj (hI'.trans hI.symm)
          subst this
          simp
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨hlow, hle, hsum, hS⟩ := ho'
      refine ⟨o', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hlow I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((hBasic L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ M by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, hlow, hle, hsum, hS⟩ := hout M le_rfl
  have ho0 : ∀ I, o I = 0 := fun I => hlow I (hM I)
  let f : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inl (), le_rfl⟩
  have hfin := ((hBasic L hL _ _ _ _ _).2 hS).2.2.2.1 f (fun _ _ _ => rfl) (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨(), rfl⟩ hn
    · exact ho0 I)
  have hrow0 : (fun β : {β // M ≤ rk β} => W β.1) ∘ f = fun _ : Unit => jetRow G.s ∅ := by
    funext _ J
    exact hW0 J
  rw [hrow0] at hfin
  refine ((hBasic L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · simp only [Dof, ho0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [fl.total]
  · have h1 : cOf o ≤ c₁ + 8 * S₀ := by simp only [cOf]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    simp only [c₁] at h1
    omega

end AbcNumberFields.DegreeFree.Layer.Bounded
