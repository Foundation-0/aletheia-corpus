import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded

variable {A : Host} {n : ℕ} {L : LiftScale A n}

private theorem gap_pos (hU : L.Units) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.U_ge.1
  linarith [hU.size.2.2.2]

private theorem one_le_scale (hU : L.Units) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.U_ge.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := gap_pos hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem loss_nonneg (hU : L.Units) : 0 ≤ L.loss := by
  unfold LiftScale.loss
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [one_le_scale hU])) (Nat.cast_nonneg _)

private theorem orderLowering_conditions_of_bounds (hU : L.Units) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (norms_le_uniformBound : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.Ok z a (L.S.κ * D + k' * L.loss) k := by
  refine ⟨hcard, norms_le_uniformBound, ha, ?_, hk⟩
  have hUlarge : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.U_ge.1
  have hJ := one_le_scale hU
  have hκ0 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have hkU : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ0 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.loss ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold LiftScale.loss
    have hUpos : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hkU hUpos.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold LiftScale.top
  nlinarith [mul_le_mul_of_nonneg_left hUlarge hl]

private theorem sum_orders_le (order : OrderFacts) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (orders (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem frameAt_one (P : A.FieldPair) : FrameAt P (fun _ _ : Unit => (1 : A.O)) := by
  unfold FrameAt IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem orders_unit (j : Fin n) :
    orders (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [orders]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [orders, h', h]

private theorem sharp_fresh (basic : LiftBasic) (sharpB : SharpBasic) (hU : L.Units)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.Sharp (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.O)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (sharpB L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.O)) (fun _ => 0) 0 0).1
        frameAt_one
    exact ((sharpB L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := gap_pos hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← orders_unit] at hl
    unfold LiftScale.Sharp
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := loss_nonneg hU
    push_cast
    linarith

private theorem sharp_fresh_mul (basic : LiftBasic) (sharpB : SharpBasic) (hU : L.Units)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.O) (hδ : δ ≠ 0)
    (hlog : logNorm δ ≤ L.J) :
    L.Sharp (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := sharp_fresh basic sharpB hU hB m hm
  have hx := gap_pos hU
  have hdet : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((sharpB L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [hdet]; exact hδ) (by rw [hdet]; exact hlog)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.O)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem liftLowerOf : LiftLowerOf := by
  intro house basic remove order moves gain sharpB A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh hY1 hY2 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := gap_pos hU
  have hJ := one_le_scale hU
  have hY0 : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) hY1
  have hlog : logNorm δ ≤ L.J := (house δ δ).2.1.trans hlh
  have hcnt := hR.cnt
  have hW := sharp_fresh_mul basic sharpB hU hB (by omega) m hmn δ hδ hlog
  have norms_le_uniformBound : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.big l
    · change L.x ≤ 3 * L.x
      linarith
  have hcardE : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hoE : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have hsumE : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hok : L.Ok (Sum.elim z fun _ : Unit => 3 * L.x) (orders (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.loss) (c + 2) :=
    orderLowering_conditions_of_bounds hU _ _ _ _ _ (by omega) norms_le_uniformBound (sum_orders_le order _ hoE (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have hsumS := ((sharpB L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 hok hW
  have hmv : L.Moves (Sum.elim z fun _ : Unit => 3 * L.x) (blockRows w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine moves L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, hF1, hF2⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact hF1 l
    · rw [hF2 β]
      simp
  have hroom : L.Room (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨hcardE, norms_le_uniformBound, hoE, hsumE, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := gain L hU (Sum.elim z fun _ : Unit => 3 * L.x) (blockRows w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) hroom hm1 hmv
    hY1 hY2 hsumS
  have hrows : (blockRows w fun _ _ : Unit => δ) =
      Sum.elim (fun β => blockRows w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => blockRows w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold LiftScale.Sharp at hg
  rw [hrows] at hg
  have hdet : (Matrix.of fun b b' : Unit => form (fun b => blockRows w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, form, Fintype.sum_sum_type, blockRows]
  have hsw :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have hyp460 := orderLowering_conditions_of_bounds hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (orders (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) norms_le_uniformBound
    (sum_orders_le order _ (fun β => hoE _) hsw) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := remove L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => blockRows w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => blockRows w (fun _ _ : Unit => δ) (Sum.inr b))
    (orders (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ hyp460 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [form, Fintype.sum_sum_type, blockRows])
    (by rw [hdet]; exact hδ)
    (by rw [hdet]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      orders (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = orders (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [orders]
    · simp [orders, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.Sharp (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => blockRows w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold LiftScale.Sharp
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := loss_nonneg hU
    push_cast
    linarith
  have hupd : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have hupdle : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((sharpB L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [form, Fintype.sum_sum_type, blockRows]) norms_le_uniformBound (by omega) hupd
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end AbcNumberFields.DegreeFree.Layer.Bounded
