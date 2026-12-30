import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcNumberFields.E.Scale (wtN app)
open AbcNumberFields.E (IVar Off mvF)
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.G (Blk BlockVariableName)

section Gram
variable {A : Host} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem abs_gram_le {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |gram σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : min (x.2 : ℕ) (y.2 : ℕ) + 1 ≤ n := by have := x.2.isLt; omega
  have hm' : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  unfold gram
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm') hκ
  · simp

theorem sum_sum_ite_fst_eq (f : σ × Fin n → σ × Fin n → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) = ∑ α, ∑ j, ∑ k, f (α, j) (α, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem gam_self_le (S : Window A n) (v : σ × Fin n → ℝ) :
    Gam S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  have hκ := S.κ_nonneg
  calc Gam S v v = ∑ x, ∑ y, v x * gram σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        calc v x * gram σ n S.κ x y * v y ≤ |v x * gram σ n S.κ x y * v y| := le_abs_self _
          _ = |v x| * |gram σ n S.κ x y| * |v y| := by rw [abs_mul, abs_mul]
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_gram_le hκ x y) (abs_nonneg _))
                (abs_nonneg _)
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := sum_sum_ite_fst_eq _
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

theorem gramDist_le_of_sum_sq (S : Window A n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : gd S a b ≤ c := by
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg (Nat.cast_nonneg n) S.κ_nonneg
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 :=
    Finset.sum_le_sum fun α _ =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hB α) 2
  unfold gd
  calc √(Gam S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x) ≤ √(c ^ 2) :=
        Real.sqrt_le_sqrt ((gam_self_le S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
    _ = c := Real.sqrt_sq hc

end Gram

section Weights
variable {n : ℕ}

theorem sum_ite_val_eq_le {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  calc ((Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card : ℝ) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc
    _ = c := one_mul c

theorem sum_le_of_le_ite_add_one {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := Finset.sum_le_sum fun j _ => hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sum_ite_val_eq_le hc o

theorem natWeight_le_ite_add_one (o i : ℕ) (j : Fin n) : (wtN o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold wtN
  split_ifs <;> simp

theorem sum_natWeight_le (o i : ℕ) : ∑ j : Fin n, (wtN o i j : ℝ) ≤ i + n :=
  sum_le_of_le_ite_add_one (Nat.cast_nonneg i) o _ (natWeight_le_ite_add_one o i)

end Weights

section Laws
variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

theorem sum_sq_ite_snd (M : ℝ) :
    ∑ x : BlockVariableName dep, (if x.2 then M else 0) ^ 2 = Fintype.card (Blk dep) * M ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]

theorem gramDist_weights_lowerOrders_le (hN : K.Nums) (hS : Shape K dep τ) :
    gd K.S (a0 K dep τ) (aP K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.Q_pos
  have hc : (Fintype.card (Blk dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine gramDist_le_of_sum_sq K.S _ _ (Sum.elim (fun _ => 0) fun x : BlockVariableName dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := hN.lam_pos; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [a0, aP]
    · calc ∑ j, |(a0 K dep τ (.inr (β, false), j) : ℝ) - aP K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by simpa [a0, aP] using natWeight_le_ite_add_one (n := n) (G.Blk.j β) 0 j
        _ = _ := by simp
    · simp [a0, aP]
  · have hs : ∑ α : VariableIndex K dep, (Sum.elim (fun _ : UpperChainIndex K dep => (0 : ℝ)) (fun x : BlockVariableName dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (Blk dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hs]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (Blk dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) :=
          mul_le_mul hN.n_mul_kap_le
            (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg n) hN.n_le' 2) (by positivity) hQ.le)
            (by positivity) (by positivity)
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]

theorem pow_add_add_le (hN : K.Nums) : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h := hN.mul_pow_le (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h
  linarith [hN.one_le_Q]

theorem L_mul_gramDist_weights_le (hN : K.Nums) (hS : Shape K dep τ) :
    K.L * gd K.S (a0 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := by
  have hQ := hN.Q_pos
  have hc : (Fintype.card (Blk dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := pow_add_add_le K hN
  have hq1 : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [hN.one_le_pow 13]
  have hgd : gd K.S (a0 K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine gramDist_le_of_sum_sq K.S _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_ (by have := hN.lam_pos; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
          have := Nat.lt_succ_iff.mp i.isLt
          exact_mod_cast this
        calc ∑ j, |(a0 K dep τ (.inl (β, i), j) : ℝ) - (0 : VariableIndex K dep × Fin n → ℝ≥0) (.inl (β, i), j)|
              ≤ ∑ j : Fin n, (wtN (G.Blk.j β) ((i : ℕ) + 1) j : ℝ) := Finset.sum_le_sum fun j _ => by
                rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [a0, aY]
                split_ifs
                · exact le_rfl
                · simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := sum_natWeight_le _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [hN.n_le']
      · simp [a0]
    · have hs : ∑ α : VariableIndex K dep, (Sum.elim (fun _ : UpperChainIndex K dep => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : BlockVariableName dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (Blk dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod] <;> ring
      rw [hs]
      have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
      have h41 : 0 ≤ (K.Q : ℝ) ^ 41 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (Fintype.card (Blk dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (2 * (K.Q : ℝ) ^ 13) * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
            refine mul_le_mul hN.n_mul_kap_le (mul_le_mul (mul_le_mul hc hq1 (by positivity) hQ.le) ?_
              (by positivity) (by positivity)) (by positivity) (by positivity)
            calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 := pow_le_pow_left₀ h0 hM 2
              _ = _ := by ring
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lam / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hN.Q_ge') h41]
  calc K.L * gd K.S (a0 K dep τ) 0 ≤ K.L * ((K.Q : ℝ) ^ 21 * K.lam / 2) :=
        mul_le_mul_of_nonneg_left hgd hN.L_pos.le
    _ = (K.Q : ℝ) ^ 13 * K.L * ((K.Q : ℝ) ^ 8 * K.lam / 2) := by ring
    _ = _ := by rw [hN.pow_mul_L]; ring

theorem gramDist_topWeights_le (hN : K.Nums) (hS : Shape K dep τ) (rl : RungLaws K dep τ) (ω : ι → ℝ≥0) :
    gd K.S (th K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam := by
  have hQ := hN.Q_pos
  have hc : (Fintype.card (Blk dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := pow_add_add_le K hN
  refine gramDist_le_of_sum_sq K.S _ _ (fun x : BlockVariableName dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0) ?_
    (by have := hN.lam_pos; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [th]
    · have hr : ((rr K τ (G.Blk.l β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (rl.rungBounds (G.Blk.l β)).2.1
      calc ∑ j, |(th K dep τ ω ((β, true), j) : ℝ) - (0 : BlockVariableName dep × Fin n → ℝ≥0) ((β, true), j)|
            ≤ ∑ j : Fin n, (wtN (G.Blk.j β) (rr K τ (G.Blk.l β)) j : ℝ) := Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [th]
              split_ifs
              · exact le_rfl
              · simp
        _ ≤ ((rr K τ (G.Blk.l β) : ℕ) : ℝ) + n := sum_natWeight_le _ _
        _ ≤ _ := by simp only [if_true]; linarith [hN.n_le']
  · rw [sum_sq_ite_snd]
    have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
    have h28 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (Blk dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
          refine mul_le_mul hN.n_mul_kap_le (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 := pow_le_pow_left₀ h0 hM 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lam) ^ 2 := by nlinarith [h28]

theorem gramDist_topWeights_sub_wt_le (hN : K.Nums) (hS : Shape K dep τ) (rl : RungLaws K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    gd K.S (th K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.Blk.l β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.Q_pos
  have hc : (Fintype.card (Blk dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine gramDist_le_of_sum_sq K.S _ _ (fun x : BlockVariableName dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := hN.lam_pos; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [th, G.wt]
    · refine sum_le_of_le_ite_add_one (by norm_num) (G.Blk.j β) _ fun j => ?_
      simp only [th, G.wt, Pi.smul_apply, smul_eq_mul, if_true]
      by_cases hτ : ω (G.Blk.l β) = τ (G.Blk.l β)
      · obtain ⟨-, -, h1, h2⟩ := rl.rungBounds (G.Blk.l β)
        by_cases hj : (j : ℕ) = G.Blk.j β
        · simp only [hτ, hj, wtN, if_true]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, wtN, if_true, if_false, mul_zero]
          split_ifs <;> simp
      · have h0 : ω (G.Blk.l β) = 0 := (hω _).resolve_left hτ
        rw [if_neg hτ, h0]
        split_ifs <;> norm_num
  · rw [sum_sq_ite_snd]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [hN.n_le', hN.Q_ge']
    calc n * K.S.κ * (Fintype.card (Blk dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * (K.Q : ℝ) ^ 2)) := by
          refine mul_le_mul hN.n_mul_kap_le (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc (2 + (n : ℝ)) ^ 2 ≤ (11 / 10 * (K.Q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hn2 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]

theorem wt_le_ite {s t : Blk dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : Blk dep) (b : Bool)
    (j : Fin n) : (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.Blk.j β then 1 else 0 := by
  unfold G.wt
  dsimp only
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem gramNorm_smul_weight_le (hN : K.Nums) (hS : Shape K dep τ) (N : ℕ) (s t : Blk dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    gd K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hQ := hN.Q_pos
  have hc : (Fintype.card (Blk dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hcard : ∑ _x : BlockVariableName dep, (1 : ℝ) = 2 * Fintype.card (Blk dep) := by
    simp [Fintype.card_prod] <;> ring
  constructor
  · refine gramDist_le_of_sum_sq K.S _ _ (fun _ : BlockVariableName dep => (N : ℝ)) ?_ (by have := hN.lam_pos; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : BlockVariableName dep × Fin n → ℝ≥0) ((β, b), j)|
            ≤ ∑ j : Fin n, if (j : ℕ) = G.Blk.j β then (N : ℝ) else 0 := Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              calc (N : ℝ) * (G.wt dep s t ((β, b), j) : ℝ) ≤ N * (if (j : ℕ) = G.Blk.j β then 1 else 0) :=
                    mul_le_mul_of_nonneg_left (wt_le_ite dep hst β b j) (Nat.cast_nonneg N)
                _ = _ := by split_ifs <;> simp
        _ ≤ N := sum_ite_val_eq_le (Nat.cast_nonneg N) _
    · have hs : ∑ _x : BlockVariableName dep, (N : ℝ) ^ 2 = 2 * Fintype.card (Blk dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hs]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (2 * Fintype.card (Blk dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) :=
            mul_le_mul hN.n_mul_kap_le (by gcongr) (by positivity) (by positivity)
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lam)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ) = ∑ α : BlockVariableName dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) :=
          Fintype.sum_prod_type _
      _ ≤ ∑ _α : BlockVariableName dep, (1 : ℝ) := Finset.sum_le_sum fun α _ =>
          (Finset.sum_le_sum fun j _ => wt_le_ite dep hst α.1 α.2 j).trans (sum_ite_val_eq_le zero_le_one _)
      _ = 2 * Fintype.card (Blk dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end Laws

theorem gramFactsOf : GramFactsOf := by
  intro _ hrung A n ι _ _ K dep τ hN hS
  have rl := hrung K dep τ hN hS
  exact ⟨gramDist_weights_lowerOrders_le K dep τ hN hS, L_mul_gramDist_weights_le K dep τ hN hS, gramDist_topWeights_le K dep τ hN hS rl,
    gramDist_topWeights_sub_wt_le K dep τ hN hS rl, fun N s t hst => gramNorm_smul_weight_le K dep τ hN hS N s t hst⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
