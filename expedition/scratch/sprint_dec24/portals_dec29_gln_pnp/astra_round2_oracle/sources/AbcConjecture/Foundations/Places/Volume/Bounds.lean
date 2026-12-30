module

public import AbcConjecture.Foundations.Places.Volume.IntegerMatrices

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace IntegerMatrixVolume
open Arith PP.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem sumLogRowSupport_fromRows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) : sumLogRowSupport (fromRows g g') = sumLogRowSupport g + sumLogRowSupport g' :=
  Fintype.sum_sum_type _

theorem sumLogRowSupport_le {g : Matrix κ ι ℤ} {n : ℕ} (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    sumLogRowSupport g ≤ Fintype.card κ * Real.log (1 + n) := by
  rw [sumLogRowSupport, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have : (Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1

theorem mul_log_le_margin {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ mg m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [mg]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)

theorem mul_log_two_le_margin (m : ℕ) : m * Real.log 2 ≤ mg m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [mg]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_log_le_margin two_pos (by linarith)

theorem log_supNorm_le {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (supNorm g) ≤ Real.log q := by
  rcases (supNorm g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))

variable {A : Arith} (d : Degree A) {S S' : A.M.Sub ι}

theorem vol_img_le [DecidableEq ι] (hS : A.Word S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0)
    (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.vol S g ≤ FiniteLengthSystem.lg S * Real.log q + sumLogRowSupport g := by
  have inj : Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs' : ((c : ℚ)⁻¹ • intCastMatrix₂ ℚ s) * intCastMatrix₂ ℚ g = 1 := by
    rw [Matrix.smul_mul, ← cast_mul, hs, cast_smul, cast_one, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.img g S hS inj
  have := mul_le_mul_of_nonneg_left (log_supNorm_le hq) (FiniteLengthSystem.length_nonneg₃ S)
  rw [Degree.vol, ker, ker_eq_bot hs', inf_bot_eq, deg_bot]
  linarith

theorem vol_projLeft_le {X : A.M.Sub (ι ⊕ κ)} (hX : A.Word X) :
    d.vol X (fstProjMatrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  have := d.cut X hX
  rw [Degree.vol, ker_projLeft, d.oplus _ _ word_bot (word_comap _ hX), deg_bot]
  linarith

theorem vol_smul_inclRight (hS : A.Word S) {q : ℤ} (hq : q ≠ 0) :
    d.vol S (q • inrMatrix κ ι) = FiniteLengthSystem.lg S * Real.log |(q : ℝ)| := by
  classical
  have split : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inrMatrix κ ι = 1 := by
    ext i j
    simp [mul_apply, inrMatrix, one_apply]
  rw [vol_smul d hS hq, vol_split d split, img_inclRight, d.oplus _ _ word_bot hS, deg_bot, FiniteLengthSystem.length_oplus, FiniteLengthSystem.length_bot₂]
  ring

theorem vol_le (hS : A.Word S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0) (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.vol S t ≤ FiniteLengthSystem.lg (img t S) * Real.log q + 2 * mg (Fintype.card ι + Fintype.card κ) := by
  classical
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1)
  have proj : fstProjMatrix κ ι * g = t := by
    ext k i
    simp [g, mul_apply, fstProjMatrix]
  have left : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [one_apply]
      split_ifs <;> simp
  have onKer : ker t S ≤ comap (intCastMatrix₂ ℚ g - intCastMatrix₂ ℚ ((q : ℤ) • inrMatrix κ ι)) ⊥ := fun x hx => by
    rw [mem_comap, mem_bot, act_sub, sub_eq_zero, cast_fromRows, act_fromRows, mem_bot.1 (mem_comap.1 hx.2),
      cast_smul, cast_smul, act_smul, act_smul, cast_one, act_one, act_inclRight]
    ext (k | i) <;> simp
  have hmul := vol_mul d hS (fstProjMatrix κ ι) g
  rw [proj, vol_congr d onKer, vol_smul_inclRight d (word_ker t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have himg := vol_img_le d hS hq' left norm
  have hcut := vol_projLeft_le d (word_map (intCastMatrix₂ ℚ g) hS)
  have hrows := sumLogRowSupport_le (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := mul_log_le_margin (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := mul_log_two_le_margin (Fintype.card (κ ⊕ ι))
  rw [FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ t) S, add_mul] at himg
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

theorem sup_le [DecidableEq ι] (hS : A.Word S) (hS' : A.Word S') :
    d.deg S + d.deg S' + A.tau (fromCols (1 : Matrix ι ι ℤ) 1) (subDirectSum S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := word_osum_of_word hS hS'
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split : fromBlocks 1 (-1) 0 1 * g = 1 := by simp [g, fromBlocks_multiply]
  have proj : fstProjMatrix ι ι * g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g, mul_apply, fstProjMatrix]
  have cast : intCastMatrix₂ ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> simp [g, one_apply]
  have hsharp : sharp (img g (subDirectSum S S')) = S ⊔ S' := by
    rw [sharp, ← img, ← img_mul, proj, img, cast_fromCols, cast_one, map_fromCols, PP.Sub.map_one, PP.Sub.map_one]
  have hflat : flat (img g (subDirectSum S S')) = S ⊓ S' := ext_mem fun y => by
    simp only [mem_comap, mem_map, mem_inf, mem_oplus, act_inclRight, cast, act_fromBlocks, act_one, act_zero, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm : ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, h]
  have hrows : sumLogRowSupport g ≤ Fintype.card ι * Real.log (1 + (2 : ℕ)) + Fintype.card ι * Real.log (1 + (1 : ℕ)) := by
    refine (sumLogRowSupport_fromRows (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (sumLogRowSupport_le fun k => ?_)
      (sumLogRowSupport_le fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
  have htau := tau_mul d hX (fstProjMatrix ι ι) g
  rw [proj, tau_split split, tau_split split] at htau
  have himg := vol_img_le d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [vol_split d split, d.oplus _ _ hS hS', Nat.cast_one, Real.log_one] at himg
  have hcut := d.cut _ (word_map (intCastMatrix₂ ℚ g) hX)
  rw [hsharp, hflat, Fintype.card_sum] at hcut
  have log3 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have log2 := Real.log_two_lt_d9
  have card : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at hcut
  nlinarith

end IntegerMatrixVolume
end AbcFoundations
