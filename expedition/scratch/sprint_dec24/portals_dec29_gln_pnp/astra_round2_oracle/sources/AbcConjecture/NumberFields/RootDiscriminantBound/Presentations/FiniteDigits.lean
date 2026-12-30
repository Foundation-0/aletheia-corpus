import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalStages
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.ResidueGenerator

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module ResidueGenerator

private def blocks {R : Type} {D : ℕ} (s : Fin 3 → Fin D → R) : Fin (3 * D) → R :=
  fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

section Combinatorics
variable {R : Type} [CommRing R]

private lemma exists_binary (D : ℕ) :
    ∃ e : Finset (Fin D) ≃ Fin (2 ^ D), ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ) := by
  let ind : Finset (Fin D) ≃ (Fin D → Fin 2) :=
    { toFun := fun B i => if i ∈ B then 1 else 0
      invFun := fun f => Finset.univ.filter fun i => f i = 1
      left_inv := fun B => by ext i; by_cases h : i ∈ B <;> simp [h]
      right_inv := fun f => by
        funext i
        by_cases h : f i = 1
        · simp [h]
        · have h0 : f i = 0 := by omega
          simp [h0] }
  refine ⟨ind.trans finFunctionFinEquiv, fun B => ?_⟩
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  simp only [ind, Equiv.coe_fn_mk]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ B)), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  · intro i hi
    simp only [Finset.mem_filter] at hi
    simp [hi.2]

private lemma exists_value_blocks {D : ℕ} (s : Fin 3 → Fin D → R)
    (C : (Fin 3 → Finset (Fin D)) → ℤ) :
    ∃ c : Finset (Fin (3 * D)) → ℤ, (∀ J, ∃ f, c J = C f) ∧
      value (blocks s) c = ∑ f, (C f : R) * ∏ b, ∏ j ∈ f b, s b j := by
  let ψ : (Fin 3 → Finset (Fin D)) ≃ Finset (Fin (3 * D)) :=
    { toFun := fun f => Finset.univ.filter fun i =>
        (finProdFinEquiv.symm i).2 ∈ f (finProdFinEquiv.symm i).1
      invFun := fun J b => Finset.univ.filter fun j => finProdFinEquiv (b, j) ∈ J
      left_inv := fun f => by
        funext b; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      right_inv := fun J => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Prod.mk.eta, Equiv.apply_symm_apply] }
  refine ⟨fun J => C (ψ.symm J), fun J => ⟨_, rfl⟩, ?_⟩
  unfold value
  rw [← ψ.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  simp only [jetRow, Finset.empty_subset, ite_true, Finset.sdiff_empty]
  calc ∏ x ∈ ψ f, blocks s x = ∏ x, if x ∈ ψ f then blocks s x else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∏ p : Fin 3 × Fin D, if p.2 ∈ f p.1 then s p.1 p.2 else 1 :=
        (Fintype.prod_equiv finProdFinEquiv _ _ fun p => by
          simp only [ψ, blocks, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply]).symm
    _ = ∏ b, ∏ j, if j ∈ f b then s b j else 1 := Fintype.prod_prod_type _
    _ = ∏ b, ∏ j ∈ f b, s b j := by
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]

private def tripleEquiv (α : Type) : α × α × α ≃ (Fin 3 → α) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

private lemma cell_eq_sum {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) :
    cell u g = ∑ L ∈ Finset.univ.filter (g ⊆ ·), (-1 : R) ^ (L \ g).card * ∏ i ∈ L, u i := by
  have h1 : ∏ i ∈ gᶜ, (1 - u i) = ∑ t ∈ gᶜ.powerset, (-1 : R) ^ t.card * ∏ i ∈ t, u i := by
    have := Finset.prod_add (fun i => -u i) (fun _ => (1 : R)) gᶜ
    simp only [Finset.prod_const_one, mul_one] at this
    rw [show (∏ i ∈ gᶜ, (1 - u i)) = ∏ i ∈ gᶜ, (-u i + 1) from
      Finset.prod_congr rfl fun i _ => by ring, this]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.prod_neg]
  rw [cell, h1, Finset.mul_sum]
  refine Finset.sum_nbij' (fun t => g ∪ t) (fun L => L \ g) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro L _
    simp [Finset.subset_compl_iff_disjoint_right, Finset.sdiff_disjoint]
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    exact Finset.union_sdiff_cancel_left hd
  · intro L hL
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hL).2
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    rw [Finset.union_sdiff_cancel_left hd, Finset.prod_union hd]
    ring

private lemma sum_blocks_eq {D : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (u : Fin D → R) (θ h : R) (N : Finset (Fin D) → Fin (2 ^ D) → Fin (2 ^ D) → ℤ)
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) :
    ∑ f : Fin 3 → Finset (Fin D),
      ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card * N g (e (f 1)) (e (f 2)) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, h ^ 2 ^ (j : ℕ)) =
      ∑ g, cell u g * ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D),
        (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) := by
  have hpow : ∀ (x : R) (B : Finset (Fin D)), ∏ j ∈ B, x ^ 2 ^ (j : ℕ) = x ^ (e B : ℕ) := by
    intro x B
    rw [Finset.prod_pow_eq_pow_sum, he]
  have hS : ∀ g, ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D), (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) =
      ∑ B, ∑ C, (N g (e B) (e C) : R) * θ ^ (e B : ℕ) * h ^ (e C : ℕ) := by
    intro g
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun B _ => (e.sum_comp _).symm
  simp_rw [hS, cell_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun L => L.powerset) (fun g L => by simp)]
  rw [← (tripleEquiv (Finset (Fin D))).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [hpow]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun g _ => ?_
  have h0 : tripleEquiv (Finset (Fin D)) (A, B, C) 0 = A := rfl
  have h1 : tripleEquiv (Finset (Fin D)) (A, B, C) 1 = B := rfl
  have h2 : tripleEquiv (Finset (Fin D)) (A, B, C) 2 = C := rfl
  rw [h0, h1, h2]
  ring

private lemma sum_base_digits (H K n : ℕ) (hn : n < H ^ K) :
    ∑ l : Fin K, n / H ^ (l : ℕ) % H * H ^ (l : ℕ) = n := by
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin (H ^ K)))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private lemma sum_digits_eq {R : Type} [CommRing R] {D H : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) (u : Fin D → R) (θ : R)
    (P' : Finset (Fin D) → ℕ → ℕ) (hlt : ∀ g k, P' g k < H ^ 2 ^ D) :
    ∑ f : Fin 3 → Finset (Fin D), ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
        ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, (H : R) ^ 2 ^ (j : ℕ)) =
      ∑ g, cell u g * ∑ k : Fin (2 ^ D), (P' g k : R) * θ ^ (k : ℕ) := by
  rw [sum_blocks_eq e u θ (H : R) (fun g k l => ((P' g k / H ^ (l : ℕ) % H : ℕ) : ℤ)) he]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h' : ((∑ l : Fin (2 ^ D), P' g k / H ^ (l : ℕ) % H * H ^ (l : ℕ) : ℕ) : R) =
      (P' g k : R) := by
    rw [sum_base_digits H (2 ^ D) _ (hlt g k)]
  rw [← h', Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  ring

end Combinatorics

theorem finiteDigits : FiniteDigits := by
  intro F _ _ a A ha hA
  obtain ⟨u, θ, hgen⟩ := exists_switches_generator a ha
  obtain ⟨M, hM0, haM, hMle⟩ := exists_nat_dvd a ha
  obtain ⟨e, he⟩ := exists_binary (digits F)
  set H : ℕ := ⌊Real.exp A⌋₊ + 1 with hH
  have hHA : Real.exp A < H := by rw [hH]; push_cast; exact Nat.lt_floor_add_one _
  have hHle : (H : ℝ) - 1 ≤ Real.exp A := by
    rw [hH]; push_cast; simpa using Nat.floor_le (Real.exp_pos A).le
  have hd2 : (finrank ℚ F) ≤ 2 ^ (digits F) := finrank_le_two_pow_digits
  have hd0 : (finrank ℚ F) ≠ 0 := (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hMH : M < H ^ 2 ^ (digits F) := by
    have h1 : (M : ℝ) < (H : ℝ) ^ (finrank ℚ F) := by
      refine hMle.trans_lt ?_
      have h0 : 0 ≤ house (a : F) := house_nonneg _
      exact (pow_le_pow_left₀ h0 hA (finrank ℚ F)).trans_lt
        (pow_lt_pow_left₀ hHA (Real.exp_pos A).le hd0)
    have h2 : (H : ℝ) ^ (finrank ℚ F) ≤ (H : ℝ) ^ 2 ^ (digits F) :=
      pow_le_pow_right₀
        (by rw [hH]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊Real.exp A⌋₊]) hd2
    exact_mod_cast h1.trans_le h2
  let s' : Fin 3 → Fin (digits F) → 𝓞 F :=
    ![u, fun j => θ ^ 2 ^ (j : ℕ), fun j => (H : 𝓞 F) ^ 2 ^ (j : ℕ)]
  have hsmall : ∀ b j, ∃ z : 𝓞 F, a ∣ s' b j - z ∧
      house (z : F) ≤ coverRadius F * house (a : F) :=
    fun b j => exists_small_representative a (s' b j) ha
  choose s hs_dvd hs_house using hsmall
  have hμ : 0 ≤ coverRadius F := by unfold coverRadius; positivity
  refine ⟨blocks s, fun i => (hs_house _ _).trans (mul_le_mul_of_nonneg_left hA hμ), ?_⟩
  intro x
  obtain ⟨P, hP⟩ := hgen x
  let Pz : Finset (Fin (digits F)) → ℕ → ℤ := fun g k => if k < (finrank ℚ F) then P g k else 0
  let P' : Finset (Fin (digits F)) → ℕ → ℕ := fun g k => (Pz g k % (M : ℤ)).toNat
  have hP'lt : ∀ g k, P' g k < H ^ 2 ^ (digits F) := by
    intro g k
    have h1 : Pz g k % (M : ℤ) < M := Int.emod_lt_of_pos _ (by exact_mod_cast hM0)
    have h2 : 0 ≤ Pz g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0.ne')
    refine lt_trans ?_ hMH
    simp only [P']
    omega
  let C : (Fin 3 → Finset (Fin (digits F))) → ℤ := fun f =>
    ∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
      ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ)
  obtain ⟨c, hcC, hval⟩ := exists_value_blocks s C
  refine ⟨c, ?_, ?_⟩
  · have hq : ∀ y z : 𝓞 F, a ∣ y - z ↔
        Ideal.Quotient.mk (Ideal.span {a}) y = Ideal.Quotient.mk (Ideal.span {a}) z := by
      intro y z; rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hP' : ∀ g k, Ideal.Quotient.mk (Ideal.span {a}) (P' g k : 𝓞 F) =
        Ideal.Quotient.mk (Ideal.span {a}) (Pz g k : 𝓞 F) := by
      intro g k
      rw [← hq]
      have h2 : 0 ≤ Pz g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0.ne')
      have h3 : ((P' g k : ℕ) : ℤ) = Pz g k % (M : ℤ) := Int.toNat_of_nonneg h2
      have h5 : ((P' g k : ℕ) : 𝓞 F) = ((Pz g k % (M : ℤ) : ℤ) : 𝓞 F) := by
        rw [← h3]; push_cast; rfl
      have h4 : (P' g k : 𝓞 F) - (Pz g k : 𝓞 F) =
          (M : 𝓞 F) * ((-(Pz g k / (M : ℤ)) : ℤ) : 𝓞 F) := by
        rw [h5, Int.emod_def]; push_cast; ring
      rw [h4]; exact Dvd.dvd.mul_right haM _
    have hs' : ∀ b j, Ideal.Quotient.mk (Ideal.span {a}) (s b j) =
        Ideal.Quotient.mk (Ideal.span {a}) (s' b j) :=
      fun b j => ((hq _ _).mp (hs_dvd b j)).symm
    have h2 : ∀ f : Fin 3 → Finset (Fin (digits F)), ∏ b, ∏ j ∈ f b, s' b j =
        (∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) *
          ∏ j ∈ f 2, (H : 𝓞 F) ^ 2 ^ (j : ℕ) := by
      intro f; rw [Fin.prod_univ_three]; rfl
    have h4 : ∀ g, ∑ k : Fin (2 ^ (digits F)), (Pz g k : 𝓞 F) * θ ^ (k : ℕ) =
        ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k := by
      intro g
      rw [Fin.sum_univ_eq_sum_range (fun k => (Pz g k : 𝓞 F) * θ ^ k) (2 ^ (digits F))]
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr hd2)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp [Pz, Finset.mem_range.mp hk]
      · intro k _ hk
        have : ¬ k < (finrank ℚ F) := fun h => hk (Finset.mem_range.mpr h)
        simp [Pz, this]
    have hsum := sum_digits_eq e he u θ P' hP'lt
    have h6 : Ideal.Quotient.mk (Ideal.span {a})
        (∑ f : Fin 3 → Finset (Fin (digits F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
        Ideal.Quotient.mk (Ideal.span {a})
          (∑ g, cell u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) := by
      have h7 : Ideal.Quotient.mk (Ideal.span {a})
          (∑ f : Fin 3 → Finset (Fin (digits F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
          Ideal.Quotient.mk (Ideal.span {a})
            (∑ f : Fin 3 → Finset (Fin (digits F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s' b j) := by
        simp only [map_sum, map_mul, map_prod, hs']
      rw [h7]
      simp only [h2]
      rw [hsum]
      simp only [← h4]
      simp only [map_sum, map_mul, map_pow, hP']
    rw [hq, hval, h6]
    exact (Ideal.Quotient.eq.mpr hP)
  · intro J
    obtain ⟨f, hf⟩ := hcC J
    rw [hf]
    have hH0 : 0 < H := by rw [hH]; omega
    have hterm : ∀ g ∈ (f 0).powerset,
        |(((-1) ^ (f 0 \ g).card * ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : ℝ)|
          ≤ Real.exp A := by
      intro g _
      have hlt : P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H + 1 ≤ H := Nat.mod_lt _ hH0
      have h' : ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℝ) + 1 ≤ H := by
        exact_mod_cast hlt
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, Int.cast_natCast, Nat.abs_cast]
      linarith
    have hsum : |((C f : ℤ) : ℝ)| ≤ 2 ^ (digits F) * Real.exp A := by
      simp only [C]; push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun g hg => by
        have := hterm g hg; push_cast at this; exact this)).trans ?_
      rw [Finset.card_powerset, nsmul_eq_mul]; push_cast
      have hc : (f 0).card ≤ (digits F) := (Finset.card_le_univ _).trans (by simp)
      have : (2 : ℝ) ^ (f 0).card ≤ 2 ^ (digits F) := pow_le_pow_right₀ (by norm_num) hc
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos A).le
    have h2 : (0 : ℝ) ≤ 2 ^ (digits F) := by positivity
    calc |((C f : ℤ) : ℝ)| ≤ 2 ^ (digits F) * Real.exp A := hsum
      _ ≤ 2 ^ (digits F) * (Real.exp A + 2) := by nlinarith

theorem finiteDigits_holds : FiniteDigits := finiteDigits

end AbcNumberFields.DegreeFree
