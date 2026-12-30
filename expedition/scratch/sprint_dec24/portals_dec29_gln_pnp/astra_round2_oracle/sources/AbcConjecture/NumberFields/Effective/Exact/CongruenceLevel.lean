import AbcConjecture.NumberFields.Effective.Exact.StatementStages

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith AbcFoundations.HarderNarasimhan HCone AbcFoundations.PP.Sub AbcFoundations.Closed

theorem exactFifthStageOfSecond_holds : ExactFifthStageOfSecond := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.fib ((s : ℚ), 1)).step ((E.RR : ℝ) - j - (i : ℕ) * k)
  set Z := T.win ((G : ℝ) * padicValInt ℓ u) (A.bar ℓ ((E.fib ((s : ℚ), 1)).step ((E.RR : ℝ) - j - G * k)))
  have e0 : img (Contact.ev 0 (j + 1)) (E.Gam (j + 1)) = (E.fib (0, 1)).step ((E.RR : ℝ) - j) := by
    have q : qq ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [qq]
    have := PointEval.img_evRow E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have vus : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.pw ((i : ℕ) * padicValInt ℓ s) (A.bar ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.bar_pure ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.pw ((i : ℕ) * padicValInt ℓ s) (A.bar ℓ (V i)) ≤ A.bar ℓ (V i) := by
        have := uniformizerPow_anti (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ)) (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [uniformizerPow_zero hC.1] at this
      refine h1.trans ((A.bar ℓ).mono (Fil.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((uniformizerPow_le_uniformizerPow_iff _ hC.1 o_mem_C).2 hC.2.1).trans (uniformizerPow_anti ?_ o_mem_C)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.bar ℓ (E.Gam (j + 1))).map (Contact.ev 0 (j + 1)) ≤ Z := by
    have split := PointEval.formMat_split (g := !![1, -s; 0, 1]) (by simp [Matrix.det_fin_two]) (j + 1)
    refine (map_mono _ ((A.bar ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [bar_img_split ℓ split, PP.Sub.map_map, Contact.ev, evRow_mul_formMat]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 + (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 + (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← Contact.ev, bar_tensorDirectSum]
    refine Contact.map_row_le _ _ fun i => ?_
    rw [Contact.ev_apply, A.ell ℓ _ (A.bar_pure ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      Contact.padicValInt_pow ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.bar ℓ ((E.fib (0, 1)).step ((E.RR : ℝ) - j))) Z
      ≤ T.rel (A.bar ℓ (img (Contact.ev 0 (j + 1)) (E.Gam (j + 1))))
          ((A.bar ℓ (E.Gam (j + 1))).map (Contact.ev 0 (j + 1))) +
        T.rel ((A.bar ℓ (E.Gam (j + 1))).map (Contact.ev 0 (j + 1))) Z := by
        rw [e0]
        exact PreLen.rel_triangle _ _ _ _
    _ = A.tauAtE ℓ (Contact.ev 0 (j + 1)) (E.Gam (j + 1)) := by
        rw [T.rel_of_le key, add_zero]
        rfl

end AbcNumberFields.E.Exact
