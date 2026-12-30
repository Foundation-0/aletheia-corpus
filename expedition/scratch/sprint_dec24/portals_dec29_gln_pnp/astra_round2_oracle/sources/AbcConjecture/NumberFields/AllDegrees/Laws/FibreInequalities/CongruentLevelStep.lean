import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.CongruentLevelStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace LevelStep

theorem scalar_mul_row {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem scalar_mul_scalar {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ : Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem evRow_eq_sum {R : Type} [CommRing R] (a : R) (e : ℕ) :
    HarderNarasimhan.evRow (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • HarderNarasimhan.coord R e i := by
  ext x c
  simp [HarderNarasimhan.evRow, HarderNarasimhan.coord, Matrix.sum_apply, Fin.val_inj]

theorem map_coord_directSum_le₂ {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (HarderNarasimhan.directSumSub V).map (HarderNarasimhan.coord K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (HarderNarasimhan.mem_directSumSub V x).1 hx i
  convert hx' using 1
  funext k
  simp [act_apply, HarderNarasimhan.coord, Fin.val_inj]

variable (A : Host) (ℓ : Nat.Primes)

theorem op_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.O) {S S' : (A.pl ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem op_bar_le_o {ι : Type} [Fintype ι] (t : Matrix Unit ι A.O) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.bar ℓ S) ≤ (A.pl ℓ).T.o := by
  refine (A.B.bar_op ℓ t S).trans ?_
  rw [← (A.pl ℓ).bar_top, ← A.B.bar_unit]
  exact (A.B.bar ℓ).mono le_top

theorem map_scalar_le (a : A.O) (V : A.M.Sub Unit) : V.map (toField (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : act A.M.W (toField (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [act_apply]
  rw [e]
  exact V.1.smul_mem _ hx

end LevelStep

open LevelStep in
theorem levelStep : ∀ (h : TaylorStep), LevelStep := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.fib ((s : A.F), 1)).step ((E.RR : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.bar ℓ ((E.fib ((s : A.F), 1)).step ((E.RR : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.pl ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.O := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.O := fun i => HarderNarasimhan.coord A.O (j + 1) i * HarderNarasimhan.formMat g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.bar ℓ (E.Gam (j + 1))) ≤ A.B.bar ℓ (V i) := by
    intro i
    refine (A.B.bar_op ℓ _ _).trans ((A.B.bar ℓ).mono ((PP.Sub.map_mono _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map (algebraMap A.O A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (HarderNarasimhan.coord A.O (j + 1) i).map (algebraMap A.O A.F) = HarderNarasimhan.coord A.F (j + 1) i := by
      ext x c
      simp [HarderNarasimhan.coord, apply_ite (algebraMap A.O A.F)]
    have ht : toField (C i) * HarderNarasimhan.formMat !![1, -(s : A.F); 0, 1] (j + 1) = HarderNarasimhan.coord A.F (j + 1) i := by
      rw [toField, Matrix.map_mul, hc, HarderNarasimhan.formMat_map, Matrix.mul_assoc, ← HarderNarasimhan.formMat_mul, hg, HarderNarasimhan.formMat_one,
        Matrix.mul_one]
    rw [PP.Sub.map_map, ht]
    exact map_coord_directSum_le₂ _ i
  have hev : intCastMatrix₂ A.O (Contact.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : HarderNarasimhan.formMat !![1, -s; 0, 1] (j + 1) * HarderNarasimhan.formMat g (j + 1) = 1 := by
      rw [← HarderNarasimhan.formMat_mul]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, HarderNarasimhan.formMat_one]
    have h0 : intCastMatrix₂ A.O (Contact.ev 0 (j + 1)) = HarderNarasimhan.evRow ((0 : A.O), 1) (j + 1) := by
      simpa [intCastMatrix₂] using HarderNarasimhan.evRow_map (Int.castRingHom A.O) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc intCastMatrix₂ A.O (Contact.ev 0 (j + 1))
        = HarderNarasimhan.evRow ((0 : A.O), 1) (j + 1) * HarderNarasimhan.formMat !![1, -s; 0, 1] (j + 1) * HarderNarasimhan.formMat g (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = HarderNarasimhan.evRow (-s, 1) (j + 1) * HarderNarasimhan.formMat g (j + 1) := by
          rw [HarderNarasimhan.evRow_mul_formMat]
          simp
      _ = _ := by
          rw [evRow_eq_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, scalar_mul_row]
  have key : (A.B.bar ℓ (E.Gam (j + 1))).map (Contact.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.op_int, hev]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.bar ℓ (E.Gam (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.O)) (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (op_mono A ℓ _ (op_bar_le_o A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((op_mono A ℓ _ (coef i)).trans ((A.B.bar_op ℓ _ _).trans
        ((A.B.bar ℓ).mono ((map_scalar_le A _ _).trans (Fil.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, scalar_mul_scalar, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (op_mono A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact op_bar_le_o A ℓ _ _
  have e0 : (E.fib (0, 1)).step ((E.RR : ℝ) - j) = (E.Gam (j + 1)).map (intCastMatrix₂ A.F (Contact.ev 0 (j + 1))) := by
    rw [SectionHeight.fib_step_sub E.toData h₀ j]
    congr 1
    simpa [intCastMatrix₂] using (HarderNarasimhan.evRow_map (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.pl ℓ).T.rel (A.B.bar ℓ ((E.fib (0, 1)).step ((E.RR : ℝ) - j))) Y
      ≤ (A.pl ℓ).T.rel (A.B.bar ℓ ((E.fib (0, 1)).step ((E.RR : ℝ) - j)))
          ((A.B.bar ℓ (E.Gam (j + 1))).map (Contact.ev 0 (j + 1))) +
        (A.pl ℓ).T.rel ((A.B.bar ℓ (E.Gam (j + 1))).map (Contact.ev 0 (j + 1))) Y :=
        PreLen.rel_triangle _ _ _ _
    _ = A.B.tauAtE ℓ (Contact.ev 0 (j + 1)) (E.Gam (j + 1)) := by
        rw [(A.pl ℓ).T.rel_of_le key, add_zero, e0]
        rfl

end AbcNumberFields.DegreeFree.Laws.CurveB
