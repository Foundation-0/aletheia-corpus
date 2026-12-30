import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

private theorem scalar_mul_row {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem scalar_mul_scalar {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem evRow_eq_sum {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    HarderNarasimhan.evRow (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • HarderNarasimhan.coord R e i := by
  ext x c
  simp [HarderNarasimhan.evRow, HarderNarasimhan.coord, Matrix.sum_apply, Fin.val_inj]

private theorem map_coord_directSum_le {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (HarderNarasimhan.directSumSub V).map (HarderNarasimhan.coord K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (HarderNarasimhan.mem_directSumSub V x).1 hx i
  convert hx' using 1
  funext k
  simp [act_apply, HarderNarasimhan.coord, Fin.val_inj]

variable (A : Host) (ℓ : Nat.Primes)

private theorem op_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.O) {S S' : (A.pl ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_bar_le_o {ι : Type} [Fintype ι] (t : Matrix Unit ι A.O) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.bar ℓ S) ≤ (A.pl ℓ).T.o := by
  refine (A.B.bar_op ℓ t S).trans ?_
  rw [← (A.pl ℓ).bar_top, ← A.B.bar_unit]
  exact (A.B.bar ℓ).mono le_top

private theorem map_scalar_le (c : A.O) (V : A.M.Sub Unit) : V.map (toField (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : act A.M.W (toField (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [act_apply]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem op_scalar_bar_le (c : A.O) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.bar ℓ V) ≤ A.B.bar ℓ V :=
  (A.B.bar_op ℓ _ _).trans ((A.B.bar ℓ).mono (map_scalar_le A _ _))

private theorem op_unit_bar {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.O)) (A.B.bar ℓ V) = A.B.bar ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.O)) = intCastMatrix₂ A.O ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [intCastMatrix₂, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have hv : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.op_int, A.B.ell ℓ _ (A.B.bar_pure ℓ V).1.1 _ hm0, hv, Nat.cast_zero,
    Closed.uniformizerPow_zero (A.B.bar_pure ℓ V).1.1]

private theorem op_scalar_eq_of_unit (c d : A.O) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.O) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.bar ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.bar ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.bar ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.O)) (A.B.bar ℓ V)) := by rw [op_unit_bar A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.O)) (A.B.bar ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.bar ℓ V) := by rw [← scalar_mul_scalar, mul_comm, h]

theorem valuesInTower : ValuesInTower := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.O := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with hZ
  set g : Matrix (Fin 2) (Fin 2) A.O := !![1, (N v : A.O); 0, 1] with hg
  set Cf : Fin e → Matrix Unit (Fin e) A.O := fun i => HarderNarasimhan.coord A.O e i * HarderNarasimhan.formMat g e with hCf
  have hG : C.E.Gam e ≤ (HarderNarasimhan.directSumSub fun j : Fin e => Z j).map (HarderNarasimhan.formMat (intCastMatrix₂ A.F (FiberClasses.node (N v))) e) := by
    have h0 : C.E.Gam e ≤ (HarderNarasimhan.directSumSub fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (HarderNarasimhan.formMat (C.E.g v) e) :=
      iInf_le (fun w => (HarderNarasimhan.directSumSub fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (HarderNarasimhan.formMat (C.E.g w) e)) v
    rwa [C.E.cast v, C.gz v, C.lab v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (Cf i) (A.B.bar ℓ (C.E.Gam e)) ≤ A.B.bar ℓ (Z i) := by
    intro i
    refine (A.B.bar_op ℓ _ _).trans ((A.B.bar ℓ).mono ((PP.Sub.map_mono _ hG).trans ?_))
    have hgn : intCastMatrix₂ A.F (FiberClasses.node (N v)) * g.map (algebraMap A.O A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, intCastMatrix₂, FiberClasses.node, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (HarderNarasimhan.coord A.O e i).map (algebraMap A.O A.F) = HarderNarasimhan.coord A.F e i := by
      ext x c
      simp [HarderNarasimhan.coord, apply_ite (algebraMap A.O A.F)]
    have ht : toField (Cf i) * HarderNarasimhan.formMat (intCastMatrix₂ A.F (FiberClasses.node (N v))) e = HarderNarasimhan.coord A.F e i := by
      rw [toField, Matrix.map_mul, hc, HarderNarasimhan.formMat_map, Matrix.mul_assoc, ← HarderNarasimhan.formMat_mul, hgn, HarderNarasimhan.formMat_one,
        Matrix.mul_one]
    rw [PP.Sub.map_map, ht]
    exact map_coord_directSum_le _ i
  have hev : HarderNarasimhan.evRow (s, (Q : A.O)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.O) ^ (e - 1 - i)) * Cf i := by
    have h1 : HarderNarasimhan.formMat !![1, -(N v : A.O); 0, 1] e * HarderNarasimhan.formMat g e = 1 := by
      rw [← HarderNarasimhan.formMat_mul]
      have : g * !![1, -(N v : A.O); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, HarderNarasimhan.formMat_one]
    calc HarderNarasimhan.evRow (s, (Q : A.O)) e
        = HarderNarasimhan.evRow (s, (Q : A.O)) e * HarderNarasimhan.formMat !![1, -(N v : A.O); 0, 1] e * HarderNarasimhan.formMat g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = HarderNarasimhan.evRow (u, (Q : A.O)) e * HarderNarasimhan.formMat g e := by
          rw [HarderNarasimhan.evRow_mul_formMat]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [evRow_eq_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, scalar_mul_row]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have hcm : ∀ i : ℕ, ((m ^ i : ℕ) : A.O) * (u ^ i * (Q : A.O) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.O) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [hev]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.bar ℓ (C.E.Gam e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.O)) (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (op_mono A ℓ _ (op_bar_le_o A ℓ _ _))
  rw [A.B.op_mul]
  refine (op_mono A ℓ _ (coef i)).trans ?_
  rw [op_scalar_eq_of_unit A ℓ _ _ (hm' i) (hcm i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [scalar_mul_scalar, A.B.op_mul]
    refine le_sup_of_le_left ((op_mono A ℓ _ (op_scalar_bar_le A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.bar ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.O) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, scalar_mul_scalar, A.B.op_mul]
    exact le_sup_of_le_right (op_mono A ℓ _ (op_bar_le_o A ℓ _ _))

end AbcNumberFields.DegreeFree.Layer.Bounded
