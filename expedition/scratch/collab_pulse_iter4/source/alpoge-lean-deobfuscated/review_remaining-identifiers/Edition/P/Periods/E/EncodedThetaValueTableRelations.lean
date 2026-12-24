/- Reading edition
Encodes pairs of torsion coordinates as integers and proves that a root-of-unity relation
recovers translated theta values from the table’s zeroth column.
-/

import P.Periods.T.ThetaCertificateSearchCriteria
import P.AdditionalResults.T.ThetaRelationsUnderFieldEmbeddings

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix AbelianVarietyGalois diagonalEqualizer.K

def firstTorsionDigit (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def secondTorsionDigit (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def encodeTorsionDigits (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i => f i * s ^ i).sum

def ThetaTableEntryRelation (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * firstTorsionDigit N g B i
  let u' := fun i => M / N * secondTorsionDigit N g B i
  let l := firstTorsionDigit (N * M) g L
  let l' := secondTorsionDigit (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i => u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (encodeTorsionDigits (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

theorem sum_map_range_eq_sum_fin2 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i := Finset.sum_range f

theorem torsion_pair_index_digits (b : LayeredIndex (Fin g) s) (i : Fin g) :
    firstTorsionDigit s g (torsionPairIndex b) i = b.1 i ∧ secondTorsionDigit s g (torsionPairIndex b) i = b.2 i :=
  ⟨congrArg (fun c : LayeredIndex (Fin g) s => (c.1 i : ℕ)) ((clampIndex g s).symm_apply_apply b),
    congrArg (fun c : LayeredIndex (Fin g) s => (c.2 i : ℕ)) ((clampIndex g s).symm_apply_apply b)⟩

theorem encode_digits_eq_torsion_pair_index {f f' : ℕ → ℕ} (b : LayeredIndex (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧ f' i = b.2 i) :
    encodeTorsionDigits s g f f' = torsionPairIndex b := by
  simp [encodeTorsionDigits, sum_map_range_eq_sum_fin2, torsionPairIndex, finFunctionFinEquiv_apply, h]

theorem table_relation_iff_theta_value [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) {W : ℕ → ℕ → ℂ}
    (hCoordEq27 : ∀ r : LayeredIndex (Fin g) M, thetaNullValue M Ω r = W (encodeTorsionDigits (N * M) g (firstTorsionDigit M g (torsionPairIndex r))
      (secondTorsionDigit M g (torsionPairIndex r))) 0) (l : LayeredIndex (Fin g) (N * M)) (b : LayeredIndex (Fin g) N) :
    ThetaTableEntryRelation g N M (ex (1 / M ^ 2)) W (torsionPairIndex l) (torsionPairIndex b) ↔
      trivialAbelianVariety N Ω (scaledShiftPoint M (up l)) b = W (torsionPairIndex l) (torsionPairIndex b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : LayeredIndex (Fin g) M := (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have hRatioEq (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) : (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M + (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by exact_mod_cast Nat.mod_add_div _ M
    rw [hRatioEq, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : scaledShiftPoint M (up l) + point2 b = point2 r + localShiftPoint q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : ex t ^ n = ex (n * t) := by rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]
  have col := hCoordEq27 r
  simp only [encodeTorsionDigits, sum_map_range_eq_sum_fin2, torsion_pair_index_digits] at col
  simp only [ThetaTableEntryRelation, encodeTorsionDigits, sum_map_range_eq_sum_fin2, torsion_pair_index_digits, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (ex_ne_zero2 _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (ex_ne_zero2 _)), theta_const_eq_translate h, translateWitt, e, theta_lattice_shift h, ← ex_intCast, ← ex_add, ← mul_assoc,
    ← ex_add, mul_right_comm, power, power, ← ex_add, thetaNullValue]
  congr 2
  simp only [sym, dotProduct, point2, hRatioEq, scaledShiftPoint, localShiftPoint, up, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem primitive_root_iff_exists_embedding [NeZero M] {ζ : AlgNumbers} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : AlgNumbers →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem exists_computable_theta_table_bounds : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → AlgNumbers) (y : ℕ → AlgNumbers),
    M ≠ 0 → 8 ∣ N → N ∣ M →
    (∀ j < M ^ g * M ^ g, y j = W (encodeTorsionDigits (N * M) g (firstTorsionDigit M g j) (secondTorsionDigit M g j)) 0) →
    (IsThetaValueTable (g := g) (N := N) (M := M) (s := N * M) (fun l b => W (torsionPairIndex l) (torsionPairIndex b)) ↔
      ∃ ζ, IsPrimitiveRoot ζ (2 * M ^ 2) ∧ ((HoldsOnEveryCoset fun b => y (clampIndex g M b) ≠ 0) ∧
        SatisfiesThetaRelations ζ (D (g + M)) (T (g + M)) fun b => y (clampIndex g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, ThetaTableEntryRelation g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := exists_computable_relation_degree
  obtain ⟨A, hA, -, hABound⟩ := IsFormulaDefinable.vanishing_of_bounded_relations
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y M₀ hMDiv hM hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : LayeredIndex (Fin g) M) : thetaChar Ω (Torsion5.withTensor (Torsion5.hpq2 c)) = thetaNullValue M Ω c :=
    congrArg _ (by ext <;> simp [point2, Torsion5.withTensor, Torsion5.hpq2])
  have rule {e : AlgNumbers →+* ℂ} {κ ζ} (hKappaNe6 : κ ≠ 0) (L B) :
      ThetaTableEntryRelation g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ ThetaTableEntryRelation g N M ζ W L B := by
    simp only [ThetaTableEntryRelation]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' hKappaNe6, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨e, Ω, κ, h, hKappaNe6, w⟩ => ?_, fun ⟨ζ, p, ⟨hZetaProp, hPProp⟩, w⟩ => ?_⟩
  · obtain ⟨ε, hε⟩ := exists_rational_exponential_lift e
    have z : e (ε (1 / M ^ 2)) = ex (1 / M ^ 2) := (hε _).trans (by simp)
    have col (r : LayeredIndex (Fin g) M) : thetaNullValue M Ω r = κ * e (W (encodeTorsionDigits (N * M) g (firstTorsionDigit M g (torsionPairIndex r))
        (secondTorsionDigit M g (torsionPairIndex r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [theta_const_eq_translate h, translateWitt, show point2 (0 : LayeredIndex (Fin g) N) = 0 by ext <;> simp [point2], ← encode_digits_eq_torsion_pair_index (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (torsion_pair_index_digits r),
        ← encode_digits_eq_torsion_pair_index (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (thetaChar Ω) (torsionPoint_eq_inv_smul r)).trans (.trans (b := thetaChar Ω (scaledShiftPoint M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, encodeTorsionDigits, ex] using this
    have v (r : LayeredIndex (Fin g) M) : thetaChar Ω (Torsion5.withTensor (Torsion5.hpq2 r)) = κ * e (y (clampIndex g M r)) := by
      rw [val, hy _ (clampIndex g M r).2]
      exact col r
    refine ⟨_, primitive_root_iff_exists_embedding.2 ⟨e, z⟩, ⟨fun b => (IsFormulaDefinable.thetaNull_torsion_nonvanishing (hMDiv.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := hABound g M l (.trans (by decide) (hMDiv.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, diagonalEqualizer.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [IsFormulaDefinable.thetaNullVector, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => hKappaNe6))
    · obtain ⟨l, hl⟩ := (clampIndex g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (clampIndex g N).surjective ⟨B, hB⟩
      obtain rfl : torsionPairIndex l = L := congrArg Fin.val hl
      obtain rfl : torsionPairIndex b = B := congrArg Fin.val hb
      exact (rule hKappaNe6 _ _).1 (z ▸ (table_relation_iff_theta_value hM h col l b).2 (w l b))
  obtain ⟨e, z⟩ := primitive_root_iff_exists_embedding.1 p
  obtain ⟨κ, Ω, hKappaNe6, h, v⟩ := null g M AlgNumbers e ζ z (hMDiv.trans hM) M₀ _ hZetaProp fun l le x hx => hPProp l le x fun P _ => hx P le_top
  exact ⟨e, Ω, κ, h, hKappaNe6, fun l b => (table_relation_iff_theta_value (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (clampIndex g M r).2)))) l b).1 (z ▸ (rule hKappaNe6 _ _).2 (w _ (clampIndex g _ l).2 _ (clampIndex g _ b).2))⟩

end PeriodLatticeRealization
