import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ScalarIndexWords.RegularRepresentation
import AbcConjecture.Foundations.Places.DegreeExistence.InvariantDegree

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

theorem img_scalarMatrix {a : 𝓞 𝔽} (ha : a ≠ 0) : Arith.img (scalarMatrix ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [Arith.img, castMatrix_scalarMatrix ω E.b E.b_eq (ι := ι), ← E.st.map, PP.Sub.map_smul_of_isUnit (IsUnit.mk0 _ ha'),
    PP.Sub.map_one]

private theorem comap_scalarMatrix_bot {a : 𝓞 𝔽} (ha : a ≠ 0) :
    PP.Sub.comap (intCastMatrix₂ ℚ (scalarMatrix ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : intCastMatrix₂ ℚ (scalarMatrix ω ι b) * intCastMatrix₂ ℚ (scalarMatrix ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : intCastMatrix₂ ℚ (scalarMatrix ω ι b * scalarMatrix ω ι a) =
        intCastMatrix₂ ℚ (scalarMatrix ω ι b) * intCastMatrix₂ ℚ (scalarMatrix ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← scalarMatrix_mul, mul_comm, ← hb, scalarMatrix_intCast]
    ext i j
    simp only [intCastMatrix₂, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc PP.Sub.comap (intCastMatrix₂ ℚ (scalarMatrix ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ PP.Sub.comap (intCastMatrix₂ ℚ (scalarMatrix ω ι a)) (PP.Sub.comap (intCastMatrix₂ ℚ (scalarMatrix ω ι b)) ⊥) :=
        PP.Sub.comap_mono _ bot_le
    _ = ⊥ := by
        rw [PP.Sub.comap_comap, hinv, PP.Sub.comap_smul_of_isUnit (IsUnit.mk0 _ hN), PP.Sub.comap_one]

theorem tauAtE_scalarMatrix_mul (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.tauAtE ℓ (scalarMatrix ω ι (a * b)) (E.st.e ι S) =
      A.tauAtE ℓ (scalarMatrix ω ι a) (E.st.e ι S) + A.tauAtE ℓ (scalarMatrix ω ι b) (E.st.e ι S) := by
  have h := Arith.tauAtE_mul ℓ (scalarMatrix ω ι a) (scalarMatrix ω ι b) (E.st.e ι S)
  rw [img_scalarMatrix E S hb, Arith.ker, comap_scalarMatrix_bot ha, inf_bot_eq, Arith.bar_bot,
    (A.pl ℓ).T.rel_of_le bot_le, add_zero, ← scalarMatrix_mul] at h
  exact h

theorem tauAtE_scalarMatrix_intCast (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.tauAtE ℓ (scalarMatrix ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * FiniteLengthSystem.lg S)) := by
  have h1 : intCastMatrix₂ ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [intCastMatrix₂, Matrix.one_apply]
  rw [scalarMatrix_intCast, Arith.tauAtE_smul ℓ hq, Arith.tauAtE_split ℓ (Matrix.one_mul 1), zero_add, Arith.img, h1,
    PP.Sub.map_one, E.st.lg, Fintype.card_fin]

theorem tauAtE_scalarMatrix_ne_top (hS : A.Word (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.tauAtE ℓ (scalarMatrix ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := nonempty_degree A
  exact Arith.tauAtE_ne_top ℓ (d.summable _ _ hS)

theorem tau_scalarMatrix_eq (char : NormCharacter) (hS : A.Word (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.tau (scalarMatrix ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * FiniteLengthSystem.lg S * logNorm a := by
  obtain ⟨d⟩ := nonempty_degree A
  have hlg : FiniteLengthSystem.lg (E.st.e ι S) = finrank ℚ 𝔽 * FiniteLengthSystem.lg S := by rw [E.st.lg, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := exists_log_supNorm_scalarMatrix_le ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := FiniteLengthSystem.lg (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.tau (scalarMatrix ω ι x) (E.st.e ι S)) (FiniteLengthSystem.lg (E.st.e ι S)) C (FiniteLengthSystem.length_nonneg₃ _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [Arith.tau]
    rw [← (Arith.summable_tau (d.summable _ _ hS)).tsum_add (Arith.summable_tau (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [Arith.tauAt_eq, Arith.tauAt_eq, Arith.tauAt_eq, tauAtE_scalarMatrix_mul E S p hx hy,
      ENNReal.toReal_add (tauAtE_scalarMatrix_ne_top E S hS p x) (tauAtE_scalarMatrix_ne_top E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have himg := d.img (scalarMatrix ω ι x) (E.st.e ι S) hS (scalarMatrix_injective ω hx)
    rw [img_scalarMatrix E S hx] at himg
    have h1 := hC₁ x hx
    have h2 := sumLogRowSupport_le (scalarMatrix ω ι x)
    have h3 : FiniteLengthSystem.lg (E.st.e ι S) * Real.log (supNorm (scalarMatrix ω ι x)) ≤ FiniteLengthSystem.lg (E.st.e ι S) * (lh x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (FiniteLengthSystem.length_nonneg₃ _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : intCastMatrix₂ ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [intCastMatrix₂, Matrix.one_apply]
    have h0 : A.eTotalTorsion (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [Arith.eTotalTorsion, Arith.tauAtE_split _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.tau (scalarMatrix ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [Arith.tau_eq (d.summable _ _ hS), scalarMatrix_intCast, Arith.torsionENNReal_smul hq, h0, zero_add, Arith.img, h1,
      PP.Sub.map_one, ENNReal.toReal_ofReal (mul_nonneg (FiniteLengthSystem.length_nonneg₃ _) (Real.log_nonneg hq1)), lp,
      max_eq_right hq1]

end AbcNumberFields.DegreeFree
