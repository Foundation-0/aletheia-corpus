import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ArithmeticDatum.MatrixAction

open scoped BigOperators ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace PartitionModelExtensionParty
variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed}
  (h : IsPower (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem e_map_scalar (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (intCastMatrix₂ ℚ (regular ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : toField (Matrix.of fun _ _ : Unit => c) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [toField]
  rw [← regular_toField E.b_eq, ← E.st.map, ht, map_smul_one_eq hc']

private theorem bar_map_scalar_le (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.bar ℓ (E.st.e Unit S)).map (regular ω (Matrix.of fun _ _ : Unit => c)) ≤ A.bar ℓ (E.st.e Unit S) := by
  have key := A.bar_map ℓ (regular ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [e_map_scalar E c hc S] at key

private theorem bar_inf_map_o (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.bar ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (regular ω (Matrix.of fun _ _ : Unit => a)) =
      (A.bar ℓ (E.st.e Unit S)).map (regular ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set Sb := A.bar ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := regular ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.bar_pure ℓ (E.st.e Unit S)).1
  have hC : Sb ∈ T.C _ := hpure.1
  have hOC : O ∈ T.C _ := Closed.o_mem_C
  refine le_antisymm ?_ (le_inf (bar_map_scalar_le E ℓ a ha S) (PP.Sub.map_mono _ hpure.2.1))
  set Y := Sb ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.map_mem'' R O hOC)
  set Z := O ⊓ Y.comap R
  have hZ : Z ∈ T.C _ := T.inf_comap R O hOC Y hY
  have hYZ : Z.map R = Y := by
    rw [PP.Sub.map_inf_comap]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have ha'0 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := regular ω (Matrix.of fun _ _ : Unit => a')
  have hRR : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        intCastMatrix₂ (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, intCastMatrix₂,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show regular ω _ * regular ω _ = _
    rw [← regular_mul, e1, regular_castM, amplify_smul_one]
    exact Matrix.ext fun i j => by simp only [intCastMatrix₂, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.pw (padicValInt ℓ q) Z := A.atPrime ℓ Z hZ q hq
  have h2 : Sb ⊓ O.map (q • 1) = T.pw (padicValInt ℓ q) Sb := by
    rw [A.atPrime ℓ O hOC q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ Sb ⊓ O.map (q • 1) := by
    rw [← hRR, ← PP.Sub.map_map, ← PP.Sub.map_map, hYZ]
    exact le_inf ((PP.Sub.map_mono _ inf_le_left).trans (bar_map_scalar_le E ℓ a' ha'0 S))
      (PP.Sub.map_mono _ inf_le_right)
  rw [h1, h2] at h3
  rw [← hYZ]
  exact PP.Sub.map_mono _ ((Closed.uniformizerPow_le_uniformizerPow_iff _ hZ hC).1 h3)

theorem rel_barOver_opOver (hs : E.ScalarIndex fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit) (ha : a ≠ 0) :
    T'.rel (E.barOver ℓ h Unit S) (h.opOver ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FiniteLengthSystem.lg S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [Arith.tauAtE] at hidx
  rw [e_map_scalar E a ha S] at hidx
  have hrel := h.rel (E.barOver ℓ h Unit S) (h.opOver ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have hop : h.e Unit (h.opOver ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (regular ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [IsPower.opOver, OrderIso.apply_symm_apply, h.e_o]
  rw [E.e_barOver, hop, ← (A.pl ℓ).T.rel_inf,
    bar_inf_map_o E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * FiniteLengthSystem.lg S =
      padicValInt ℓ (Algebra.norm ℤ a) * FiniteLengthSystem.lg S / finrank ℚ 𝔽 by ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _)]
  exact hrel

end PartitionModelExtensionParty
end AbcNumberFields.DegreeFree
