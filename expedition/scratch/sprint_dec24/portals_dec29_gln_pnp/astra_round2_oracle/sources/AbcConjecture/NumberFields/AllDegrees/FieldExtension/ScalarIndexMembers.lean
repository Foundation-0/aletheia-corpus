import AbcConjecture.NumberFields.AllDegrees.ScalarExtension
import AbcConjecture.Foundations.Places.Torsion
import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength.Calculus
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Elements
import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas

open scoped ENNReal
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] [DecidableEq ι]

private theorem regular_smul_one (b : Basis n R S) (c : S) :
    regular b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [regular, h, Matrix.one_apply]

private theorem regular_smul_one_mul [Fintype ι] (b : Basis n R S) (c c' : S) :
    regular b (c • (1 : Matrix ι ι S)) * regular b (c' • (1 : Matrix ι ι S)) =
      regular b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [regular_smul_one, regular_smul_one, regular_smul_one, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem regular_algebraMap [Fintype ι] (b : Basis n R S) (r : R) :
    regular b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [regular_smul_one, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 = i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem repr_coe (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽) (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem castMatrix_regular [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : intCastMatrix₂ ℚ (regular ω t) = regular b (toField t) := by
  ext k i
  simp only [intCastMatrix₂, regular, toField, Matrix.map_apply, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, repr_coe ω b hb]

end Cast

private theorem toField_smul_one {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    toField (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [toField, h]

private theorem castMatrix_smul_one₃ {ι : Type} [DecidableEq ι] (q : ℤ) :
    intCastMatrix₂ ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [intCastMatrix₂, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : Arith} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem bar_eq_o_inf_comap {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.bar ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.bar ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.bar_comap ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [castMatrix_smul_one₃, PP.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, PP.Sub.comap_one, top_inf_eq,
    AbcFoundations.Arith.bar_top] at h

private theorem tauAtE_eq_rel_o {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1) (S : A.M.Sub κ)
    (ht : S.map (intCastMatrix₂ ℚ t) = S) (hs : S.map (intCastMatrix₂ ℚ s) = S) :
    A.tauAtE ℓ t S = (A.pl ℓ).T.rel (A.bar ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have hXt : (A.bar ℓ S).map t ≤ A.bar ℓ S := (A.bar_map ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.bar ℓ S).map s ≤ A.bar ℓ S := (A.bar_map ℓ s S).trans_eq (by rw [hs])
  have hXo : A.bar ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.bar_pure ℓ S).1).2.1
  have hmeet : (A.bar ℓ S).map t = A.bar ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf hXt (PP.Sub.map_mono t hXo)) ?_
    have hc : (A.bar ℓ S).comap t ≤ (A.bar ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← PP.Sub.comap_comap]
      exact PP.Sub.comap_mono t (PP.Sub.map_le_iff.1 hXs)
    have hin : (A.pl ℓ).T.o.pow κ ⊓ (A.bar ℓ S).comap t ≤ A.bar ℓ S :=
      (inf_le_inf_left _ hc).trans (bar_eq_o_inf_comap ℓ hq S).ge
    rw [inf_comm, ← PP.Sub.map_inf_comap]
    exact PP.Sub.map_mono t hin
  rw [AbcFoundations.Arith.tauAtE, ht]
  refine RelLength.rel_congr (A.pl ℓ).T.toPreLen ?_
  rw [inf_eq_right.2 hXt, hmeet]

private theorem tauAtE_add_cofactor {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (hts : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (intCastMatrix₂ ℚ t) = S) :
    A.tauAtE ℓ s S + A.tauAtE ℓ t S = ENNReal.ofReal (padicValInt ℓ q * FiniteLengthSystem.lg S) := by
  have hker : PP.Sub.comap (intCastMatrix₂ ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc PP.Sub.comap (intCastMatrix₂ ℚ s) ⊥ ≤ PP.Sub.comap (intCastMatrix₂ ℚ s) (PP.Sub.comap (intCastMatrix₂ ℚ t) ⊥) :=
          PP.Sub.comap_mono _ bot_le
      _ = PP.Sub.comap (intCastMatrix₂ ℚ (t * s)) ⊥ := by
          rw [PP.Sub.comap_comap]
          congr 1
          ext i j
          simp [intCastMatrix₂, Matrix.mul_apply]
      _ = ⊥ := by
        rw [hts, castMatrix_smul_one₃, PP.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, PP.Sub.comap_one]
  have h := AbcFoundations.Arith.tauAtE_mul ℓ s t S
  have himg : AbcFoundations.Arith.img t S = S := ht
  have hone : A.tauAtE ℓ (1 : Matrix κ κ ℤ) S = 0 := AbcFoundations.Arith.tauAtE_split ℓ (Matrix.mul_one 1) S
  have himg1 : AbcFoundations.Arith.img (1 : Matrix κ κ ℤ) S = S := by
    show S.map (intCastMatrix₂ ℚ 1) = S
    rw [intCastMatrix₂, Matrix.map_one _ Int.cast_zero Int.cast_one, PP.Sub.map_one]
  have hk : AbcFoundations.Arith.ker s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [hker, inf_bot_eq]
  rw [himg, hk, AbcFoundations.Arith.bar_bot, (A.pl ℓ).T.rel_of_le bot_le, add_zero, hst,
    AbcFoundations.Arith.tauAtE_smul ℓ hq, hone, zero_add, himg1] at h
  exact h.symm

end Index

section Lipschitz
variable {L : Type} [Lattice L] [ValLat L]

private theorem abs_sub_le_of_monotone {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * ValLat.d1 x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * ValLat.d1 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [ValLat.d1]
    linarith
  have h₂ : F y - F x ≤ c * ValLat.d1 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [ValLat.d1]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

private theorem eq_of_dense {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * ValLat.d1 x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ ValLat.d1 x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ ValLat.d1 x y := (ValLat.abs_val_sub_le y x).trans_eq (ValLat.d1_comm y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hv])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := ValLat.d1_nonneg x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ hv]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))

end Lipschitz

theorem scalarIndexAll : ScalarIndexAll := by
  intro words hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with hq_def
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [hq_def] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [hq_def] using h
  obtain ⟨a', ha'⟩ := hdvd
  have ha'0 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have hv : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by simp [hq_def, padicValInt, Int.natAbs_abs]
  set t := regular ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with ht_def
  set s := regular ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with hs_def
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [hs_def, ht_def, regular_smul_one_mul, mul_comm, ← ha', hqc, regular_algebraMap]
  have hts : t * s = q • 1 := by
    rw [hs_def, ht_def, regular_smul_one_mul, ← ha', hqc, regular_algebraMap]
  have hkeep : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (intCastMatrix₂ ℚ (regular ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [castMatrix_regular ω E.b E.b_eq, toField_smul_one, ← E.st.map, PP.Sub.map_smul_of_isUnit hc'.isUnit,
      PP.Sub.map_one]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.tauAtE ℓ s (E.st.e ι S) + A.tauAtE ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * FiniteLengthSystem.lg S) := by
    intro S
    rw [tauAtE_add_cofactor ℓ hq hst hts _ (hkeep a ha S), E.st.lg, hd, mul_assoc]
  have hfin_t : ∀ S : E.B.M.Sub ι, A.tauAtE ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hfin_s : ∀ S : E.B.M.Sub ι, A.tauAtE ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (intCastMatrix₂ ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (intCastMatrix₂ ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.tauAtE ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [tauAtE_eq_rel_o ℓ hq hwu _ (hu S) (hw' S), tauAtE_eq_rel_o ℓ hq hwu _ (hu S') (hw' S')]
    exact RelLength.rel_mono_left _ ((A.bar ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have hmono_t := hmono hst (hkeep a ha) (hkeep a' ha'0)
  have hmono_s := hmono hts (hkeep a' ha'0) (hkeep a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.tauAtE ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.tauAtE ℓ s (E.st.e ι S)).toReal with hG
  have hFm : Monotone F := fun S S' h => ENNReal.toReal_mono (hfin_t S') (hmono_t h)
  have hGm : Monotone G := fun S S' h => ENNReal.toReal_mono (hfin_s S') (hmono_s h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (hfin_s S) (hfin_t S), ENNReal.toReal_ofReal (mul_nonneg hc (FiniteLengthSystem.length_nonneg₃ S))] at h
    rw [FiniteLengthSystem.val_eq_length, ← h, hF, hG]
    ring
  have hlip := abs_sub_le_of_monotone hFm hGm hFG
  have hword : ∀ S', E.B.Word S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteLengthSystem.length_nonneg₃ S')),
      FiniteLengthSystem.val_eq_length]
  have key := eq_of_dense hc (Nat.cast_nonneg _) hlip _ hword (fun S ε hε => (words A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (hfin_t S)]
  change ENNReal.ofReal (F S) = _
  rw [key, FiniteLengthSystem.val_eq_length]

end AbcNumberFields.DegreeFree
