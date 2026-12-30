import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality

private theorem logHouse_sub_intCast_le (hF : HouseFacts) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : lh (s - (N : 𝓞 F)) ≤ lh s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, hadd, -⟩ := hF s (-(N : 𝓞 F))
  have hNR : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have hexp : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (hNR.trans hexp)
  rw [sub_eq_add_neg]
  linarith

private theorem eq_of_intCast_eq {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem fibreRedOf : FibreRedOf := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, hred⟩ := S.laws.curve.red C
  have hkR : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : LogSum g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX hkR)⟩
  have m1 := L.of_below hfg hg' S.η_pos
  have hlog : ∀ v, logNorm (s - (N v : A.O)) ≤ T := fun v =>
    (hF (s - (N v : A.O)) 0).2.1.trans ((logHouse_sub_intCast_le hF s (C.le v)).trans hT)
  have m2 := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.O))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (hlog v)
  have m3 : S.Most 0 fun P : A.FieldPair => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (eq_of_intCast_eq (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and m3 m2) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : Witt P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := hred P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end AbcNumberFields.DegreeFree.Layer
