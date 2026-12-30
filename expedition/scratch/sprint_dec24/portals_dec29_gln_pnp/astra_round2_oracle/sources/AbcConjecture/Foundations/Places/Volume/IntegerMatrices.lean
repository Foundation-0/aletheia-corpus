module

public import AbcConjecture.Foundations.Places.Volume.Elements
import AbcConjecture.Foundations.Preliminaries.Primes.LogProductFormula

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace AbcFoundations
namespace IntegerMatrixVolume
open Arith PP.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : Arith} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem tauAtE_congr (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ comap (intCastMatrix₂ ℚ t - intCastMatrix₂ ℚ t') ⊥) :
    A.tauAtE ℓ t S = A.tauAtE ℓ t' S := by
  have hbar : A.bar ℓ S ≤ comap (t - t') ⊥ := by
    rw [← inf_eq_left.2 h, ← cast_sub, bar_ker]
    exact inf_le_right
  rw [tauAtE, tauAtE, map_congr h, map_congr hbar]

theorem tauAtE_plus [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : img t' S' ≤ img t S) :
    A.tauAtE ℓ t S = A.tauAtE ℓ (fromCols t t') (subDirectSum S S') +
      A.tauAtE ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (ker (fromCols t t') (subDirectSum S S')) := by
  have hle : (A.bar ℓ S).map t ⊔ (A.bar ℓ S').map t' ≤ A.bar ℓ (img t S) :=
    sup_le (A.bar_map ℓ t S) ((A.bar_map ℓ t' S').trans ((A.bar ℓ).monotone h))
  have hproj := map_snd_ker S S' (intCastMatrix₂ ℚ t) (intCastMatrix₂ ℚ t')
  rw [inf_eq_left.2 (map_le_iff_le_comap.1 h)] at hproj
  rw [tauAtE, tauAtE, tauAtE, bar_ker, A.bar_oplus, map_snd_ker, ker, cast_fromCols, cast_fromCols, cast_zero,
    cast_one, hproj, (A.pl ℓ).T.rel_inf, ← PreLen.rel_map_left, map_fromCols, map_fromCols, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, PreLen.rel_sup_left']

theorem tau_congr {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.tauAtE ℓ t S = A.tauAtE ℓ t' S') :
    A.tau t S = A.tau t' S' := by simp only [tau, tauAt_eq, h]

theorem tau_eq_zero {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.tauAtE ℓ t S = 0) : A.tau t S = 0 := by
  simp [tau, tauAt_eq, h]

theorem tau_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.tau t S = 0 :=
  tau_eq_zero fun ℓ => tauAtE_split ℓ h S

def logSum (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem logSum_add (f g : Nat.Primes → ℝ≥0∞) : logSum (fun ℓ => f ℓ + g ℓ) = logSum f + logSum g := by
  simp only [logSum, mul_add, ENNReal.tsum_add]

theorem torsionENNReal_eq_logSum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.eTotalTorsion t S = logSum fun ℓ => A.tauAtE ℓ t S := rfl

theorem logSum_padicValInt (q : ℤ) : logSum (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := hasSum_log_padicValInt q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem log_abs_nonneg (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q

variable (d : Degree A)
include d

theorem tau_add (hS : A.Word S) (hS' : A.Word S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.tau t S + A.tau t' S' = (logSum fun ℓ => A.tauAtE ℓ t S + A.tauAtE ℓ t' S').toReal := by
  rw [logSum_add, tau_eq (d.summable t S hS), tau_eq (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), torsionENNReal_eq_logSum, torsionENNReal_eq_logSum]

theorem tau_eq_add {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.Word X) (hS : A.Word S) (hS' : A.Word S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.tauAtE ℓ u X = A.tauAtE ℓ t S + A.tauAtE ℓ t' S') : A.tau u X = A.tau t S + A.tau t' S' := by
  rw [tau_add d hS hS', tau_eq (d.summable u X hX), torsionENNReal_eq_logSum, funext h]

theorem tau_smul (hS : A.Word S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.tau (q • t) S = A.tau t S + FiniteLengthSystem.lg (img t S) * Real.log |(q : ℝ)| := by
  rw [tau_eq (d.summable _ S hS), tau_eq (d.summable t S hS), torsionENNReal_smul hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (FiniteLengthSystem.length_nonneg₃ _) (log_abs_nonneg q))]

theorem tau_det [DecidableEq κ] (hS : A.Word S) {t : Matrix κ ι ℤ} (ht : img t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.tau (p * t) S = A.tau t S + Real.log |(p.det : ℝ)| := by
  rw [tau_eq (d.summable _ S hS), tau_eq (d.summable t S hS), torsionENNReal_eq_logSum, funext fun ℓ => rel_map_det ℓ hp ht,
    logSum_add, logSum_padicValInt, ← torsionENNReal_eq_logSum, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_abs_nonneg _)]

theorem tau_mul (hS : A.Word S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.tau (s * t) S + A.tau t (ker (s * t) S) = A.tau s (img t S) + A.tau t S := by
  rw [tau_add d hS (word_ker _ hS), tau_add d (word_map _ hS) hS]
  refine congrArg (fun f => (logSum f).toReal) (funext fun ℓ => ?_)
  rw [← tauAtE_mul, ← img_ker_mul]
  rfl

theorem vol_smul (hS : A.Word S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.vol S (q • t) = d.vol S t + FiniteLengthSystem.lg (img t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [Degree.vol, Degree.vol, tau_smul d hS hq, img_eq hq' (cast_smul q t), ker_eq hq' (cast_smul q t), add_assoc]

theorem vol_congr {t t' : Matrix κ ι ℤ} (h : S ≤ comap (intCastMatrix₂ ℚ t - intCastMatrix₂ ℚ t') ⊥) : d.vol S t = d.vol S t' := by
  rw [Degree.vol, Degree.vol, tau_congr fun ℓ => tauAtE_congr ℓ h, ker, ker_congr h, img, map_congr h]

theorem vol_eq_zero {t : Matrix κ ι ℤ} (h : img t S = ⊥) : d.vol S t = 0 := by
  have hker : ker t S = S := inf_eq_left.2 (map_le_iff_le_comap.1 h.le)
  have htau : A.tau t S = 0 := tau_eq_zero fun ℓ => (A.pl ℓ).T.rel_of_le (by
    rw [show S.map (intCastMatrix₂ ℚ t) = ⊥ from h, bar_bot]
    exact bot_le)
  rw [Degree.vol, hker, h, htau, deg_bot]
  ring

theorem vol_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.vol S t = d.deg S - d.deg (img t S) := by
  have h' : intCastMatrix₂ ℚ s * intCastMatrix₂ ℚ t = 1 := by rw [← cast_mul, h, cast_one]
  rw [Degree.vol, tau_split h, ker, ker_eq_bot h', inf_bot_eq, deg_bot, sub_zero, add_zero]

theorem vol_osum_fromBlocks (hS : A.Word S) (hS' : A.Word S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.vol (subDirectSum S S') (fromBlocks t 0 0 t') = d.vol S t + d.vol S' t' := by
  rw [Degree.vol, tau_eq_add d (word_osum_of_word hS hS') hS hS' fun ℓ => tauAtE_fromBlocks_osum ℓ t t' S S', ker, img,
    cast_fromBlocks, ker_fromBlocks, map_fromBlocks, d.oplus _ _ hS hS', d.oplus _ _ (word_ker t hS) (word_ker t' hS'),
    d.oplus _ _ (word_map _ hS) (word_map _ hS'), Degree.vol, Degree.vol]
  ring

theorem vol_perm (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.Word S) (t : Matrix κ ι ℤ) :
    d.vol (perm e S) (t.submatrix f.symm e.symm) = d.vol S t := by
  have cast : intCastMatrix₂ ℚ (t.submatrix f.symm e.symm) = (intCastMatrix₂ ℚ t).submatrix f.symm e.symm := rfl
  rw [Degree.vol, tau_congr fun ℓ => tauAtE_perm ℓ e f t S, ker, img, cast, ker_perm, img_perm, d.reindex e _ hS,
    d.reindex e _ (word_ker t hS), d.reindex f _ (word_map _ hS), Degree.vol]

theorem vol_act (g : GG Name) (hS : A.Word S) (t : Matrix κ ι ℤ) :
    d.vol ((A.act.hom g).app ι S) t = d.vol S t := by
  have hker : ker t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (ker t S) := by
    rw [PP.Hom.app_inf, (A.act.hom g).app_comap, PP.Hom.app_bot]
  rw [Degree.vol, tau_congr fun ℓ => tauAtE_act ℓ g t S, hker, img, ← (A.act.hom g).app_map, d.act g _ hS,
    d.act g _ (word_ker t hS), d.act g _ (word_map _ hS), Degree.vol]

theorem vol_det [DecidableEq κ] (hS : A.Word S) {t : Matrix κ ι ℤ} (ht : img t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.vol S (p * t) = d.vol S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (intCastMatrix₂ ℚ p).det := by
    rw [intCastMatrix₂, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have himg : img (p * t) S = img t S := by
    rw [img_mul, ht]
    exact PP.Sub.map_top (Matrix.mul_nonsing_inv _ hu)
  have hker : ker (p * t) S = ker t S := by
    rw [ker, cast_mul, ← comap_comap, ker_eq_bot (Matrix.nonsing_inv_mul _ hu)]
  rw [Degree.vol, himg, hker, tau_det d hS ht hp, Degree.vol, add_assoc]

theorem vol_mul (hS : A.Word S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.vol S (s * t) + d.vol (ker (s * t) S) t = d.vol S t + d.vol (img t S) s := by
  have := tau_mul d hS s t
  simp only [Degree.vol, ker_ker_mul, img_ker_mul, img_mul]
  linarith

theorem vol_plus [DecidableEq ι'] (hS : A.Word S) (hS' : A.Word S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : img t' S' ≤ img t S) :
    d.vol (subDirectSum S S') (fromCols t t') = d.vol S t -
      d.vol (ker (fromCols t t') (subDirectSum S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hX := word_osum_of_word hS hS'
  have htau := tau_eq_add d hS hX (word_ker _ hX) fun ℓ => tauAtE_plus ℓ h
  have himg : img (fromCols t t') (subDirectSum S S') = img t S := by
    rw [img, cast_fromCols, map_fromCols, sup_eq_left.2 h]
  have hproj : img (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (ker (fromCols t t') (subDirectSum S S')) = S' := by
    rw [img, ker, cast_fromCols, cast_fromCols, cast_zero, cast_one, map_snd_ker]
    exact inf_eq_left.2 (map_le_iff_le_comap.1 h)
  have hker : ker (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (ker (fromCols t t') (subDirectSum S S')) =
      subDirectSum (ker t S) ⊥ := by
    rw [ker, ker, cast_fromCols, cast_fromCols, cast_zero, cast_one, ker_snd_ker]
  simp only [Degree.vol, himg, hproj, hker]
  rw [d.oplus _ _ hS hS', d.oplus _ _ (word_ker t hS) word_bot, deg_bot]
  linarith

end IntegerMatrixVolume
end AbcFoundations
