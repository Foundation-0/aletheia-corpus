module

public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.Nodes
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.Sums
import AbcConjecture.Foundations.Places.PureIndexFunction.Index
import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthSum

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace AbcFoundations
namespace AbcPoint
open Arith PP.Sub Matrix Closed

theorem bSub_sub_vol_le {T : Closed} {S n : T.toPP.Sub Unit} (hS : T.Pure S) (hn : n ∈ T.L Unit) :
    T.bSub S n - T.toNormSys.vol n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  have ho : T.o ∈ T.L Unit := BSub.o_mem_L
  have lim := (tendsto_bSub hS hn).sub (tendsto_bSub hS ho)
  rw [bSub_o hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨hnL, hnφ⟩ := index_inf_uniformizerPow hS hn φ
  obtain ⟨hoL, hoφ⟩ := index_inf_uniformizerPow hS ho φ
  have le : S ≤ T.pw (-φ) S := (uniformizerPow_zero hS.1).ge.trans (uniformizerPow_anti (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.rel_sup_le T.o (n ⊔ S) (T.pw (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (BSub.rel_ne_top (T.L_le _ ho)
    ((mem_L_iff ((T.C _).sup_mem (T.L_le _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.rel_anti_right _ le_sup_left)))) h₁
  have h₃ := idx_eq_vol hoL hnL
  have h₄ : 0 ≤ (T.rel (n ⊔ T.pw (-φ) S) (T.o ⊔ T.pw (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, hoφ, NormSys.vol_o]
  simp only [idx, PP.Sub.pow_unit] at h₃ ⊢
  linarith

variable {A : Arith} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def lat (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toPP.Sub Unit :=
  (A.pl ℓ).T.pw (q * (R₀ - j)) ((A.pl ℓ).joinMap ((q : ℝ≥0) • y)).pt.1

theorem lat_mem (q j : ℕ) : lat ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := uniformizerPow_mem_L _ ((A.pl ℓ).joinMap _).pt.2

theorem bSub_lat (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.bSub (A.bar ℓ S) (lat ℓ q y R₀ j) - (A.pl ℓ).T.toNormSys.vol (lat ℓ q y R₀ j) =
      A.bAt ℓ S ((A.pl ℓ).nu ((q : ℝ≥0) • y)) + q * ((1 - FiniteLengthSystem.lg S) * (R₀ - j - y.mean)) := by
  have hν := ((A.pl ℓ).nu ((q : ℝ≥0) • y)).pt.2
  have e : lat ℓ q y R₀ j = (A.pl ℓ).T.pw (-(-(q * (R₀ - j - y.mean)))) ((A.pl ℓ).nu ((q : ℝ≥0) • y)).pt.1 := by
    rw [Place.nu_pt, ← uniformizerPow_add _ _ ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap _).pt.2), Fil.mean_smul, lat]
    congr 1
    push_cast
    ring
  have vol : (A.pl ℓ).T.toNormSys.vol ((A.pl ℓ).nu ((q : ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).nu_ray_laws _ y).2.1
  rw [e, bSub_uniformizerPow (A.bar_pure ℓ S).1 hν, vol_uniformizerPow _ hν, vol, (A.bar_pure ℓ S).2, bAt, Fintype.card_unit]
  push_cast
  ring

theorem map_le_lat (hy : A.Fin' y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ} (hw : u ^ (i - j) ∣ w) :
    (A.bar ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤ lat ℓ (padicValInt ℓ u) y R₀ j := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀ : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.bar_pure ℓ (y.step (R₀ - i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val : padicValInt ℓ (u ^ (i - j)) = (i - j) * q := by
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow, hq, padicValInt]
  have h₂ : (q : ℝ) * (R₀ - j) + -(q * (R₀ - i)) ≤ ((i - j) * q : ℕ) := by
    have : (i : ℝ) ≤ (i - j : ℕ) + j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).nuTilde_isLUB _ (hy.smul q).1).1 ⟨q * (R₀ - i), rfl⟩
  simp only [Fil.smul_step hq₀, NNReal.coe_natCast, ← A.bar_unit] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (map_smul_le _ _ _).trans (le_trans ?_
    ((uniformizerPow_le_uniformizerPow_iff _ ((A.pl ℓ).T.power_mem_aux _ _ hC) ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap _).pt.2)).2 h₃))
  rw [← uniformizerPow_add _ _ hC, A.ell ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact uniformizerPow_anti h₂ hC

theorem mem_bar_of_mem_bar_directSum {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x} (hx : x ∈ (A.bar ℓ (HarderNarasimhan.directSumSub U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.bar ℓ (U j)).1 := by
  rw [bar_tensorDirectSum] at hx
  exact mem_comap_selectionMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j))

theorem bar_node {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.bar ℓ (node (intCastMatrix₂ ℚ g) y R₀ e) = (A.bar ℓ (coef y R₀ e)).map (HarderNarasimhan.formMat g e) := by
  have split : HarderNarasimhan.formMat g.adjugate e * HarderNarasimhan.formMat g e = 1 := by
    rw [← HarderNarasimhan.formMat_mul, mul_adjugate, hg, one_smul, HarderNarasimhan.formMat_one]
  rw [← bar_img_split ℓ split, node]
  exact congrArg (fun t => A.bar ℓ (PP.Sub.map t _)) (HarderNarasimhan.formMat_map (Int.castRingHom ℚ) g e).symm

variable (d : Degree A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ} {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem le_tauAt (hΓ : A.Word Γ) (hy : A.Fin' y) (hz : A.Fin' z) (hR : HarderNarasimhan.IsIntegerLabel z R₁) (hg : g.det = 1)
    (le : Γ ≤ node (intCastMatrix₂ ℚ g) y R₀ e)
    (top : img (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (subDirectSum Γ (HarderNarasimhan.filtrationLattice z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * HarderNarasimhan.formMat g e) j i) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).nu ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, stepColength z R₁ j * (R₀ - j - y.mean) ≤
      A.tauAt ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (subDirectSum Γ (HarderNarasimhan.filtrationLattice z R₁)) := by
  have fin := tauAtE_ne_top ℓ (d.summable (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) _
    (word_osum_of_word hΓ (word_tensorDirectSum fun j : Fin (2 * R₁) => hz.2 (R₁ - j))))
  have image : (A.bar ℓ Γ).map r ≤ (A.bar ℓ (coef y R₀ e)).map (r * HarderNarasimhan.formMat g e) := by
    rw [← PP.Sub.map_map, ← bar_node ℓ hg]
    exact map_mono r ((A.bar ℓ).mono le)
  have coords := (A.pl ℓ).T.sum_rel_le_rel_pow (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => lat ℓ (padicValInt ℓ u) y R₀ j ⊔ A.bar ℓ (z.step (R₁ - j)))
    (X := (A.bar ℓ Γ).map r ⊔ A.bar ℓ (HarderNarasimhan.filtrationLattice z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := mem_sup.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact mem_sup.2 ⟨_, act_mem j (mem_bar_of_mem_bar_directSum ℓ hc) fun i => map_le_lat ℓ hy hu hℓ (dvd j i), _,
        mem_bar_of_mem_bar_directSum ℓ hs j, rfl⟩
  have tau : A.tauAtE ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (subDirectSum Γ (HarderNarasimhan.filtrationLattice z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.bar ℓ Γ).map r ⊔ A.bar ℓ (HarderNarasimhan.filtrationLattice z R₁)) := by
    rw [tauAtE, show PP.Sub.map _ _ = _ from top, bar_top, A.bar_oplus, map_fromCols, PP.Sub.map_one]
  rw [← tau] at coords
  rw [b_eq_sum ℓ hR _ ((A.pl ℓ).nu_ray_laws _ y).2.1, sum_levels R₁ fun a => A.bAt ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (bSub_lat ℓ _ j _).ge.trans
    (bSub_sub_vol_le (A.bar_pure ℓ _).1 (lat_mem ℓ _ _))

theorem le_sum_tauAt (hΓ : A.Word Γ) (hy : A.Fin' y) (hz : A.Fin' z) (hR : HarderNarasimhan.IsIntegerLabel z R₁) (hg : g.det = 1)
    (le : Γ ≤ node (intCastMatrix₂ ℚ g) y R₀ e)
    (top : img (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (subDirectSum Γ (HarderNarasimhan.filtrationLattice z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * HarderNarasimhan.formMat g e) j i) :
    A.gain u z y + Real.log u * ∑ j, stepColength z R₁ j * (R₀ - j - y.mean) ≤ ∑ ℓ ∈ primes u, Real.log ℓ *
      A.tauAt ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (subDirectSum Γ (HarderNarasimhan.filtrationLattice z R₁)) := by
  rw [gain_eq hu, ← sum_primes_log hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [gainAt, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (le_tauAt ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((mem_primes hu).1 hℓ))) (Real.log_natCast_nonneg _)

end AbcPoint
end AbcFoundations
