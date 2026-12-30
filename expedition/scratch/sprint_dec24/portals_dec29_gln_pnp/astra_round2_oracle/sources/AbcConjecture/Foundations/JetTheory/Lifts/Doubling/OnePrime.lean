module

public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
open HCone

theorem height_count {a b Z S β m : ℝ} (hS : 0 ≤ S) (hSZ : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 hSZ)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left hSZ hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

def node (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem node_injective (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (node k v : K) := fun v w h => by
  simp only [node, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

theorem nodeMat_node (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    intCastMatrix₂ K !![1, ((v : ℕ) : ℤ); 0, 1] = HarderNarasimhan.nodeMat (((node k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [HarderNarasimhan.nodeMat, intCastMatrix₂, node]

def nodeData {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (hk : Function.Injective fun v => (node k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) R) : HarderNarasimhan.Data M k where
  g v := intCastMatrix₂ K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [intCastMatrix₂, Matrix.det_fin_two]
  apart v w h e := h (hk (by simpa [intCastMatrix₂, node, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem off_of_ne {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (D : HarderNarasimhan.Data M k)
    (hg : ∀ v, D.g v = intCastMatrix₂ K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ} (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.Off ((Q : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [HarderNarasimhan.Data.lin, hg, intCastMatrix₂] using hQ v⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n j k : ℕ} {lam η α : ℝ} (S : Site Wb n lam η)

theorem dist_fib_le (hk : k ≤ p) (D : HarderNarasimhan.Data Wb.M k) (hg : ∀ v, D.g v = intCastMatrix₂ _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.Off (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.fib (Q, (1 : ℤ))) (S.inc (hZ p (node k) x Q)) ≤ ∑ v, dist (D.z v) (S.inc (x v)) := by
  have hc := node_injective (AlgebraicClosure (ZMod p)) p hk
  have e : D.fib (Q, (1 : ℤ)) = hZ p (node k) D.z Q := by
    rw [integerNodeFiber_eq_fib p hc Wb.mass D (fun v => (hg v).trans (nodeMat_node _ v)), ← D.hnCurve_fiber_of_off hQ, Int.cast_one]
  rw [e, Site.inc, ← integerNodeFiber_hom p hc]
  exact lipschitz_dist_integerNodeFiber_le p hc _ _ Q

def lab {W : ResData p} (T : Tower W n lam η) (j : ℕ) (α : ℝ) (E E' : NameSampleSpace → ZMod (p ^ n)) : W.M.F :=
  loNNReal η lam • (T.TowerInterpolant j α E ⊞₂ T.G j E')

theorem dist_move {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : NameSampleSpace → ℤ} (hX : Loc X) (hY : Loc Y)
    {z : Wb.M.F} {δ : ℝ} (h : ∀ E E', Hat s E X → Hat s E' Y → dist z (S.inc (lab S.T j α E E')) ≤ δ) (g : Ren)
    {E E' : NameSampleSpace → ZMod (p ^ n)} (hE : Hat s E (variableMap₂ g X)) (hE' : Hat s E' (variableMap₂ g Y)) :
    dist (g • z) (S.inc (lab S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (hat_back hE hX) (hat_back hE' hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.inc_act, lab, lab, smul_comm, g_box, (isNormalPoint_Ga S.T hj hα).eqv _ _ hE.1,
    (S.T.GIsNormalPoint j hj.le).eqv _ _ hE'.1]

theorem norm_label_le {W : ResData p} (T : Tower W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ wd η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : Unif E) (hE' : Unif E') :
    nrm (lab T j α E E') ≤ 2 * lo η lam * √(n * wd η) := by
  rw [lab, nrm_smul, loNNReal, Real.coe_toNNReal _ hl]
  have := (nrm_box_le _ _).trans (add_le_add (norm_interpolation_le T hj hα hw hE) (nrm_G_le T hj.le hw hE'))
  nlinarith

theorem height_arith {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (hZ₀ : 0 ≤ Z) (hZ : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have hτ0 : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : WindowParameterBounds η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem curve_nrm_node {W : ResData p} (T : Tower W n lam η) :
    let x := fun v : Fin k => lab T j α (ln E₁ E₂ (node k v)) E₂
    (∀ v, (k * nrm (x v)) ^ 2 - nrm (hZ p (node k) x Q) ^ 2 ≤ 2 * k * lo η lam * (hi η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * loNNReal η lam)⁻¹ • hZ p (node k) x Q)
      (T.TowerInterpolant j (α - 1 / k) (ln E₁ E₂ Q) ⊞₂ T.TowerInterpolant j (1 / k) E₂) ≤ η * √(2 * wd η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.nodes_mix j hj k (node k) Q α E₁ E₂ (by omega) (node_injective _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.exp_le, hw.small]

include hl
theorem dist_target {h : Wb.M.F} {e : ℝ}
    (hh : dist h (S.inc (hZ p (node k) (fun v => lab S.T j α (ln E₁ E₂ (node k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * loNNReal η lam)⁻¹ • h) (S.inc (S.T.TowerInterpolant j (α - 1 / k) (ln E₁ E₂ Q) ⊞₂ S.T.TowerInterpolant j (1 / k) E₂)) ≤
      e + 2 * η * √(wd η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.lo_ge]
  have h₁ := (curve_nrm_node hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.inc_dist, S.inc_smul] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [HCone.dist_smul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, loNNReal, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * wd η) ≤ 2 * √(wd η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * wd η) / k ≤ η * (2 * √(wd η)) / k := by gcongr
      _ = _ := by ring

theorem height_loc {W : ResData p} (T : Tower W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(wd η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - nrm (lab T j α (ln E₁ E₂ (node k v)) E₂)| ≤ β)
    (hb : |b - nrm (hZ p (node k) (fun v => lab T j α (ln E₁ E₂ (node k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * wd η) := by
  set x := fun v : Fin k => lab T j α (ln E₁ E₂ (node k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.lo_ge]
  have hw0 : 0 ≤ wd η := by linarith [hw.wd_ge, hw.pos]
  have hZ₀ : 0 ≤ ∑ v, nrm (x v) := Finset.sum_nonneg fun v _ => nrm_nonneg _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => nrm (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hZ : ∑ v, nrm (x v) ≤ k * nrm (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (curve_nrm_node hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, nrm (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (height_count (m := k * lo η lam * ((1 + η) * lo η lam * √(wd η) ^ 2)) (nrm_nonneg _)
    (norm_integerNodeFiber_le p (node_injective _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ hZ₀ hZ 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := height_arith (k := k) (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (wd η)) hη ((abs_nonneg _).trans hb) hβ hZ₀ (hZ.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact norm_label_le T hj ⟨by linarith, hα'⟩ hw0 hlo (uniform_linearForm hE _) (unif_pair_iff.1 hE).2.1

end AbcFoundations.JetTheory.Double
