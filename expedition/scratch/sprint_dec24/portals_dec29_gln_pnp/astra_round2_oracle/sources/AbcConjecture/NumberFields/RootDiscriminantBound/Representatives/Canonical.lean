import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

private theorem off_self {𝒜 : Type} (Z : 𝒜 → IVar) : Off Z Z 0 := by
  simp [Off, JetTheory.pr]

private theorem pulls_member {A : Host} {n : ℕ} (K : Ctx A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [Kind σ] (α : σ) :
    Pulls (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (Kind.int α))
      (fun _ : Unit => K.rows σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [form, Ctx.rows, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem exists_term (hPoint : ExactPointLaws) (hMove : RepresentativeMoveLaws) (hRow : RowFacts) {A : Host}
    {n : ℕ} {K : Ctx A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [Kind σ]
    (Z : σ × K.C → IVar) (z : σ → ℝ) (hconf : IsConfiguration₂ Z (K.fl z) 0)
    (hsize : ∀ α, K.Size (Kind.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.Obj (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.er 90 * K.lam * K.J)) y ∧
      K.S.Most (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.RepAt P Z (K.rows σ) (Pi.single i t) y ((t : ℝ) * K.er 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : IsConfiguration₂ (fun I => Z (α, I)) (fun I => z α + offset K.x I) 0 :=
    AbcNumberFields.E.Var.confComp Z (K.fl z) 0 hconf ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, hlab, hD⟩, B, hB, hrep⟩ := hK.one (Kind.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, hyfin, hylab, hyD, hdist⟩ := A.exists_round_smul hfin hlab.within t
  refine ⟨y, ⟨hyfin, hylab, hyD.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP hPB => ?_⟩
  have hframe : FrameAt P (K.rows σ) := ((hRow K).1 σ).frame P
  have h1 : K.S.RepAt P Z (fun _ : Unit => K.rows σ α) (Pi.single ((), j) 1) y₁ (K.er 90)
      (100 * K.π) := by
    have := (hMove K.S P _ _ _ _ _ _ hP (hrep P hP hPB)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (off_self _) (pulls_member K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (hMove K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (hMove K.S P _ _ _ _ _ _ hP h2).near y ((t : ℝ) * K.er 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (hPoint K.S P (K.rows σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE


private theorem size_bounds {A : Host} {n : ℕ} {K : Ctx A n} (hN : K.Nums) {b : Bool} {z : ℝ}
    (h : K.Size b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, hlP, hXJ, hW, hW2, hx⟩ := hN.zs
  have hJ := hN.J_pos
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.mul_div_le hJ.le (by norm_num)
  have h60 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self hJ.le (hN.one_le_pow 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.zX := by simpa [Ctx.Size] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.zW + i * K.L := by
      simpa [Ctx.Size] using h
    have hL := hN.L_pos
    have hiR : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have hiL : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right hiR hL.le
        _ = K.J + K.L := by rw [add_mul, hN.pow_mul_L, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left hJ.le (hN.pow_pos' 12) (hN.pow_le_pow (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have hJ12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJ.le (hN.pow_pos' 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem height_eq_sum_pairs {A : Host} {n : ℕ} (K : Ctx A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.hgt z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [Ctx.hgt, Heights.mass, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem hasKOf : HasKOf := by
  intro hMostTorsionFarFromZeros hPoint hMove hSum hRow A n K hK σ _ _ _ Z z a hconf hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    exists_term hPoint hMove hRow hK Z z hconf hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with hNdef
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with hRdef
  have hNQ : N ≤ K.Q ^ 16 := by
    rw [hNdef, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.n_le
  have hNQR : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast hNQ
  have hρ₁ : 1 ≤ K.ρ₁ := hN.slim.2.1
  have hk : 1 ≤ K.k := (hN.nat_one_le_pow 122).trans hN.nodes.1
  have hρ₀ρ : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have hNR : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ hNQ
      _ = K.Q ^ 45 * K.ρ₁ := by rw [hRdef]; ring
      _ ≤ K.ρ₀ := hN.slim.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.nat_one_le_pow 28) hρ₁
    have hQ := hN.Q_ge
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [hRdef, this]
    nlinarith
  have hJ := hN.J_pos
  have hL := hN.lam_pos
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.er 90 * K.lam * K.J
    with hcdef
  have hobj' : ∀ i, A.Obj R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have hsumD : ∑ i, ((a i : ℝ) * c i + K.S.mg) =
      K.hgt z a + (∑ i, (a i : ℝ)) * (K.er 90 * K.lam * K.J) + N * K.S.mg := by
    rw [height_eq_sum_pairs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [hcdef, mul_add]
    rfl
  have hmg : (N : ℝ) * K.S.mg ≤ K.J := by
    calc (N : ℝ) * K.S.mg ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.mg (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (hNQR.trans (hN.pow_le_pow (by norm_num)))
            (div_nonneg hJ.le (hN.pow_pos' 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.pow_pos' 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have hE62 : (∑ i, (a i : ℝ)) * (K.er 90 * K.lam * K.J) ≤ K.er 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.er 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.er 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.geomScale_pos 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.er 90) * K.lam * K.J := by ring
      _ = K.er 62 * K.lam * K.J := by rw [hN.pow_mul_geomScale (by norm_num : 90 = 62 + 28)]
  have h62 : 100 * K.er 62 ≤ K.er 60 := hN.hundred_mul_geomScale_le (by norm_num)
  have h100 : (100 : ℝ) ≤ K.lam := by
    have := hN.mul_pow_le (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.lam_ge
  have he60 : 1 ≤ K.er 60 := hN.one_le_geomScale le_rfl
  have hJE : 100 * K.J ≤ K.er 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.er 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this hJ.le
  have hDsum : ∑ i, ((a i : ℝ) * c i + K.S.mg) ≤ K.hgt z a + K.er 60 * K.lam * K.J := by
    have h1 : 100 * (K.er 62 * K.lam * K.J) ≤ K.er 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right h62 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [hsumD]
    linarith
  have hterm : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.n_le'
    obtain ⟨hz0, hz2⟩ := size_bounds hN (hsize i.1)
    have hκ := K.S.κ_nonneg
    exact mul_le_mul (mul_le_mul hj hN.kap.2 hκ hN.Q_pos.le) hz2 hz0 (by positivity)
  have hhgt : K.hgt z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [height_eq_sum_pairs]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.Q_pos; positivity)
  have hD₁ : K.hgt z a + K.er 60 * K.lam * K.J ≤ K.D₁ := by
    have hel : K.er 60 ≤ K.lam := (hN.geomScale_antitone (Nat.zero_le 60)).trans_eq Ctx.Nums.geomScale_zero
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have h29 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.mul_pow_le (by norm_num)
    have h1 := hN.one_le_pow 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.er 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right hel (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.slim.2.2.1
    nlinarith
  have hD₁D₀ : K.D₁ ≤ K.D₀ := by
    have hD₁0 : 0 ≤ K.D₁ := le_trans (by positivity) hN.slim.2.2.1
    have hkR : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left hD₁0 hkR).trans hN.nodes.2.2.1
  have hDm : ∑ i, ((a i : ℝ) * c i + K.S.mg) ≤ K.S.Dm := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.one_le_pow 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.one_le_rho
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.D₀_pos.le h1
    linarith [hN.low.2.1]
  have hRm : N * R ≤ K.S.Rm :=
    (hNR.trans hρ₀ρ).trans ((Nat.le_mul_of_pos_left _ (hN.nat_one_le_pow 200)).trans hN.low.1)
  have hmost : K.S.Most (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => FrameAt P (K.rows σ) ∧
      ∀ i, K.S.RepAt P Z (K.rows σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.er 90 + 2)
        (100 * K.π) := by
    have := (hMostTorsionFarFromZeros K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (hMostTorsionFarFromZeros K.S).mono this le_rfl fun P _ hP =>
      ⟨((hRow K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨hxfin, hxlab, hxD⟩, hxrep⟩ := hSum K.S Z (K.rows σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.er 90 + 2) (100 * K.π) _ hobj' hRm hDm hmost
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at hxrep
  have herr : ∑ i, ((a i : ℝ) * K.er 90 + 2 + K.S.tr) ≤ K.er 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.er 90 + 2 + K.S.tr) =
        (∑ i, (a i : ℝ)) * K.er 90 + N * (2 + K.S.tr) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← hNdef]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.er 90 ≤ K.er 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.geomScale_pos 90).le).trans_eq
        (hN.pow_mul_geomScale (by norm_num : 90 = 62 + 28))
    have hρ₀ : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.Q_ge]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ hρ₁)).trans hN.slim.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast hρ₀)
    have h6 := hN.slim.2.2.2
    have hQ16 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.pow_le_pow (by norm_num)
    have htr : 0 ≤ K.S.tr := Real.sqrt_nonneg _
    have hN3 : (N : ℝ) * (2 + K.S.tr) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul hNQR (by linarith [hN.tr_le_one]) (by positivity) (hN.pow_pos' 16).le
    have := hN.geomScale_pos 62
    linarith
  have hlost : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.lost ≤ K.μ := by
    have hμ := hN.mu_nonneg
    have hl0 := hN.lost.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right hNQR (div_nonneg hμ (hN.pow_pos' 20).le)).trans_eq
        (hN.pow_mul_div K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.mul_div_le hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.lost ≤ (K.Q : ℝ) ^ 16 * K.S.lost := mul_le_mul_of_nonneg_right hNQR hl0
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.mul_pow_le (by norm_num)
    have h5 := hN.lost.2.1
    have h6 : 100 * ((K.Q : ℝ) ^ 16 * K.S.lost) ≤ (K.Q : ℝ) ^ 20 * K.S.lost := by
      have := mul_le_mul_of_nonneg_right h4 hl0
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := hxrep
  refine ⟨x, ⟨hxfin, hxlab.mono hNR, hxD.trans (hDsum.trans hD₁)⟩,
    ⟨⟨hxfin, hxlab.mono (by rw [one_mul]; exact hNR.trans hρ₀ρ), ?_⟩, B, ?_, fun P hP hPB => ?_⟩,
    hxD.trans hDsum⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (hDsum.trans hD₁)).trans hD₁D₀
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right hlost (zero_le_one.trans A.one_le_dim))
  · obtain ⟨hfr, hd⟩ := hq P hP hPB
    refine ⟨hfr, fun E hE => (hd E ?_).trans herr⟩
    simpa using hE

end AbcNumberFields.DegreeFree.Layer.Bounded
