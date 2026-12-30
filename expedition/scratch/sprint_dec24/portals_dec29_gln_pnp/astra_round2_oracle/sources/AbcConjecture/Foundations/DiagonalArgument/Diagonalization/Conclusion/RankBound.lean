module

public import AbcConjecture.Foundations.DiagonalArgument.Rewriting

@[expose] public section

namespace AbcFoundations.Diagonal.CenterLineConclusion
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section

lemma nrm_sum_le_pow {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → WeightRing} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, nrm D (f i) ≤ 2 ^ b) : nrm D (∑ i, f i) ≤ 2 ^ (a + b) := by
  refine (nrm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans ?_)
  have : (card ι : ℝ) ≤ 2 ^ a := by exact_mod_cast ha
  rw [card_univ, nsmul_eq_mul, pow_add]
  gcongr

lemma nrm_prod_le_pow {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → WeightRing} (hb : ∀ i, nrm D (f i) ≤ 2 ^ b) :
    nrm D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  refine (nrm_prod_le _ _).trans ((prod_le_prod₀ (fun i _ => nrm_nonneg _ _) fun i _ => hb i).trans_eq ?_)
  rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma nrm_mul_le_pow {D a b : ℕ} {u v : WeightRing} (hu : nrm D u ≤ 2 ^ a) (hv : nrm D v ≤ 2 ^ b) :
    nrm D (u * v) ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact nrm_mul_le.trans (mul_le_mul hu hv (nrm_nonneg _ _) (by positivity))

lemma nrm_mul_sign {D a : ℕ} {u v : WeightRing} (hu : nrm D u ≤ 2 ^ a) (hv : IsSignOrZero v) : nrm D (u * v) ≤ 2 ^ a :=
  nrm_mul_le_pow (b := 0) hu (by simpa using hv.nrm_le)

lemma nrm_le_pow_mono {D a b : ℕ} {u : WeightRing} (hu : nrm D u ≤ 2 ^ a) (h : a ≤ b) : nrm D u ≤ 2 ^ b :=
  hu.trans (pow_le_pow_right₀ one_le_two h)

lemma nrm_sign_le_pow {D a : ℕ} {u : WeightRing} (hu : IsSignOrZero u) : nrm D u ≤ 2 ^ a :=
  hu.nrm_le.trans (one_le_pow₀ one_le_two)

def start (h : ℕ) : WeightRing := xp (Finsupp.single 0 (h : ℤ))

lemma variablesInRange_start (h : ℕ) : VariablesInRange 0 1 (start h) := epochs_xp fun j hj => by
  have := Finsupp.support_single_subset hj
  simp only [mem_singleton] at this
  omega

lemma start_nrm {D : ℕ} (hD : 0 < D) (h : ℕ) : nrm D (start h) ≤ 2 ^ (h / D + 1) := by
  have e : len (Finsupp.single 0 (h : ℤ)) = h := by
    rw [len, Finsupp.sum_single_index rfl, Int.natAbs_natCast]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [start, norm_monomial₂, e, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ hD').2 ?_)
  exact_mod_cast (mul_comm D _ ▸ Nat.lt_mul_div_succ h hD).le

section line
variable {Γ Sg O T Xl Xr : Type} [Fintype Γ] [Fintype Sg] {B : ℕ} (e : Fin B → (Sg ≃ O × T))
  {Ll : Γ → Xl → Sg → WeightRing} {Lr : Γ → Xr → Sg → WeightRing} {Ce : Fin B → Γ × O × O → T → T → WeightRing}

lemma mul_line (w : WeightRing) (xl : Xl) (xr : Xr) :
    w * line e Ll Lr Ce xl xr = line e (fun γ x s => w * Ll γ x s) Lr Ce xl xr := by
  simp only [line, mul_sum, mul_assoc]

lemma variablesInRange_line {i : ℕ} (e1 : ∀ γ x s, VariablesInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VariablesInRange 0 i (Lr γ x s))
    (e3 : ∀ j z a b, VariablesInRange 0 i (Ce j z a b)) (xl : Xl) (xr : Xr) : VariablesInRange 0 i (line e Ll Lr Ce xl xr) :=
  VariablesInRange.sum fun _ _ => VariablesInRange.sum fun _ _ => ((e1 _ _ _).mul (e2 _ _ _)).mul (VariablesInRange.prod fun _ _ => e3 _ _ _ _)

lemma line_nrm {D m g : ℕ} (n1 : ∀ γ x s, nrm D (Ll γ x s) ≤ 2 ^ m) (n2 : ∀ γ x s, nrm D (Lr γ x s) ≤ 2 ^ m)
    (n3 : ∀ j z a b, nrm D (Ce j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card Sg ≤ 2 ^ g) (xl : Xl) (xr : Xr) :
    nrm D (line e Ll Lr Ce xl xr) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have hs : card (Fin (B + 1) → Sg) ≤ 2 ^ (g * (B + 1)) := by
    rw [pow_mul]
    simpa using Nat.pow_le_pow_left hS (B + 1)
  refine nrm_le_pow_mono (nrm_sum_le_pow hΓ fun γ => nrm_sum_le_pow hs fun sg =>
    nrm_mul_le_pow (nrm_mul_le_pow (n1 ..) (n2 ..)) (nrm_prod_le_pow fun c => n3 ..)) (le_of_eq ?_)
  rw [Fintype.card_fin]
  ring
end line

section rw
variable {Fr : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma rw_comp {Φ Φ' : Z → T → T → WeightRing} (H : RewritesAtCenter Fr h i k c Φ Φ') (r : Z' → Z) :
    RewritesAtCenter Fr h i k c (fun z => Φ (r z)) fun z => Φ' (r z) :=
  ((RewritesAtCenter.under (m := 0) (A := Unit) (T' := Unit) H (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => IsSignOrZero.one.ep) fun _ _ _ => by simp).faces (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma rw_faces {f f' : Z → WeightRing} (H : RewritesAtCenter Fr h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    RewritesAtCenter Fr h i k c (fun z (a b : T) => f z * ind (a = b)) fun z a b => f' z * ind (a = b) :=
  ((RewritesAtCenter.under (m := 0) (A := Unit) (T' := T) H (fun _ a b _ => ind (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (IsSignOrZero.ind _).ep) fun _ _ _ => by simpa using nrm_ind_le _).faces
    (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma rank_add_le {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rho_mono (Fr : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : Fr.ρ h i ≤ Fr.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

lemma half_id_near {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, Cong (2 * k₀ / 2 ^ s) (ind (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : Near s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, Cong (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : Near s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, Cong (2 * r / 2 ^ s) (ind (x = y) / 2) (A x y) := by
  obtain ⟨D₁, r₁, a₁, c₁⟩ := h₁
  obtain ⟨D₂, r₂, a₂, c₂⟩ := h₃
  have hr' : (k₀ : ℚ) + k₁ + 1 + k₂ ≤ r := by exact_mod_cast hr
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast rank_add_le D₁ D₂
    linarith
  · have h2 : (r : ℚ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (k₁ : ℚ) + k₂ ≤ 2 ^ r := by linarith [(Nat.cast_nonneg k₀ : (0 : ℚ) ≤ k₀)]
    calc |D₁ x y + D₂ x y| ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) :=
          (abs_add_le _ _).trans (add_le_add (a₁ x y) (a₂ x y))
      _ = (k₁ + k₂) * 2 ^ (h + 1) := by ring
      _ ≤ 2 ^ r * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by ring
  · have c := ((((h₀ x y).trans (c₁ x y)).trans ((h₂ x y).add_right _)).trans
      ((c₂ x y).add_right _)).add_right (-A₄ x y)
    have e : (2 * k₀ / 2 ^ s + 2 * k₁ / 2 ^ s + 1 / 2 ^ s + 2 * k₂ / 2 ^ s : ℚ) ≤ 2 * r / 2 ^ s := by
      rw [← add_div, ← add_div, ← add_div]
      gcongr
      linarith
    convert c.mono e using 1
    · ring
    · rw [Matrix.add_apply]; ring

lemma not_half_id {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, Cong (2 * r / 2 ^ s) (ind (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (gain : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have acc' : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
  have h1 := rank_of_odd A ha fun x y => (hc x y).mono (by
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have : (0 : ℚ) ≤ r * 2 ^ n := by positivity
    linarith)
  rw [hX, Nat.log_pow one_lt_two] at h1
  rw [hX, le_div_iff₀ (by positivity)] at hA
  have h2 : A.rank * 2 ^ Δ ≤ R * 2 ^ n := by exact_mod_cast hA
  have h3 : 2 ^ n * 2 ^ Δ ≤ 2 ^ n * (R * (h + r + n + 9)) :=
    calc 2 ^ n * 2 ^ Δ ≤ A.rank * (h + 1 + r + n + 8) * 2 ^ Δ := Nat.mul_le_mul_right _ h1
      _ = A.rank * 2 ^ Δ * (h + r + n + 9) := by ring
      _ ≤ R * 2 ^ n * (h + r + n + 9) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
  exact gain.not_ge (Nat.le_of_mul_le_mul_left h3 (by positivity))

end
end AbcFoundations.Diagonal.CenterLineConclusion
