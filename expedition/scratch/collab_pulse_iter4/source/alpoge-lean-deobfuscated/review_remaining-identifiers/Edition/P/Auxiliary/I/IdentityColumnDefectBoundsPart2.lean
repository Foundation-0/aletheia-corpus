/- Reading edition
Defines a defect measuring how appending identity columns changes a matrix rank, proves it
is supermultiplicative under Kronecker products, and bounds it by rescaled ranks using
plain ultralimit data.
-/

module

public import P.Auxiliary.L.LimitFormScaleInterpolationPart2
public import P.Auxiliary.U.UltrafilterLimitRankRelationsPart2
public import P.Auxiliary.O.OrderedRankRealizationExistsPart2
import P.Auxiliary.R.RelativeHeightSpanIdentitiesPart2
import P.Auxiliary.U.UltralimitPlainLimitDataPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

def identityColumnDefect {C : Type} (r : TaggedMatrixRank C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open HeightBounds9 in
theorem defect_mul_le_kronecker {C C' : Type} {r : TaggedMatrixRank C Unit} {r' : TaggedMatrixRank C' Unit} {r₂ : TaggedMatrixRank (C × C') Unit}
    {c₀ : C} {cBasePrime : C'}
    (h₀ : r.one2 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.one2 ⟨(), 0⟩ ⟨cBasePrime, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ']
    [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    identityColumnDefect r c₀ a v * identityColumnDefect r' cBasePrime a' v' ≤
      identityColumnDefect r₂ (c₀, cBasePrime) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨Z⟩ := r₂.nonempty_associated_structure
  have hK : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (b : κ → Tag C) w (b' : κ' → Tag C') w',
      relHeight Z.M.toMeasuredSystem (SubmoduleModel.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) (kroneckerIdentity Z ⟨(), 0⟩ b w b' w') =
        (r.N (fun _ => ⟨(), 0⟩) b w : ℝ) * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ κ' _ _ b w b' w'
    rw [kroneckerIdentity, relHeight_columnSpan]
    exact_mod_cast mul b w b' w'
  have hL : ∀ {κ' : Type} [Fintype κ'] (b' : κ' → Tag C') (w' : Matrix ρ' κ' ℚ),
      relHeight Z.M.toMeasuredSystem (SubmoduleModel.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩))
        (kroneckerIdentity Z ⟨(), 0⟩ a v b' w' ⊓
          kroneckerIdentity Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w') =
        identityColumnDefect r c₀ a v * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ' _ b' w'
    have hT : Z.M.rel (kroneckerIdentity Z ⟨(), 0⟩ a v b' w' ⊔
        kroneckerIdentity Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w')
        (SubmoduleModel.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) ≠ ∞ := by
      rw [kronecker_sup_left]; exact rel_columnSpan_ne_top _ _ _ _
    rw [relHeight_inf_modular hT (pow_le_kronecker _ _ _ _ _ _) (pow_le_kronecker _ _ _ _ _ _) le_sup_left
      le_sup_right, kronecker_sup_left, hK, hK, hK, norm_const_one_eq_card_mul r, h₀, identityColumnDefect]
    ring
  have hd : kroneckerIdentity Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨cBasePrime, 0⟩)
      (1 : Matrix ρ' ρ' ℚ) =
      columnSpanWithBase Z ⟨(), 0⟩ (fun _ : ρ × ρ' => ⟨(c₀, cBasePrime), 0⟩)
        (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp [kroneckerIdentity, Tag.mul, Matrix.one_kronecker_one]
  have hKIdentity := hK (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨cBasePrime, 0⟩)
    (1 : Matrix ρ' ρ' ℚ)
  rw [hd, relHeight_columnSpan, norm_const_one_eq_card_mul r, norm_const_one_eq_card_mul r', h₀, h₀'] at hKIdentity
  have h4 := relHeight_four_point (M := Z.M.toMeasuredSystem) (pow_le_kronecker Z ⟨(), 0⟩ a v a' v')
    (pow_le_kronecker Z ⟨(), 0⟩ a v (fun _ : ρ' => ⟨cBasePrime, 0⟩) (1 : Matrix ρ' ρ' ℚ))
    (pow_le_kronecker Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) a' v')
    (pow_le_kronecker Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨cBasePrime, 0⟩) 1)
    (by rw [kronecker_sup_right, kronecker_sup_right, kronecker_sup_left]; exact rel_columnSpan_ne_top _ _ _ _)
  rw [hL, hL, kronecker_sup_right, kronecker_sup_right, hL, hd, kroneckerIdentity, relHeight_columnSpan_inf, hKIdentity, norm_const_one_eq_card_mul r', h₀'] at h4
  simp only [identityColumnDefect, Fintype.card_prod, Nat.cast_mul] at h4 ⊢
  linarith

section powers
variable {F : Flat} (hF : F.PositivelyHomogeneous) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem defect_pow_le_scaled_value_pow (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, Compatibility (𝒜 σ)}
    {c₀ : C} {r : TaggedMatrixRank C Unit}, HeightBounds9.Setup2 F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * identityColumnDefect r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa [identityColumnDefect] using W.norm_height_scale_lower hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, hmul⟩ := W.exists_quotient_lift hF
    have hα := defect_mul_le_kronecker W.one_eq_exp W.one_eq_exp hmul a v a v
    have h := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    rw [pow_succ', pow_mul, pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; exact hα) _)
      h0.le).trans (h.trans_eq ?_)
    rw [sq, ← NNReal.coe_mul, ← hmul]
    congr 3
    ext i <;> simp [Tag.mul, mul_add]

private theorem defect_le_scaled_value {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, Compatibility (𝒜 σ)} {c₀ : C}
    {r : TaggedMatrixRank C Unit} (W : HeightBounds9.Setup2 F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    identityColumnDefect r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  by_contra! hlt
  have hα := (NNReal.coe_nonneg _).trans_lt hlt
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (NNReal.coe_nonneg _) hα.le) ((div_lt_one hα).2 hlt)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).eventually
    (gt_mem_nhds h0)).exists
  simp only [Function.comp_apply, div_pow] at hk
  rw [div_lt_iff₀ (pow_pos hα _)] at hk
  linarith [defect_pow_le_scaled_value_pow hF h0 h1 k W a v]
end powers

theorem defect_bound_of_pairing_limit {F : Flat} (hF : F.PositivelyHomogeneous) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, Compatibility (𝒜 σ)}
    (hu : BoundedSupport (𝒱 : Filter S) u)
    (hb : BoundedPairing F (𝒱 : Filter S) u fun (_ : Unit) σ => Compatibility.basis2 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).IsBasis2) {r : TaggedMatrixRank C Unit}
    (hr : ConvergesToForm F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) 1 (scaledSeq u)
      (fun _ z => Compatibility.basis2 (𝒜 z.2)) r) (hc : ∀ c, r.ColumnDominatedBy c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : HeightBounds9.Setup2 F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  have hle := HeightBounds9.norm_fromCols_height_bound r ⟨(), 0⟩ hc a v h0
  have key (l : ℝ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) :=
    defect_le_scaled_value hF hl.1 hl.2 W (fun i => (⟨a i, c⟩ : Tag C)) v
  have hN := W.norm_shift_height hF (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
  generalize (r.N (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) (fun i => (⟨a i, 0⟩ : Tag C)) v : ℝ) = hPos13
    at hN hle ⊢
  simp only [identityColumnDefect, hN] at key
  rw [hN, HeightBounds9.norm_const_one_eq_card_mul, W.one_eq_exp, mul_one] at hle
  have hlim : Tendsto (fun l : ℝ => Real.exp (l * c) * hPos13) (𝓝[>] 0) (𝓝 hPos13) := by
    simpa using ((by fun_prop : Continuous fun l : ℝ => Real.exp (l * c) * hPos13).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) key)
  linarith

end AuxiliaryTheory.PlanarValuation
