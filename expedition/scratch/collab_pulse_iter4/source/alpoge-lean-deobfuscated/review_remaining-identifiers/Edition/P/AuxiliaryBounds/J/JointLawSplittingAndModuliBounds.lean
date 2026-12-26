/- Reading edition
Builds the joint coordinate law of the model, proves coordinate projections surjective so
nondegeneracy persists, bounds block cardinalities and modulus powers, and reindexes error
families around one excluded index.
-/

module
public import P.AuxiliaryBounds.L.LevelDataCopySumsAndScales
public import P.ZeroEstimates.L.LevelDataIndependenceAndModApprox

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates
namespace Splitting3
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates LevelData

variable (L : LevelData)
theorem prob_le_of_imp {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem neZero_base_pow (e : ℕ) : NeZero ((L.q₀ : ℕ) ^ e) := ⟨pow_ne_zero _ L.q₀.2.ne_zero⟩

theorem loc_of_nondegenerate {m : ℕ} [NeZero m] {Y : SampleDomain → ZMod m} (h : Uniform2 Y) : Loc (lift2 Y) :=
  h.1.comp fun z => (z.val : ℤ)

theorem determinedBy_reduce {Γ : Type} {m : ℕ} {V : SampleDomain → ℤ} {Z : SampleDomain → Γ} (h : determinedBy V Z) : determinedBy (project2 m V) Z :=
  fun ω ω' e => by simp only [project2, h ω ω' e]

theorem nondegenerate_of_modulus_eq {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : SampleDomain → ℤ} (hV : Uniform2 (project2 m V)) :
    Uniform2 (project2 m' V) := by
  subst h
  exact hV

theorem integerLift_of_modulus_eq {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : SampleDomain → ℤ} (hV : lift2 (project2 m V) = V) :
    lift2 (project2 m' V) = V := by
  subst h
  exact hV

abbrev toGridPoint : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

def jointCoords (ω : SampleDomain) : (toGridPoint L) := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.modulus5 j ω, L.baseCondition3 j ω))

abbrev LowBlock (k : ℕ) : Type :=
  (a : {i : Fin L.n // (i : ℕ) < k}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))

abbrev HighBlock (k : ℕ) : Type :=
  ((a : {i : Fin L.n // k < (i : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁)

def low (k : ℕ) (ω : SampleDomain) : (LowBlock L) k := fun a => L.X a.1 ω

def high (k : ℕ) (ω : SampleDomain) : (HighBlock L) k := (fun a => L.X a.1 ω, L.Z ω, L.R ω)

def proj (k : ℕ) (hk : k < L.n) : (toGridPoint L) →+ ZMod (L.stepModulus k) × (LowBlock L) k × (HighBlock L) k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem proj_surjective (k : ℕ) (hk : k < L.n) : Function.Surjective ((proj L) k hk) := by
  rintro ⟨x, prefixBlock, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin L.n => if h : (i : ℕ) < k then prefixBlock ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have hNonzero : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne hNonzero, a.2]
  · funext a
    have hNonzero : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne hNonzero, h2, a.2]

theorem nondegenerate_coord_low_high (k : ℕ) (hk : k < L.n) :
    Uniform2 (fun ω => (L.X k ω, (low L) k ω, (high L) k ω)) :=
  L.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_surjective_add_hom ((proj L) k hk) ((proj_surjective L) k hk))

theorem nondegenerate_coord6 {a : ℕ} (ha : a < L.n) : Uniform2 (L.X a) := by
  let f : (toGridPoint L) →+ ZMod (L.stepModulus a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine L.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_surjective_add_hom f fun x => ⟨(Function.update (0 : (k : Fin L.n) →
    ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem nondegenerate_remainder : Uniform2 L.R := by
  let f : (toGridPoint L) →+ ZMod ((L.q₀ : ℕ) ^ L.b₁) :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact L.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_surjective_add_hom f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem base_pow_le_exp_T {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Lp : ℕ} {t : TowerConstants2 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AdmissibleScale c sc g t G₀ e₀ ε₀) {e : ℕ} (he : e ≤ (L.n + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁)) :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hq : (0 : ℝ) < (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.pos
  have hLogQZeroNonneg : 0 ≤ Real.log (L.q₀ : ℕ) := Real.log_nonneg (by exact_mod_cast L.q₀.2.one_lt.le)
  have h1 : (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) = Real.exp (e * Real.log (L.q₀ : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
    push_cast
    rfl
  rw [h1, Real.exp_le_exp]
  have hELe : (e : ℝ) ≤ ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) := by exact_mod_cast he
  nlinarith [hF.size_le]

theorem card_lowBlock_le (k : ℕ) :
    Fintype.card ((LowBlock L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n) := by
  rw [Fintype.card_pi, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  calc ∏ a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // (i : ℕ) < k} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

theorem card_highBlock_le (k : ℕ) :
    Fintype.card ((HighBlock L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n + L.b₀ + L.b₁) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, pow_add, pow_add, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  rw [mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  calc ∏ a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // k < (i : ℕ)} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

def stepIndex (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : Fin (L.n + 1) :=
  ⟨Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β, by
    rcases β with a | b
    · have := a.2; simp only [Sum.elim_inl]; omega
    · have := b.2; simp only [Sum.elim_inr]; omega⟩

theorem skipIndex_ne (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : (((stepIndex L) k hk β : Fin (L.n + 1)) : ℕ) ≠ k := by
  rcases β with a | b
  · have := a.2; simp only [stepIndex, Sum.elim_inl]; omega
  · simp only [stepIndex, Sum.elim_inr]; omega

theorem skipIndex_injective2 (k : ℕ) (hk : k < L.n) : Function.Injective ((stepIndex L) k hk) := by
  intro β β' h
  have h' := congrArg Fin.val h
  rcases β with a | b <;> rcases β' with a' | b' <;> simp only [stepIndex, Sum.elim_inl, Sum.elim_inr] at h'
  · exact congrArg Sum.inl (Fin.ext h')
  · have := a.2; omega
  · have := a'.2; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem exists_error_family_skipping (k : ℕ) (hk : k < L.n) {Q : Fin k ⊕ Fin (L.n - k) → ℕ} [∀ β, NeZero (Q β)]
    (U : ∀ β, SampleDomain → ZMod (Q β)) (hyb : ℕ → SampleDomain → ℤ) (hU : ∀ β, lift2 (U β) = hyb (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β))
    (m : ℕ) [NeZero m] (E : SampleDomain → Fin (L.n + 1) → ZMod m) (hE : Uniform2 E) {r : ℝ}
    (hpr : prob (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ project2 m (hyb j) ω) ≤ r) :
    ∃ E' : Fin k ⊕ Fin (L.n - k) → SampleDomain → ZMod m, Uniform2 (fun ω β => E' β ω) ∧
      ∀ β, prob (fun ω => E' β ω ≠ project2 _ (lift2 (U β)) ω) ≤ r := by
  refine ⟨fun β ω => E ω ((stepIndex L) k hk β), ?_, fun β => ?_⟩
  · let f : (Fin (L.n + 1) → ZMod m) →+ (Fin k ⊕ Fin (L.n - k) → ZMod m) :=
      { toFun := fun t => t ∘ (stepIndex L) k hk, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact hE.comp (uniform_fibers_surjective_add_hom f ((skipIndex_injective2 L) k hk).surjective_comp_right)
  · refine le_trans (prob_le_of_imp fun ω h => ⟨(stepIndex L) k hk β, (skipIndex_ne L) k hk β, ?_⟩) hpr
    rw [hU β] at h
    exact h

def splitModuli (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.stepModulus a) (fun b => L.M (k + 1 + b))

def splitValues (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → SampleDomain → ZMod ((splitModuli L) k β)
  | .inl a => L.X a
  | .inr b => project2 _ (L.largeRecursionAtLevel (k + 1 + b))

theorem neZero_splitModuli (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((splitModuli L) k β) := by
  rcases β with a | b
  · exact (neZero_base_pow L) _
  · exact (neZero_base_pow L) _

theorem integerLift_splitValues (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    lift2 ((splitValues L) k β) = L.largeCoordinates k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have e : L.largeCoordinates k (k + 1 + b) = L.largeRecursionAtLevel (k + 1 + b) := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    simp only [splitValues, Sum.elim_inr, e]
    exact L.integerLift_reduce_level (by omega)

def cutModuli (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.stepModulus a) (fun b => if k + 1 + b < L.n then L.stepModulus (k + 1 + b) else (L.q₀ : ℕ) ^ L.b₁)

def cutValues (c : ℤ) (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → SampleDomain → ZMod ((cutModuli L) k β)
  | .inl a => L.X a
  | .inr b => project2 _ (L.smallCoordinates c k (k + 1 + b))

theorem neZero_cutModuli (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((cutModuli L) k β) := by
  rcases β with a | b
  · exact (neZero_base_pow L) _
  · simp only [cutModuli, Sum.elim_inr]
    split_ifs
    · exact (neZero_base_pow L) _
    · exact (neZero_base_pow L) _

theorem reduce_integerLift_remainder : project2 ((L.q₀ : ℕ) ^ L.b₁) (lift2 L.R) = L.R := by
  funext ω
  simp [project2, lift2]

theorem integerLift_cutValues {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    lift2 ((cutValues L) c k β) = L.smallCoordinates c k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have := (neZero_cutModuli L) k (.inr b)
    simp only [cutValues, Sum.elim_inr]
    by_cases h : k + 1 + b < L.n
    · have e : L.smallCoordinates c k (k + 1 + (b : ℕ)) = L.small (L.scaledTop c) (k + 1 + b) := by
        simp only [smallCoordinates]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rw [e]
      exact integerLift_of_modulus_eq (by simp [cutModuli, h]) (L.integerLift_reduce_small hc h)
    · have e : L.smallCoordinates c k (k + 1 + (b : ℕ)) = lift2 L.R := by
        simp only [smallCoordinates]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rw [e]
      refine integerLift_of_modulus_eq (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [cutModuli, h]) ?_
      rw [(reduce_integerLift_remainder L)]


theorem smallCoords_eq_small (c : ℤ) {k j : ℕ} (h1 : k < j) (h2 : j < L.n) :
    L.smallCoordinates c k j = L.small (L.scaledTop c) j := by
  simp only [smallCoordinates]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem smallCoords_top_eq (c : ℤ) {k : ℕ} (hk : k < L.n) : L.smallCoordinates c k L.n = lift2 L.R := by
  unfold smallCoordinates
  simp [show ¬ (L.n < k) by omega]

theorem pow_mul_scale_le_pow {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Lp : ℕ} {t : TowerConstants2 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AdmissibleScale c sc g t G₀ e₀ ε₀) {e e' : ℕ} (h : e + L.b ≤ e') :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e' : ℕ) : ℝ) := by
  calc (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * (L.u : ℝ) :=
        mul_le_mul_of_nonneg_left hF.hPowerLower5 (by positivity)
    _ = (((L.q₀ : ℕ) ^ (e + L.b) : ℕ) : ℝ) := by simp [u, pow_add]
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right L.q₀.2.pos h

theorem pow_bounds_of_exponent_range {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Lp : ℕ} {t : TowerConstants2 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AdmissibleScale c sc g t G₀ e₀ ε₀) {e : ℕ} (h1 : L.b₁ ≤ e) (h2 : e ≤ 2 * L.b * L.n + L.b + L.b₀) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ∧
      (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  refine ⟨hF.hScaleLeModulusPow.trans ?_, (base_pow_le_exp_T L) hF (by nlinarith)⟩
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast L.q₀.2.one_lt.le) h1

theorem error_terms_le_quarter_tau {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Lp : ℕ} {t : TowerConstants2 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AdmissibleScale c sc g t G₀ e₀ ε₀) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ + 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) /
      ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 4 := by
  have hOneLeQZero : (1 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.one_lt.le
  have hqb : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
    simp only [B₀]
    push_cast
    exact pow_le_pow_right₀ hOneLeQZero (by have := L.hb0Large; omega)
  have hx : 0 ≤ ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have h := hF.hPrimeLift2 P hP
  have hu := hF.hScaleLe23
  rw [mul_div_assoc] at h hu
  have hn : (0 : ℝ) ≤ L.n := by positivity
  have h1 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / L.B₀ ≤
      2 * ((L.n : ℝ) + 1) * (((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hqb hB
  simp only [Nat.cast_pow] at h1 hu ⊢
  rw [mul_div_assoc 2 (((P : ℕ) : ℝ) ^ sc.n)]
  nlinarith [mul_nonneg hn hx]

end Splitting3
end ZeroEstimates
