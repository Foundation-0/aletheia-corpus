import AbcConjecture.NumberFields.AllDegrees.ScalarExtension
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations Module

namespace StablePart
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : FiniteLengthSystem.{0} ℚ)

def RegularPower (_b : Basis n ℚ 𝔽) (M : FiniteLengthSystem.{0} ℚ) : Type := n → M.W

instance : AddCommGroup (RegularPower b M) := inferInstanceAs (AddCommGroup (n → M.W))
instance : Module ℚ (RegularPower b M) := inferInstanceAs (Module ℚ (n → M.W))

def regularEnd : 𝔽 →+* Module.End ℚ (RegularPower b M) where
  toFun a := act M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, act_one_eq]; rfl
  map_mul' a c := by rw [map_mul, act_mul_eq]; rfl
  map_zero' := by rw [map_zero, act_zero_eq]; rfl
  map_add' a c := by rw [map_add, act_add_eq]; rfl

instance : Module 𝔽 (RegularPower b M) := Module.compHom _ (regularEnd b M)

theorem smul_def (a : 𝔽) (w : RegularPower b M) :
    a • w = (act M.W (Algebra.leftMulMatrix b a) w : n → M.W) := rfl

instance : IsScalarTower ℚ 𝔽 (RegularPower b M) :=
  ⟨fun q a w => by
    change (act M.W (Algebra.leftMulMatrix b (q • a))) w = q • (act M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, act_smul_eq]
    rfl⟩

variable {ι κ : Type}

def flatten (y : ι → RegularPower b M) : ι × n → M.W := fun p => y p.1 p.2

def unflatten (x : ι × n → M.W) : ι → RegularPower b M := fun i k => x (i, k)

def unflattenLinear (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → RegularPower b M) where
  toFun := unflatten b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flatSub (A : Submodule 𝔽 (ι → RegularPower b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (unflattenLinear b M ι)

theorem mem_flatSub {A : Submodule 𝔽 (ι → RegularPower b M)} {x : ι × n → M.W} :
    x ∈ flatSub b M A ↔ unflatten b M x ∈ A := Iff.rfl

theorem flatten_act [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → RegularPower b M) :
    flatten b M (act (RegularPower b M) t y) = act M.W (regular b t) (flatten b M y) := by
  funext p
  calc flatten b M (act (RegularPower b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : RegularPower b M) := rfl
    _ = ∑ i, ∑ l, regular b t p (i, l) • flatten b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2) (fun i => (t p.1 i • y i : RegularPower b M))
        Finset.univ).trans rfl
    _ = act M.W (regular b t) (flatten b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => regular b t p q • flatten b M y q).symm.trans rfl

theorem flatSub_le_iff {A B : Submodule 𝔽 (ι → RegularPower b M)} : flatSub b M A ≤ flatSub b M B ↔ A ≤ B :=
  ⟨fun h y hy => @h (flatten b M y) hy, fun h _ hx => h hx⟩

theorem flatSub_bot : flatSub b M (⊥ : Submodule 𝔽 (ι → RegularPower b M)) = ⊥ := by
  ext x
  rw [mem_flatSub, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl

theorem flatSub_top : flatSub b M (⊤ : Submodule 𝔽 (ι → RegularPower b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top

theorem flatSub_inf (A B : Submodule 𝔽 (ι → RegularPower b M)) :
    flatSub b M (A ⊓ B) = flatSub b M A ⊓ flatSub b M B := by
  ext x
  exact Iff.rfl

theorem flatSub_sup (A B : Submodule 𝔽 (ι → RegularPower b M)) :
    flatSub b M (A ⊔ B) = flatSub b M A ⊔ flatSub b M B := by
  ext x
  rw [mem_flatSub, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨flatten b M y, hy, flatten b M z, hz, congrArg (flatten b M) e⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨unflatten b M u, hu, unflatten b M v, hv, rfl⟩

theorem flatSub_map [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) (A : Submodule 𝔽 (ι → RegularPower b M)) :
    flatSub b M (A.map (act (RegularPower b M) t)) = (flatSub b M A).map (act M.W (regular b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨flatten b M y, hy, ?_⟩
    rw [← flatten_act, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨unflatten b M z, hz, congrArg (unflatten b M) (flatten_act b M t (unflatten b M z))⟩

theorem flatSub_comap [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) (B : Submodule 𝔽 (κ → RegularPower b M)) :
    flatSub b M (B.comap (act (RegularPower b M) t)) = (flatSub b M B).comap (act M.W (regular b t)) := by
  ext x
  have e := congrArg (unflatten b M) (flatten_act b M t (unflatten b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)

def liftSub [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (act M.W (regular b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → RegularPower b M) where
  carrier := {y | flatten b M y ∈ S}
  add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← flatten_act, act_smul, act_one] at h
    exact h

theorem flatSub_liftSub [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (act M.W (regular b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) : flatSub b M (liftSub b M S hS) = S := by
  ext x
  exact Iff.rfl

theorem isPP_regularPower : IsPositivePrimitiveSystem 𝔽 (RegularPower b M) fun ι => {A | flatSub b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change flatSub b M ⊥ ∈ M.D (ι × n)
    rw [flatSub_bot]
    exact M.bot_mem _
  inf_mem hA hB := by
    change flatSub b M _ ∈ M.D _
    rw [flatSub_inf]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change flatSub b M _ ∈ M.D _
    rw [flatSub_sup]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change flatSub b M _ ∈ M.D _
    rw [flatSub_map]
    exact M.map_mem _ hA
  comap_mem t _ hB := by
    change flatSub b M _ ∈ M.D _
    rw [flatSub_comap]
    exact M.comap_mem _ hB

def stablePartSystem : PP.{0} 𝔽 := PP.of (RegularPower b M) (fun ι => {A | flatSub b M A ∈ M.D (ι × n)}) (isPP_regularPower b M)

def flatMember (A : (stablePartSystem b M).Sub ι) : M.Sub (ι × n) := ⟨flatSub b M A.1, A.2⟩

variable [Fintype ι] [Fintype κ]

theorem flatMember_le_iff {A B : (stablePartSystem b M).Sub ι} : flatMember b M A ≤ flatMember b M B ↔ A ≤ B :=
  flatSub_le_iff b M

theorem flatMember_mono : Monotone (flatMember b M (ι := ι)) := fun _ _ h => (flatMember_le_iff b M).2 h

theorem flatMember_sup (A B : (stablePartSystem b M).Sub ι) :
    flatMember b M (A ⊔ B) = flatMember b M A ⊔ flatMember b M B := Subtype.ext (flatSub_sup b M A.1 B.1)

theorem flatMember_inf (A B : (stablePartSystem b M).Sub ι) :
    flatMember b M (A ⊓ B) = flatMember b M A ⊓ flatMember b M B := Subtype.ext (flatSub_inf b M A.1 B.1)

theorem flatMember_bot : flatMember b M (⊥ : (stablePartSystem b M).Sub ι) = ⊥ := Subtype.ext (flatSub_bot b M)

theorem flatMember_top : flatMember b M (⊤ : (stablePartSystem b M).Sub ι) = ⊤ := Subtype.ext (flatSub_top b M)

theorem flatMember_map (t : Matrix κ ι 𝔽) (A : (stablePartSystem b M).Sub ι) :
    flatMember b M (A.map t) = (flatMember b M A).map (regular b t) := Subtype.ext (flatSub_map b M t A.1)

theorem flatMember_comap (t : Matrix κ ι 𝔽) (B : (stablePartSystem b M).Sub κ) :
    flatMember b M (B.comap t) = (flatMember b M B).comap (regular b t) := Subtype.ext (flatSub_comap b M t B.1)

theorem flatSub_stable [DecidableEq ι] (A : Submodule 𝔽 (ι → RegularPower b M)) (a : 𝔽) :
    (flatSub b M A).map (act M.W (regular b (a • (1 : Matrix ι ι 𝔽)))) ≤ flatSub b M A := by
  rw [← flatSub_map]
  refine (flatSub_le_iff b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [act_smul, act_one]
  exact A.smul_mem a hy

theorem flatMember_stable [DecidableEq ι] (A : (stablePartSystem b M).Sub ι) (a : 𝔽) :
    (flatMember b M A).map (regular b (a • (1 : Matrix ι ι 𝔽))) ≤ flatMember b M A :=
  flatSub_stable b M A.1 a

theorem exists_flatMember [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (regular b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', flatMember b M S' = S :=
  ⟨⟨liftSub b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (flatSub_liftSub b M S.1 hS)) S.2⟩,
    Subtype.ext (flatSub_liftSub b M S.1 hS)⟩

theorem map_le_of_tendsto {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.rel_triangle _ (A k) B).trans ?_))
  rw [add_comm, ← M.toPreLen.rel_sup_left (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toPreLen.rel_anti_right B fun x hx => hA k ⟨x, hx, rfl⟩)

theorem exists_flatMember_of_tendsto {A : ℕ → (stablePartSystem b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (flatMember b M (A k)) B + M.rel B (flatMember b M (A k))) atTop (𝓝 0)) :
    ∃ B', flatMember b M B' = B := by
  classical
  exact exists_flatMember b M B fun a => map_le_of_tendsto M (fun k => flatMember_stable b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
theorem card_inv_ne_zero : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

include b in
omit [DecidableEq n] in
theorem card_inv_ne_top : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)

variable (n) in
omit [DecidableEq n] in
theorem iSup_ne_top {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) : (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (card_inv_ne_zero n)])

def stableRel (A B : (stablePartSystem b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (flatMember b M A) (flatMember b M B)

omit [Fintype ι] [Fintype κ] in
theorem isPreLen : IsPreLen (stablePartSystem b M) fun A B => stableRel b M A B where
  rel_of_le h := by rw [stableRel, M.rel_of_le ((flatMember_le_iff b M).2 h), mul_zero]
  rel_inf A B := by rw [stableRel, stableRel, flatMember_inf, M.rel_inf]
  rel_add h h' := by
    rw [stableRel, stableRel, stableRel, M.rel_add ((flatMember_le_iff b M).2 h) ((flatMember_le_iff b M).2 h'),
      mul_add]
  rel_map t A B := by rw [stableRel, stableRel, flatMember_sup, flatMember_map, flatMember_comap, M.rel_map]

def stablePreLen : PreLen.{0} 𝔽 := PreLen.of (stablePartSystem b M) (fun A B => stableRel b M A B) (isPreLen b M)

omit [Fintype ι] [Fintype κ] in
theorem isFLen : IsFLen (stablePreLen b M) where
  strict h := (flatMember_le_iff b M).1 (M.strict ((mul_eq_zero.1 h).resolve_left (card_inv_ne_zero n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => flatMember b M (A k)) ((flatMember_mono b M).comp mono)
          (iSup_ne_top n (f := fun k => M.rel (flatMember b M (A k)) (flatMember b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := exists_flatMember_of_tendsto b M (A := A) (B := B) (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (card_inv_ne_top b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => flatMember b M (A k))
          ((flatMember_mono b M).comp_antitone anti)
          (iSup_ne_top n (f := fun k => M.rel (flatMember b M (A 0)) (flatMember b M (A k))) fin)
        obtain ⟨B', rfl⟩ := exists_flatMember_of_tendsto b M (A := A) (B := B) (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (card_inv_ne_top b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (card_inv_ne_top b) (FiniteLengthSystem.rel_ne_top _ _)

def stableSystem : FiniteLengthSystem.{0} 𝔽 := FiniteLengthSystem.of (stablePreLen b M) (isFLen b M)

omit [Fintype κ] in
theorem length_flatMember (S : (stableSystem b M).Sub ι) :
    FiniteLengthSystem.lg (flatMember b M S) = Fintype.card n * FiniteLengthSystem.lg S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (flatMember b M S) (flatMember b M ⊥)).toReal
  rw [flatMember_bot, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl

def isStablePart : IsStablePart b M (stableSystem b M) where
  e _ _ :=
    { toFun := flatMember b M
      map_sup' := flatMember_sup b M
      map_inf' := flatMember_inf b M
      map_top' := flatMember_top b M
      map_bot' := flatMember_bot b M }
  lg S := length_flatMember b M S
  map t S := flatMember_map b M t S
  comap t S := flatMember_comap b M t S
  onto S hS := exists_flatMember b M S hS

end StablePart

open StablePart in
theorem existsStablePart : ExistsStablePart := fun _ _ _ _ _ _ b M => ⟨stableSystem b M, ⟨isStablePart b M⟩⟩

end AbcNumberFields.DegreeFree
