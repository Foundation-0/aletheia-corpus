import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂)

namespace Copies

structure Stage (A : Host) (n : ℕ) where
  V : Type
  R : Type
  finV : Fintype V
  decV : DecidableEq V
  finR : Fintype R
  decR : DecidableEq R
  Z : V → IVar
  z : V → ℝ
  w : R → V → A.O
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] Stage.finV Stage.decV Stage.finR Stage.decR

variable {A : Host} {n : ℕ}

def Doubles (K : Ctx A n) (s : Stage A n) (p : GG × (s.V → IVar)) : Prop :=
  IsConfiguration₂ (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.IsStandardRep (Sum.elim s.Z p.2) (blockRows s.w s.w) (blockWeights s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    gd K.S (blockWeights s.a s.a) 0 = √2 * gd K.S s.a 0

open Classical in
def pick (K : Ctx A n) (s : Stage A n) : GG × (s.V → IVar) :=
  if h : ∃ p, Doubles K s p then h.choose else (1, s.Z)

theorem pick_doubles {K : Ctx A n} {s : Stage A n} (h : ∃ p, Doubles K s p) :
    Doubles K s (pick K s) := by
  unfold pick
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : Ctx A n) (s : Stage A n) : Stage A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  finV := inferInstance
  decV := inferInstance
  finR := inferInstance
  decR := inferInstance
  Z := Sum.elim s.Z (pick K s).2
  z := Sum.elim s.z s.z
  w := blockRows s.w s.w
  a := blockWeights s.a s.a
  y := s.y ⊞₂ (pick K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def stage (K : Ctx A n) (s₀ : Stage A n) : ℕ → Stage A n
  | 0 => s₀
  | l + 1 => next K (stage K s₀ l)

structure StageBounds (K : Ctx A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : Stage A n) : Prop where
  conf : IsConfiguration₂ s.Z s.z 0
  size : ∀ α, K.zX ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.IsStandardRep s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.er 60 + 1)
  cnt : s.c + 1 = 2 ^ (l + 1)
  gram : gd K.S s.a 0 = √2 ^ l * g

theorem two_pow_le {K : Ctx A n} (hK : K.Nums) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem inv_next {K : Ctx A n} (hK : K.Nums) (hD : StdRepIndependentCopy) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : Stage A n} (hl : l < K.j₀) (I : StageBounds K N g l s) :
    StageBounds K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := two_pow_le hK hl
    have h₂ := hK.nat_mul_pow_le (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.cnt]
  obtain ⟨g', Z', hconf, hrep, hgram⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.conf I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := pick_doubles ⟨(g', Z'), hconf, hrep, hgram⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.er 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.cnt]
  · change gd K.S (blockWeights s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem inv_stage {K : Ctx A n} (hK : K.Nums) (hD : StdRepIndependentCopy) {N : ℕ} {g : ℝ} {s₀ : Stage A n}
    (h₀ : StageBounds K N g 0 s₀) : ∀ l ≤ K.j₀, StageBounds K N g l (stage K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => inv_next hK hD hl (inv_stage hK hD h₀ l (Nat.le_of_succ_le hl))

theorem mild_and_norm {K : Ctx A n} (hK : K.Nums) (hM : MildFiltrationsClosed) (hB : BoxMoves) (hR : StandardRepGramForm)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : Stage A n} (hl : l ≤ K.j₀)
    (I : StageBounds K N g l s) :
    K.Mild (K.Q ^ 43) s.y ∧ nrm s.y.ctr ≤ √2 ^ l * g + 2 ^ l * (2 * K.er 60) := by
  have h₄ := two_pow_le hK hl
  have h₄₃ := hK.nat_mul_pow_le (i := 42) (j := 43) (by norm_num)
  have h₅₉ := hK.nat_mul_pow_le (i := 42) (j := 59) (by norm_num)
  have h₅₇ := hK.nat_mul_pow_le (i := 57) (j := 60) (by norm_num)
  have hcnt := I.cnt
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have hfam := ((hB K hK).1 s.Z s.z 10 I.conf I.size hcard (by norm_num)).1
  have hnrm := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hfam I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have her := hK.one_le_geomScale (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left her h2
  have herr := I.err
  rw [I.gram] at hnrm
  linarith [(abs_sub_le_iff.1 hnrm).1]

end Copies

open Copies in
theorem copiesOf : CopiesOf := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y hconf hsize hcard hrep
  let s₀ : Stage A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.er 60, 1⟩
  have h₀ : StageBounds K (K.Q ^ 15 * 2 ^ K.r) (gd K.S a 0) 0 s₀ :=
    ⟨hconf, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (stage K s₀ l).y, fun l => (pick K (stage K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact mild_and_norm hK hM hB hR le_rfl hl (inv_stage hK hD h₀ l hl)

end AbcNumberFields.DegreeFree.Layer.Bounded
