/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTorsion
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Galois action

Conjugation on Laurent coefficients at the standard cusp determines
a weak form, with prescribed coefficients at every cusp via twisting
by the cyclotomic character. Indeed it suffices to check on generators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Matrix

/-! ## Twist -/

variable {N : ℕ}

def diag (u : (ZMod N)ˣ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  Matrix.diagonal ![1, u.val]

lemma diag_inv (u : (ZMod N)ˣ) : diag u * diag u⁻¹ = 1 := by
  rw [diag, diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i; fin_cases i <;> simp

lemma inv_diag (u : (ZMod N)ˣ) : diag u⁻¹ * diag u = 1 := by
  simpa using diag_inv u⁻¹

def twisted (u : (ZMod N)ˣ) (α : Deck N) : Deck N :=
  ⟨diag u⁻¹ * α.val * diag u, by
    rw [Matrix.det_mul, Matrix.det_mul, α.property, mul_one, ← Matrix.det_mul,
      inv_diag, Matrix.det_one]⟩

lemma twisted_inv (u : (ZMod N)ˣ) (α : Deck N) :
    twisted u⁻¹ (twisted u α) = α := by
  apply Subtype.ext
  simp only [twisted, inv_inv]
  rw [← mul_assoc, ← mul_assoc, diag_inv, one_mul, mul_assoc, diag_inv, mul_one]

def twist (u : (ZMod N)ˣ) : Equiv.Perm (Deck N) where
  toFun := twisted u
  invFun := twisted u⁻¹
  left_inv := twisted_inv u
  right_inv α := by simpa using twisted_inv u⁻¹ α

lemma twist_val (u : (ZMod N)ˣ) (α : Deck N) :
    (twist u α).val = diag u⁻¹ * α.val * diag u := rfl

lemma twist_eq (u : (ZMod N)ˣ) (α β : Deck N) :
    twist u α = β ↔ α.val * diag u = diag u * β.val := by
  constructor
  · rintro rfl; rw [twist_val, ← mul_assoc, ← mul_assoc, diag_inv, one_mul]
  · intro h
    apply Subtype.ext
    rw [twist_val, mul_assoc, h, ← mul_assoc, inv_diag, one_mul]

lemma twist_one (u : (ZMod N)ˣ) : twist u 1 = 1 := by
  rw [twist_eq]; simp

variable {v : Row N}

lemma diag_ne (hv : v ≠ 0) (u : (ZMod N)ˣ) : v ᵥ* diag u ≠ 0 := by
  intro h
  apply hv
  rw [← Matrix.vecMul_one v, ← diag_inv u, ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]

lemma diag_zero (u : (ZMod N)ˣ) : (v ᵥ* diag u) 0 = v 0 := by
  simp [diag, Matrix.vecMul_diagonal]

lemma diag_one (u : (ZMod N)ˣ) : (v ᵥ* diag u) 1 = v 1 * u.val := by
  simp [diag, Matrix.vecMul_diagonal]

variable [NeZero N]
open ZMod (stdAddChar)

def cyc (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : (ZMod N)ˣ :=
  modularCyclotomicCharacter ℂ (char_primitive N).card_rootsOfUnity σ

lemma cyc_unique (σ : ℂ ≃+* ℂ) (u : (ZMod N)ˣ)
    (h : ∀ z : ℂ, z ^ N = 1 → σ z = z ^ (u : ZMod N).val) : u = cyc N σ :=
  Units.ext (modularCyclotomicCharacter.unique _ _ _ fun _ hz =>
    h _ ((mem_rootsOfUnity' _ _).mp hz))

lemma cyc_root (σ : ℂ ≃+* ℂ) (b : ZMod N) :
    σ (stdAddChar b) = stdAddChar (b * (cyc N σ).val) := by
  calc
    _ = stdAddChar b ^ (cyc N σ).val.val := modularCyclotomicCharacter.spec _ _ _
      (rootsOfUnity.mkOfPowEq _ (char_pow b)).property
    _ = _ := by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val, mul_comm]

/-! ## Applying an automorphism to coefficients -/

def auto (σ : ℂ ≃+* ℂ) : ℂ⸨X⸩ →+* ℂ⸨X⸩ := mapHom (σ : ℂ →+* ℂ)

lemma auto_coeff (σ : ℂ ≃+* ℂ) (s : ℂ⸨X⸩) (n : ℤ) :
    (auto σ s).coeff n = σ (s.coeff n) := coeff_mapHom _ _ _

lemma auto_orderTop (σ : ℂ ≃+* ℂ) (s : ℂ⸨X⸩) : (auto σ s).orderTop = s.orderTop := by
  refine eq_of_forall_le_iff (fun i => ?_)
  simp [HahnSeries.le_orderTop_iff_forall, auto_coeff]

open Polynomial in
lemma auto_torsion [Weighted] (σ : ℂ ≃+* ℂ) {k : ℕ} (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    auto σ (expansion N (torsion k v)) =
      expansion N (torsion k (v ᵥ* diag (cyc N σ))) := by
  ext n
  rw [auto_coeff]
  obtain ⟨p, -, hp⟩ := torsion_coeff hk (v 0) n
  have e := hp _ (diag_ne hv (cyc N σ)) (diag_zero _)
  rw [diag_one, ← cyc_root] at e
  have h : ∀ z, aeval (σ z) p = σ (aeval z p) :=
    fun z => aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom z p
  have h' (m) (z) : padFactor k m (σ z) = σ (padFactor k m z) := by
    simp [padFactor, apply_ite σ, map_ofNat]
  rw [h, hp v hv rfl, map_mul, h'] at e
  exact mul_left_cancel₀ ((map_ne_zero_iff _ σ.injective).mpr (padFactor_ne k hv)) e

/-! ## Conjugation theorem -/

def cuspExp (k : ℤ) (α : Deck N) (f : ℍ → ℂ) : ℂ⸨X⸩ :=
  expansion N (act k α f)

variable {k l : ℤ} {f g : ℍ → ℂ}

lemma Weak.cuspExp_sub (hf : Weak N k f) (hg : Weak N k g) (α : Deck N) :
    cuspExp k α (f - g) = cuspExp k α f - cuspExp k α g := by
  rw [cuspExp, act_sub]
  exact ((hf.acted α).has.sub (hg.acted α).has).eq

lemma Weak.cuspExp_mul (hf : Weak N k f) (hg : Weak N l g) (α : Deck N) :
    cuspExp (k+l) α (f*g) = cuspExp k α f * cuspExp l α g := by
  rw [cuspExp, act_mul]
  exact ((hf.acted α).has.mul (hg.acted α).has).eq

lemma cuspExp_zero (k : ℤ) (α : Deck N) : cuspExp k α 0 = 0 := by
  rw [cuspExp, act, SlashAction.zero_slash, HasExpansion.zero.eq]

omit [NeZero N] in
lemma Weak.cuspExp_level (hf : Weak 1 k f) (α : Deck N) :
    cuspExp k α f = expansion N f := by
  rw [cuspExp, act, hf.slash_level_one]

lemma cuspExp_const (α : Deck N) (c : ℂ) :
    cuspExp 0 α (fun _ => c) = HahnSeries.C c := by
  rw [(Weak.const c).cuspExp_level, (HasExpansion.C c).eq]

structure Conjugates (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (k : ℤ) (f g : ℍ → ℂ) : Prop where
  left : Weak N k f
  right : Weak N k g
  rule (α : Deck N) : auto σ (cuspExp k α f) = cuspExp k (twist (cyc N σ) α) g

theorem Weak.exists_conjugate [Weighted] (hf : Weak N k f) (σ : ℂ ≃+* ℂ) :
    ∃ g, Conjugates N σ k f g := by
  have hc : Closed (fun k f => ∃ g, Conjugates N σ k f g) := {
    zero := ⟨0, .zero, .zero, by simp [cuspExp_zero]⟩
    sub := by
      rintro k f g ⟨_, h⟩ ⟨_, h'⟩
      refine ⟨_, h.left.sub h'.left, h.right.sub h'.right, fun α => ?_⟩
      rw [h.left.cuspExp_sub h'.left, h.right.cuspExp_sub h'.right,
        map_sub, h.rule, h'.rule]
    mul := by
      rintro k l f g ⟨_, h⟩ ⟨_, h'⟩
      refine ⟨_, h.left.mul h'.left, h.right.mul h'.right, fun α => ?_⟩
      rw [h.left.cuspExp_mul h'.left, h.right.cuspExp_mul h'.right,
        map_mul, h.rule, h'.rule]
    const := fun c => ⟨_, .const c, .const (σ c), fun α => by
      rw [cuspExp_const, cuspExp_const]; exact mapHom_C _ _⟩ }
  refine hc.generate_torsion ?_ ?_ hf
  · intro l g hg hr
    refine ⟨g, hg.of_one, hg.of_one, fun α => ?_⟩
    rw [hg.cuspExp_level, hg.cuspExp_level]
    ext n
    rw [auto_coeff]
    obtain ⟨z, hz⟩ := Subring.mem_bot.mp (hr.level (N := N) hg n)
    rw [← hz, map_intCast]
  · intro l hl v hv
    refine ⟨_, weak_torsion hl hv, weak_torsion hl (diag_ne hv (cyc N σ)), fun α => ?_⟩
    rw [cuspExp, cuspExp, act_torsion hl, act_torsion hl,
      auto_torsion σ hl (deck_ne hv α), Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      (twist_eq _ _ _).mp rfl]

variable {σ : ℂ ≃+* ℂ}

lemma Conjugates.infinity (h : Conjugates N σ k f g) :
    auto σ (expansion N f) = expansion N g := by
  simpa only [twist_one, cuspExp, h.left.act_one, h.right.act_one] using h.rule 1

def Matches (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (γ δ : SL(2, ℤ)) : Prop :=
  twist (cyc N σ) (red N γ) = red N δ

variable {γ δ : SL(2, ℤ)}

namespace Conjugates

lemma slash (h : Conjugates N σ k f g) (e : Matches N σ γ δ) :
    auto σ (expansion N (f ∣[k] γ)) = expansion N (g ∣[k] δ) := by
  rw [← h.left.act_red, ← h.right.act_red, ← e]
  exact h.rule _

end Conjugates

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
