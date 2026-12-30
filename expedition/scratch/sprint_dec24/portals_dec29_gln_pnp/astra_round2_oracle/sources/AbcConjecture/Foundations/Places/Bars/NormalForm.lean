module

public import AbcConjecture.Foundations.Places.FormalWords
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

noncomputable section
namespace AbcFoundations
namespace BarExtension
open PP PP.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ μ ι' κ' : Type}

theorem intCastMatrix_int (t : Matrix κ ι ℤ) : intCastMatrix₂ ℤ t = t := by ext; simp
theorem intCastMatrix_one [DecidableEq ι] : intCastMatrix₂ R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem intCastMatrix_zero : intCastMatrix₂ R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem intCastMatrix_neg₂ (t : Matrix κ ι ℤ) : intCastMatrix₂ R (-t) = -intCastMatrix₂ R t := by ext; simp
theorem intCastMatrix_sel (f : κ → ι) : intCastMatrix₂ R (sel ℤ f) = sel R f := selectionMatrix_map₄ (Int.castRingHom R) f
theorem intCastMatrix_mul₂ [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ R (s * t) = intCastMatrix₂ R s * intCastMatrix₂ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem intCastMatrix_fromRows (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    intCastMatrix₂ R (fromRows s t) = fromRows (intCastMatrix₂ R s) (intCastMatrix₂ R t) := fromRows_map ..
theorem intCastMatrix_fromCols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    intCastMatrix₂ R (fromCols s t) = fromCols (intCastMatrix₂ R s) (intCastMatrix₂ R t) := fromCols_map ..
theorem intCastMatrix_fromBlocks (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    intCastMatrix₂ R (fromBlocks s 0 0 t) = fromBlocks (intCastMatrix₂ R s) 0 0 (intCastMatrix₂ R t) := by
  rw [intCastMatrix₂, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem exists_eq_smul_intCastMatrix [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intCastMatrix₂ ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem ker_fromRows (s : Matrix κ ι R) (t : Matrix μ ι R) :
    comap (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = comap s ⊥ ⊓ comap t ⊥ :=
  ext_mem fun x => by simp [act_fromRows, funext_iff]

theorem span_le_pow (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    span v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (map_mono _ ((h i).trans (pow_unit V).ge)).trans (map_pow_le _ V)

theorem span_fromCols (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    span (fromCols v v') (Sum.elim U U') = span v U ⊔ span v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [span, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem span_fromBlocks (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    span (fromBlocks v 0 0 v') (Sum.elim U U') = (span v U).oplus (span v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.map_one (Sub.oplus _ _), e, map_fromCols, map_span, map_span, ← span_fromCols, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem pi_eq_span (U : κ → M.Sub Unit) : Sub.pi U = span (sel R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => sel R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [sel, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [span_eq_map_pi, e, Sub.map_one]

theorem inf_normal (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.oplus X' ⊓ comap (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ comap k ⊥).map p ⊓ (X' ⊓ comap k' ⊥).map p' := by
  refine ext_mem fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [ker_fromRows, mem_map, mem_inf, mem_oplus, mem_comap, mem_bot, act_fromBlocks, act_fromCols, act_zero,
    act_neg, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure Nf (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [fρ : Fintype ρ]
  [fκ : Fintype κ]
  [fμ : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] Nf.fρ Nf.fκ Nf.fμ

namespace Nf
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : PP.{u} R}

def eval (d : Nf A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (span (intCastMatrix₂ R d.v) (fun i => U (d.a i)) ⊓ comap (intCastMatrix₂ R d.k) ⊥).map (intCastMatrix₂ R d.p)

def gen (a : A) : Nf A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : Nf A ι) : Nf A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def inf (d d' : Nf A ι) : Nf A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem eval_gen (a : A) : (gen a).eval U = U a := by
  change (span (intCastMatrix₂ R (1 : Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ comap (intCastMatrix₂ R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (intCastMatrix₂ R (1 : Matrix Unit Unit ℤ)) = U a
  rw [intCastMatrix_one, intCastMatrix_zero, comap_zero, inf_top_eq, Sub.map_one, span, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.map_one _

theorem eval_map (t : Matrix κ ι ℤ) (d : Nf A ι) : (d.map t).eval U = (d.eval U).map (intCastMatrix₂ R t) := by
  rw [eval, eval, Sub.map_map, ← intCastMatrix_mul₂]; rfl

theorem eval_inf (d d' : Nf A ι) : (d.inf d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← inf_normal, ← span_fromBlocks, ← e, ← intCastMatrix_fromBlocks, ← intCastMatrix_fromBlocks, ← intCastMatrix_neg₂,
    ← intCastMatrix_fromCols, ← intCastMatrix_fromRows, ← intCastMatrix_zero, ← intCastMatrix_fromCols]
  rfl

theorem exists_eval_eq {M : PP.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : Word (Set.range U) ι S) : ∃ d : Nf A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.normal
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := exists_eq_smul_intCastMatrix k
  obtain ⟨c', p', hc', rfl⟩ := exists_eq_smul_intCastMatrix p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, sel ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [map_smul_of_isUnit hc', comap_smul_of_isUnit hc, pi_eq_span, ← funext ha, ← intCastMatrix_sel (R := ℚ)]
  rfl

theorem length_eval_normalForm {M : FiniteLengthSystem.{u} R} (U : A → M.Sub Unit) (d : Nf A ι) : FiniteLengthSystem.lg (M := M) (d.eval U) =
    FiniteLengthSystem.lg (M := M) (span (intCastMatrix₂ R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      FiniteLengthSystem.lg (M := M) (span (intCastMatrix₂ R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := span (intCastMatrix₂ R d.v) fun i => U (d.a i)
  have h₁ := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ R d.k) X
  have h₂ := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ R (fromRows d.k d.p)) X
  have h₃ := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ R d.p) (X ⊓ comap (intCastMatrix₂ R d.k) ⊥)
  rw [inf_assoc, ← ker_fromRows, ← intCastMatrix_fromRows] at h₃
  rw [intCastMatrix_mul₂, intCastMatrix_mul₂, ← map_span, ← map_span, eval]
  linarith
end Nf

end BarExtension
end AbcFoundations
