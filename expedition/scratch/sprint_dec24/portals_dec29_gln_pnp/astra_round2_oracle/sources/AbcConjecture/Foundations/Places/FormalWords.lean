module

public import AbcConjecture.Foundations.HadamardValuedLattices
import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength.FiniteLength
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Elements
import AbcConjecture.Foundations.Places.FormalWords.Presentations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

abbrev intCastMatrix₂ (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def Onto {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem onto_iff_mul {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ R} :
    Onto v ↔ ∃ s : Matrix κ ρ R, v * s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!

private theorem onto_iff_surjective {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : Onto v ↔ Function.Surjective (act R v) := by
  classical
  exact onto_iff_mul.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem Onto.cols {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : Onto t) : Onto (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩

private theorem Onto.upper {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : Onto (Matrix.fromRows k p)) : Onto k :=
  onto_iff_surjective.2 fun y =>
    let ⟨x, hx⟩ := onto_iff_surjective.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((act_fromRows k p x).symm.trans hx)).1⟩

namespace PP
variable {R : Type} [CommRing R] {M : PP.{u} R}

def Sub.span {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.col (fun j => v j i) (U i)

theorem Sub.span_eq_map_pi {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.span v U = (Sub.pi U).map fun j (p : Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.coe_finsetSup ..).trans (Finset.sup_univ_eq_iSup _)).trans (RelLength.iSup_col v U))
theorem Sub.map_span {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.span v U).map p = Sub.span (p * v) U := by
  rw [Sub.span_eq_map_pi, Sub.span_eq_map_pi]
  exact Sub.map_map ..
private theorem Sub.map_pi_eq_span {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.pi U).map t = Sub.span (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.span_eq_map_pi (Matrix.of fun r j => t r ((), j)) U).symm
end PP

theorem FiniteLengthSystem.span_eq_iSup {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (PP.Sub.span v U : M.Sub ρ) = ⨆ i, PP.Sub.col (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _

inductive FW (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : FW R A Unit
  | bot (ι : Type) [Fintype ι] : FW R A ι
  | inf {ι : Type} [Fintype ι] (w w' : FW R A ι) : FW R A ι
  | sup {ι : Type} [Fintype ι] (w w' : FW R A ι) : FW R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : FW R A ι) : FW R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : FW R A κ) : FW R A ι

inductive FormalExpr (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : FormalExpr R A Unit
  | oplus {ι κ : Type} [Fintype ι] [Fintype κ] (e : FormalExpr R A ι) (e' : FormalExpr R A κ) : FormalExpr R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : Onto t) (e : FormalExpr R A ι) : FormalExpr R A κ
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : FormalExpr R A ι) (e' : FormalExpr R A κ) :
      FormalExpr R A ι

variable {R : Type} [CommRing R] {A : Type}

def FW.eval {M : PP.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], FW R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @FW.bot _ _ _ _ _ => ⊥
  | _, _, @FW.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @FW.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @FW.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @FW.comap _ _ _ _ _ _ _ t w => (w.eval U).comap t

def FormalExpr.eval {M : PP.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], FormalExpr R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @FormalExpr.oplus _ _ _ _ _ _ _ e e' => (e.eval U).oplus (e'.eval U)
  | _, _, @FormalExpr.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @FormalExpr.infComap _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).comap t

theorem PP.word_iff_eval {M : PP.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    PP.Word (Set.range U) ι S ↔ ∃ w : FW R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t

private theorem FW.exists_pres {ι : Type} [Fintype ι] (w : FW R A ι) : ∃ d : Presentations.Pres R (Option A) ι,
    ∀ (M : PP.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [Presentations.Pres.eval_gen]; rfl⟩
  | bot ι => exact ⟨.bot ι, fun M U => by rw [Presentations.Pres.eval_bot]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.infComap 1 d', fun M U => by rw [Presentations.Pres.eval_infComap, PP.Sub.comap_one, FW.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.sup d', fun M U => by rw [Presentations.Pres.eval_sup, FW.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [Presentations.Pres.eval_map, FW.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(Presentations.Pres.pow none _).infComap t d, fun M U => by
      rw [Presentations.Pres.eval_infComap, Presentations.Pres.eval_pow, Option.elim_none, PP.Sub.pow_top, top_inf_eq, FW.eval, hd]⟩

private theorem FormalExpr.exists_pres {ι : Type} [Fintype ι] (e : FormalExpr R A ι) : ∃ d : Presentations.Pres R A ι, d.Onto ∧
    ∀ (M : PP.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, Presentations.Pres.onto_gen a, fun M U => by rw [Presentations.Pres.eval_gen]; rfl⟩
  | oplus _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.oplus d', h.oplus h', fun M U => by rw [Presentations.Pres.eval_oplus, FormalExpr.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (onto_iff_surjective.1 ht), fun M U => by rw [Presentations.Pres.eval_map, FormalExpr.eval, hd]⟩
  | infComap t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.infComap t d', h.infComap t h', fun M U => by rw [Presentations.Pres.eval_infComap, FormalExpr.eval, hd, hd']⟩

theorem FW.normal {ι : Type} [Fintype ι] (w : FW R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : PP.{u} R) (U : A → M.Sub Unit),
        w.eval U = (PP.Sub.pi (fun j => (a j).elim ⊤ U) ⊓ PP.Sub.comap k ⊥).map p :=
  let ⟨d, hd⟩ := w.exists_pres
  let ⟨n, m, a, k, p, _, h⟩ := d.exists_fin
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem FormalExpr.normal {ι : Type} [Fintype ι] (e : FormalExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      Onto (Matrix.fromRows k p) ∧ ∀ (M : PP.{u} R) (U : A → M.Sub Unit),
        e.eval U = (PP.Sub.pi (fun j => U (a j)) ⊓ PP.Sub.comap k ⊥).map p :=
  let ⟨d, onto, hd⟩ := e.exists_pres
  let ⟨n, m, a, k, p, surj, h⟩ := d.exists_fin
  ⟨n, m, a, k, p, onto_iff_surjective.2 (surj onto), fun M U => (hd M U).trans (h M U)⟩

theorem FW.length_eval_word {ι : Type} [Fintype ι] (w : FW R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : FiniteLengthSystem.{u} R) (U : A → M.Sub Unit), FiniteLengthSystem.lg (M := M) (w.eval U) =
        FiniteLengthSystem.lg (M := M) (PP.Sub.span v fun j => (a j).elim ⊤ U) -
          FiniteLengthSystem.lg (M := M) (PP.Sub.span v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.normal
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, Presentations.length_map_inf_ker₂, PP.Sub.map_pi_eq_span, PP.Sub.map_pi_eq_span]
theorem FW.tendsto_length_word {I : Type*} (l : Filter I) (M : I → FiniteLengthSystem.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : FiniteLengthSystem.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => FiniteLengthSystem.lg (M := M i) (PP.Sub.span v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (FiniteLengthSystem.lg (M := N) (PP.Sub.span v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : FW R A ι) :
    Tendsto (fun i => FiniteLengthSystem.lg (M := M i) (w.eval (U i))) l (𝓝 (FiniteLengthSystem.lg (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := FW.length_eval_word.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
theorem FW.lipschitz {ι : Type} [Fintype ι] (w : FW R A ι) : ∃ (l : List A), ∀ (M : FiniteLengthSystem.{u} R)
    (U V : A → M.Sub Unit), ValLat.d1 (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => ValLat.d1 (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [FW.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (ValLat.d1_self _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (ValLat.d1_triangle _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((ValLat.d1_inf_le ..).trans (h ..)) ?_)
    rw [FW.eval, inf_comm, inf_comm (w.eval V)]
    exact (ValLat.d1_inf_le ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (ValLat.d1_triangle _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((ValLat.d1_sup_le ..).trans (h ..)) ?_)
    rw [FW.eval, sup_comm, sup_comm (w.eval V)]
    exact (ValLat.d1_sup_le ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FiniteLengthSystem.d1_map ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FiniteLengthSystem.d1_comap ..).trans (h ..)⟩
theorem exists_int_span {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : PP.{u} ℚ) (U : κ → M.Sub Unit), PP.Sub.span v U = PP.Sub.span (intCastMatrix₂ ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit : IsUnit (v.den : ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [PP.Sub.span_eq_map_pi, PP.Sub.span_eq_map_pi, ← PP.Sub.map_smul_of_isUnit unit (fun j p => intCastMatrix₂ ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm

namespace NormSys
variable (N : NormSys.{u} R)
private theorem map_mem_of_onto {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : Onto t)
    {S : N.toPP.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := onto_iff_mul.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem eval_mem {U : A → N.toPP.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : FormalExpr R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | oplus _ _ a b => exact N.oplus_mem' _ a _ b
  | map t ht _ a => exact N.map_mem_of_onto ht a
  | infComap t _ _ a b => exact N.inf_comap_mem t _ a _ b
theorem span_mem {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (hv : Onto v)
    {U : κ → N.toPP.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : PP.Sub.span v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := hv
  rw [PP.Sub.span_eq_map_pi]
  refine N.map_mem_of_onto (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (pi_mem hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
def Gen (U : A → N.toPP.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : FormalExpr R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end NormSys

theorem FormalExpr.vol_eval {ι : Type} [Fintype ι] (e : FormalExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      Onto v ∧ Onto v' ∧ ∀ (N : NormSys.{u} R) (U : A → N.toPP.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.vol (e.eval U) = N.vol (PP.Sub.span v fun j => U (a j)) - N.vol (PP.Sub.span v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, onto, h⟩ := e.normal
  refine ⟨n, m, a, _, _, onto.cols, onto.upper.cols, fun N U hU => ?_⟩
  rw [h, Presentations.vol_map_inf_ker N _ k p (N.map_mem_of_onto onto (NormSys.pi_mem fun j => hU (a j))),
    PP.Sub.map_pi_eq_span, PP.Sub.map_pi_eq_span]
theorem FormalExpr.vol_congr (N N' : NormSys.{u} R) (U : A → N.toPP.Sub Unit) (U' : A → N'.toPP.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), Onto v →
      N'.vol (PP.Sub.span v fun j => U' (a j)) = c * N.vol (PP.Sub.span v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : FormalExpr R A ι) : N'.vol (e.eval U') = c * N.vol (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have vol : ∀ e : FormalExpr R A ι, N'.vol (e.eval U') = c * N.vol (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', hv, hv', value⟩ := e.vol_eval
    rw [value N U hU, value N' U' hU', h v a hv, h v' a hv', mul_sub]
  have rel : ∀ (P : NormSys.{u} R) (V : A → P.toPP.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.vol (e.eval V) - P.vol ((e.infComap 1 e').eval V)) := fun P V hV => by
    rw [FormalExpr.eval, PP.Sub.comap_one]
    exact NormSys.rel_eq_ofReal ⟨_, P.eval_mem hV e⟩ ⟨_, P.eval_mem hV e'⟩
  refine ⟨vol e, ?_⟩
  rw [rel N U hU, rel N' U' hU', vol, vol, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end AbcFoundations
