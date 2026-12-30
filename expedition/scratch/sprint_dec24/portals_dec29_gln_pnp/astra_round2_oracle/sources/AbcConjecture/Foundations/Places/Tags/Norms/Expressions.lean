module

public import AbcConjecture.Foundations.Places.FormalWords
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open PP PP.Sub

omit [Fintype κ] in
theorem onto_iff_exists_mul [DecidableEq κ] {t : Matrix κ ι R} : Onto t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem onto_pickMatrix {f : κ → ι} (hf : Function.Injective f) : Onto (selectionMatrix₂ R f) := by
  classical
  exact ⟨(selectionMatrix₂ R f).transpose, fun j j' => by rw [selectionMatrix_mul_transpose hf, Matrix.one_apply]⟩

theorem onto_fromCols_one [DecidableEq κ] (t : Matrix κ ι R) : Onto (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  onto_iff_exists_mul.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem PP.Sub.map_pow_of_onto {M : PP.{u} R} {t : Matrix κ ι R} (h : Onto t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := onto_iff_exists_mul.1 h
  exact map_pow hs U

namespace FormalExpr

def mapAtoms (f : A → B) : ∀ {ι : Type} [Fintype ι], FormalExpr R A ι → FormalExpr R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @FormalExpr.oplus _ _ _ _ _ _ _ e e' => .oplus (e.mapAtoms f) (e'.mapAtoms f)
  | _, _, @FormalExpr.map _ _ _ _ _ _ _ t h e => .map t h (e.mapAtoms f)
  | _, _, @FormalExpr.infComap _ _ _ _ _ _ _ t e e' => .infComap t (e.mapAtoms f) (e'.mapAtoms f)

variable {M : PP.{u} R}

theorem eval_mapAtoms (f : A → B) (U : B → M.Sub Unit) (e : FormalExpr R A ι) : (e.mapAtoms f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | oplus e e' ih ih' => simp only [mapAtoms, eval, ih, ih']
  | map t h e ih => simp only [mapAtoms, eval, ih]
  | infComap t e e' ih ih' => simp only [mapAtoms, eval, ih, ih']

theorem eval_le_eval {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : FormalExpr R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | oplus e e' ih ih' => exact oplus_mono ih ih'
  | map t _ e ih => exact map_mono t ih
  | infComap t e e' ih ih' => exact inf_le_inf ih (comap_mono t ih')

theorem eval_const (V : M.Sub Unit) (e : FormalExpr R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (pow_unit V).symm
  | oplus e e' ih ih' => rw [eval, ih, ih', pow_sum]
  | map t h e ih => rw [eval, ih, map_pow_of_onto h]
  | infComap t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (map_le_iff.1 (map_pow_le t V))]

theorem nonempty_of_atom (a : A) (ι : Type) [Fintype ι] : Nonempty (FormalExpr R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (FormalExpr R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (onto_pickMatrix e.symm.injective)⟩
  · exact ⟨(FormalExpr.gen a).map _ (onto_pickMatrix (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.oplus (.gen a)).map _ (onto_pickMatrix (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem exists_pow (a : A) (ι : Type) [Fintype ι] :
    ∃ e : FormalExpr R A ι, ∀ (M : PP.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := nonempty_of_atom (R := R) a ι
  exact ⟨e.mapAtoms fun _ => a, fun M U => by rw [eval_mapAtoms]; exact eval_const (U a) e⟩

theorem exists_rel_le (e : FormalExpr R A ι) : ∃ l : List A, ∀ (M : PreLen.{u} R) (U V : A → M.toPP.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | oplus e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.rel_oplus]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.rel_map_le t _ _).trans (h M U V)⟩
  | infComap t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.rel_inf_inf_le _ _ _ _).trans (add_le_add (h M U V) ((M.rel_comap_le t _ _).trans (h' M U V)))

variable {M : PreLen.{u} R}

theorem rel_eval_ne_top {U V : A → M.toPP.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : FormalExpr R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.exists_rel_le
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem near_eval {α : Type} {l : Filter α} {U V : α → A → M.toPP.Sub Unit}
    (h : ∀ a, M.Near l (fun x => U x a) fun x => V x a) (e : FormalExpr R A ι) :
    M.Near l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.exists_rel_le
  refine .of_rel_le ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem eventually_pow_le {M : PP.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : FormalExpr R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (pow_unit _).trans_le hx
  | oplus e e' ih ih' => exact (ih.and ih').mono fun x hx => (pow_sum _).trans_le (oplus_mono hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (map_pow_of_onto ht _).symm.trans_le (map_mono t hx)
  | infComap t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((map_le_iff.1 (map_pow_le t _)).trans (comap_mono t hx.2))
end FormalExpr

theorem PreLen.rel_fromRows (M : PreLen.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : Onto (Matrix.fromRows k p)) {P : M.toPP.Sub ι} {V : M.toPP.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ comap k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (map_pow_of_onto h V).symm.trans_le (map_mono _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (selectionMatrix₂ R Sum.inl) = P.map k := by
    rw [Sub.map_map, selectionMatrix_mul₂]; rfl
  have hker : P.map (Matrix.fromRows k p) ⊓ comap (selectionMatrix₂ R Sum.inl) ⊥ =
      ((P ⊓ comap k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← map_inf_comap, Sub.comap_comap, selectionMatrix_mul₂, Sub.map_map, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine ext_mem fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [act_fromRows, act_fromRows, act_zero, show act M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.rel_eq_map_add_ker (selectionMatrix₂ R Sum.inl) hle, hfst, map_pow_of_onto (onto_pickMatrix Sum.inl_injective), hker,
    M.rel_map_left (Matrix.fromRows 0 1), comap_pow_split hsplit]

end AbcFoundations
