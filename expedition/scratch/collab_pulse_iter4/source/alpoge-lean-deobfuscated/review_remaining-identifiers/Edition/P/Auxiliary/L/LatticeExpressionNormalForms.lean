/- Reading edition
Introduces formal lattice and block expressions over submodule systems, proves they
evaluate to normal forms built from stacked generators, a kernel and a projection, and
transfers volume and relation identities.
-/

module
public import P.Analytic.L.LibraryRootAggregator
import P.Auxiliary.V.ValuedLatticeFromMeasuredSystem
import P.Auxiliary.S.SubmoduleSystemMembershipBasics
import P.Auxiliary.R.RankPresentationEvaluation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

abbrev intMatrixCast (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def IsRightInvertible {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem isRightInvertible_iff_mul_eq_one {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ]
    {v : Matrix ρ κ R} : IsRightInvertible v ↔ ∃ s : Matrix κ ρ R, v * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    simp only [h, Matrix.one_apply] <;> split_ifs <;> rfl

private theorem isRightInvertible_iff_surjective {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : IsRightInvertible v ↔ Function.Surjective (act2 R v) := by
  classical
  rw [isRightInvertible_iff_mul_eq_one]
  refine ⟨fun ⟨s, hs⟩ y => ⟨act2 R s y, by rw [arithmeticAction_comp_apply, hs, arithmeticAction_one_apply]⟩, fun h => ?_⟩
  choose x hx using fun j : ρ => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => x j i, Matrix.ext fun j j' => ?_⟩
  simpa [Matrix.mul_apply, arithmeticAction_apply, Pi.single_apply, Matrix.one_apply] using congrFun (hx j') j

private theorem IsRightInvertible.remove_unit_factor {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : IsRightInvertible t) : IsRightInvertible (Matrix.of fun r j => t r ((), j)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun j r => s ((), j) r, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ i, t j ((), i) * s ((), i) j' = ∑ q, t j q * s q j'
  rw [Fintype.sum_prod_type]; simp

private theorem IsRightInvertible.of_fromRows {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : IsRightInvertible (Matrix.fromRows k p)) : IsRightInvertible k := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans ?_⟩
  by_cases h : j = j' <;> simp [h]

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R}

def Sub.columnImageSpan {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.mapVector (fun j => v j i) (U i)

theorem Sub.combine_eq_stack_map {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.columnImageSpan v U = (Sub.stack U).map fun j (p : Unit × κ) => v j p.2 := Subtype.ext <| by
  rw [Sub.columnImageSpan, Sub.val_finset_sup, Finset.sup_univ_eq_iSup]
  exact MeasuredSystem2.iSup_scaled_eq_map v U
theorem Sub.map_combine {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.columnImageSpan v U).map p = Sub.columnImageSpan (p * v) U := by
  rw [combine_eq_stack_map, combine_eq_stack_map]
  exact map_map2 p _ _

private theorem Sub.stack_map_eq_combine {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.stack U).map t = Sub.columnImageSpan (Matrix.of fun r j => t r ((), j)) U := by
  rw [combine_eq_stack_map]; rfl
end SubmoduleModel

theorem FiniteRankModel.combine_eq_iSup {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (SubmoduleModel.Sub.columnImageSpan v U : M.Sub ρ) = ⨆ i, SubmoduleModel.Sub.mapVector (fun j => v j i) (U i) := by
  rw [SubmoduleModel.Sub.combine_eq_stack_map]
  exact (FiniteRankModel.iSup_scaled_eq_map v U).symm

inductive LatticeExpr (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : LatticeExpr R A Unit
  | bot (ι : Type) [Fintype ι] : LatticeExpr R A ι
  | inf {ι : Type} [Fintype ι] (w w' : LatticeExpr R A ι) : LatticeExpr R A ι
  | sup {ι : Type} [Fintype ι] (w w' : LatticeExpr R A ι) : LatticeExpr R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : LatticeExpr R A ι) : LatticeExpr R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : LatticeExpr R A κ) : LatticeExpr R A ι

inductive BlockExpr (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : BlockExpr R A Unit
  | blockSum {ι κ : Type} [Fintype ι] [Fintype κ] (e : BlockExpr R A ι) (e' : BlockExpr R A κ) : BlockExpr R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : IsRightInvertible t) (e : BlockExpr R A ι) : BlockExpr R A κ
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : BlockExpr R A ι) (e' : BlockExpr R A κ) :
      BlockExpr R A ι

variable {R : Type} [CommRing R] {A : Type}

def LatticeExpr.eval {M : SubmoduleModel.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], LatticeExpr R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @LatticeExpr.bot _ _ _ _ _ => ⊥
  | _, _, @LatticeExpr.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @LatticeExpr.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @LatticeExpr.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @LatticeExpr.comap _ _ _ _ _ _ _ t w => (w.eval U).comap2 t

def BlockExpr.eval {M : SubmoduleModel.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], BlockExpr R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @BlockExpr.blockSum _ _ _ _ _ _ _ e e' => (e.eval U).blockSum (e'.eval U)
  | _, _, @BlockExpr.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @BlockExpr.infComap _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).comap2 t

theorem SubmoduleModel.generated_iff_exists_expr {M : SubmoduleModel.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    SubmoduleModel.Generated (Set.range U) ι S ↔ ∃ w : LatticeExpr R A ι, w.eval U = S := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.inf w w', rfl⟩
    | sup _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.sup w w', rfl⟩
    | map t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.map t w, rfl⟩
    | comap t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.comap t w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ h h' => exact .inf h h'
    | sup _ _ h h' => exact .sup h h'
    | map t _ h => exact .map t h
    | comap t _ h => exact .comap t h

open PresentationTheory in
private theorem LatticeExpr.exists_rankPresentation {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) : ∃ d : RankPresentation R (Option A) ι,
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by simp [LatticeExpr.eval, RankPresentation.eval_gen]⟩
  | bot ι => exact ⟨.map_const_bot ι, fun M U => by simp [LatticeExpr.eval, RankPresentation.eval_bot2]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.infComap 1 d', fun M U => by simp [LatticeExpr.eval, RankPresentation.eval_interComap, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.sup2 d', fun M U => by simp [LatticeExpr.eval, RankPresentation.eval_sup, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, fun M U => by simp [LatticeExpr.eval, RankPresentation.eval_map2, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(RankPresentation.pow none _).infComap t d, fun M U => by
      simp [LatticeExpr.eval, RankPresentation.eval_interComap, RankPresentation.eval_pow2, hd]⟩

open PresentationTheory in
private theorem BlockExpr.exists_rankPresentation {ι : Type} [Fintype ι] (e : BlockExpr R A ι) : ∃ d : RankPresentation R A ι, d.IsRightInvertible ∧
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, RankPresentation.gen_rightInvertible a, fun M U => by simp [BlockExpr.eval, RankPresentation.eval_gen]⟩
  | blockSum _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.blockSum d', o.blockSum o', fun M U => by simp [BlockExpr.eval, RankPresentation.eval_blockSum, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (isRightInvertible_iff_surjective.1 ht), fun M U => by
      simp [BlockExpr.eval, RankPresentation.eval_map2, hd]⟩
  | infComap t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.infComap t d', o.infComap t o', fun M U => by
      simp [BlockExpr.eval, RankPresentation.eval_interComap, hd, hd']⟩

theorem LatticeExpr.exists_gaussian_dim {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
        w.eval U = (SubmoduleModel.Sub.stack (fun j => (a j).elim ⊤ U) ⊓ SubmoduleModel.Sub.comap2 k ⊥).map p := by
  obtain ⟨d, hd⟩ := LatticeExpr.exists_rankPresentation.{u} w
  obtain ⟨n, m, a, k, p, -, h⟩ := PresentationTheory.RankPresentation.exists_normal_form.{u} d
  exact ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem BlockExpr.exists_gaussian_dim {ι : Type} [Fintype ι] (e : BlockExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      IsRightInvertible (Matrix.fromRows k p) ∧ ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
        e.eval U = (SubmoduleModel.Sub.stack (fun j => U (a j)) ⊓ SubmoduleModel.Sub.comap2 k ⊥).map p := by
  obtain ⟨d, hd, he⟩ := BlockExpr.exists_rankPresentation.{u} e
  obtain ⟨n, m, a, k, p, ho, h⟩ := PresentationTheory.RankPresentation.exists_normal_form.{u} d
  exact ⟨n, m, a, k, p, isRightInvertible_iff_surjective.2 (ho hd), fun M U => (he M U).trans (h M U)⟩

theorem LatticeExpr.exists_dim_formula {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : FiniteRankModel.{u} R) (U : A → M.Sub Unit), FiniteRankModel.size2 (M := M) (w.eval U) =
        FiniteRankModel.size2 (M := M) (SubmoduleModel.Sub.columnImageSpan v fun j => (a j).elim ⊤ U) -
          FiniteRankModel.size2 (M := M) (SubmoduleModel.Sub.columnImageSpan v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := LatticeExpr.exists_gaussian_dim.{u} w
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h M.toSubmoduleModel U, PresentationTheory.dim_map_inf_ker_eq_dim_sub, SubmoduleModel.Sub.stack_map_eq_combine, SubmoduleModel.Sub.stack_map_eq_combine]
theorem LatticeExpr.tendsto_eval_dim {I : Type*} (l : Filter I) (M : I → FiniteRankModel.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : FiniteRankModel.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => FiniteRankModel.size2 (M := M i) (SubmoduleModel.Sub.columnImageSpan v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (FiniteRankModel.size2 (M := N) (SubmoduleModel.Sub.columnImageSpan v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) :
    Tendsto (fun i => FiniteRankModel.size2 (M := M i) (w.eval (U i))) l (𝓝 (FiniteRankModel.size2 (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := LatticeExpr.exists_dim_formula.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)

private theorem dist_inf_le {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊓ b) (a' ⊓ b') ≤ ValuedLattice.dist2 a a' + ValuedLattice.dist2 b b' := by
  have h := ValuedLattice.valDist_inf_le b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ValuedLattice.valDist_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ValuedLattice.valDist_inf_le a a' b]
private theorem dist_sup_le {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊔ b) (a' ⊔ b') ≤ ValuedLattice.dist2 a a' + ValuedLattice.dist2 b b' := by
  have h := ValuedLattice.valDist_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ValuedLattice.valDist_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ValuedLattice.valDist_sup_le a a' b]

theorem LatticeExpr.exists_list_dist_bound {ι : Type} [Fintype ι] (w : LatticeExpr R A ι) : ∃ (l : List A), ∀ (M : FiniteRankModel.{u} R)
    (U V : A → M.Sub Unit), ValuedLattice.dist2 (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => ValuedLattice.dist2 (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [LatticeExpr.eval]⟩
  | bot ι => exact ⟨[], fun M U V => by simp [LatticeExpr.eval, ValuedLattice.valDist_self]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (dist_inf_le _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | sup _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (dist_sup_le _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | map t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (FiniteRankModel.dist_map_le2 t _ _).trans (hl M U V)⟩
  | comap t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (FiniteRankModel.dist_comap_le t _ _).trans (hl M U V)⟩
theorem exists_int_matrix_combine {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : SubmoduleModel.{u} ℚ) (U : κ → M.Sub Unit), SubmoduleModel.Sub.columnImageSpan v U = SubmoduleModel.Sub.columnImageSpan (intMatrixCast ℚ v') U := by
  have hz : ∀ j i, ∃ z : ℤ, (z : ℚ) = (∏ j', ((v j' i).den : ℚ)) * v j i := fun j i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j' => (v j' i).den) (Finset.mem_univ j)
    refine ⟨c * (v j i).num, ?_⟩
    rw [← Nat.cast_prod, hc]
    push_cast
    linear_combination (-(c : ℚ)) * Rat.mul_den_eq_num (v j i)
  choose z hz using hz
  refine ⟨Matrix.of z, fun M U => Finset.sup_congr rfl fun i _ => ?_⟩
  have hd : IsUnit (∏ j', ((v j' i).den : ℚ)) :=
    isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (v j i).den_nz)
  rw [SubmoduleModel.Sub.mapVector, SubmoduleModel.Sub.mapVector, ← SubmoduleModel.Sub.map_smul_of_isUnit hd]
  congr 1; ext j u; simp [hz]

namespace MeasuredLattice
variable (N : MeasuredLattice.{u} R)
private theorem map_mem_of_rightInvertible {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : IsRightInvertible t)
    {S : N.toSubmoduleModel.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := isRightInvertible_iff_mul_eq_one.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem eval_mem2 {U : A → N.toSubmoduleModel.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : BlockExpr R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | blockSum _ _ h h' => exact N.isClosed2 _ h _ h'
  | map t ht _ h => exact map_mem_of_rightInvertible N ht h
  | infComap t _ _ h h' => exact N.inf_comap_int_mem t _ h _ h'
theorem combine_mem {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (hWitness : IsRightInvertible v)
    {U : κ → N.toSubmoduleModel.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : SubmoduleModel.Sub.columnImageSpan v U ∈ N.L ρ := by
  rw [SubmoduleModel.Sub.combine_eq_stack_map]
  refine map_mem_of_rightInvertible N ?_ (iInf_comap_mem hU)
  obtain ⟨s, hs⟩ := hWitness
  refine ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ p : Unit × κ, v j p.2 * s p.2 j' = ∑ i, v j i * s i j'
  rw [Fintype.sum_prod_type]; simp
def GeneralPosition2 (U : A → N.toSubmoduleModel.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : BlockExpr R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end MeasuredLattice

theorem BlockExpr.volume_eval_eq_sub {ι : Type} [Fintype ι] (e : BlockExpr R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      IsRightInvertible v ∧ IsRightInvertible v' ∧ ∀ (N : MeasuredLattice.{u} R) (U : A → N.toSubmoduleModel.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.volume3 (e.eval U) = N.volume3 (SubmoduleModel.Sub.columnImageSpan v fun j => U (a j)) - N.volume3 (SubmoduleModel.Sub.columnImageSpan v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, ho, h⟩ := BlockExpr.exists_gaussian_dim.{u} e
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), ho.remove_unit_factor, ho.of_fromRows.remove_unit_factor, fun N U hU => ?_⟩
  have hS := MeasuredLattice.combine_mem N ho.remove_unit_factor fun j => hU (a j)
  rw [← SubmoduleModel.Sub.stack_map_eq_combine] at hS
  rw [h N.toSubmoduleModel U, PresentationTheory.volume_ker_map_eq_sub N _ k p hS, SubmoduleModel.Sub.stack_map_eq_combine,
    SubmoduleModel.Sub.stack_map_eq_combine]
theorem BlockExpr.volume_eval_scale (N N' : MeasuredLattice.{u} R) (U : A → N.toSubmoduleModel.Sub Unit) (U' : A → N'.toSubmoduleModel.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), IsRightInvertible v →
      N'.volume3 (SubmoduleModel.Sub.columnImageSpan v fun j => U' (a j)) = c * N.volume3 (SubmoduleModel.Sub.columnImageSpan v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : BlockExpr R A ι) : N'.volume3 (e.eval U') = c * N.volume3 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : BlockExpr R A ι, N'.volume3 (f.eval U') = c * N.volume3 (f.eval U) := fun f => by
    obtain ⟨n, m, a, v, v', hWitness, hv', hf⟩ := BlockExpr.volume_eval_eq_sub.{u} f
    rw [hf N U hU, hf N' U' hU', h v a hWitness, h v' a hv', mul_sub]
  have r : ∀ (N : MeasuredLattice.{u} R) (V : A → N.toSubmoduleModel.Sub Unit), (∀ a, V a ∈ N.L Unit) →
      N.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (N.volume3 (e.eval V) - N.volume3 ((BlockExpr.infComap 1 e e').eval V)) := fun N V hV => by
    simp only [BlockExpr.eval, SubmoduleModel.Sub.comap_one]
    exact MeasuredLattice.rel_eq_ofReal ⟨_, N.eval_mem2 hV e⟩ ⟨_, N.eval_mem2 hV e'⟩
  refine ⟨key e, ?_⟩
  rw [r N' U' hU', r N U hU, key, key, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

end AuxiliaryTheory
