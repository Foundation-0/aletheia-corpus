module

public import AbcConjecture.Foundations.Places.Tags.Norms.Graph
public import AbcConjecture.Foundations.Places.Tags.Defs

@[expose] public section

open Filter Topology
open scoped ENNReal AbcFoundations.LenDist
noncomputable section
namespace AbcFoundations
universe u
open PP PP.Sub FormalExpr

structure Atoms {R : Type} [CommRing R] (M : Len.{u} R) (A : Type) where
  U : A → M.toPP.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, Isom U (U ∘ σ s)
  σ_add : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  σ_zero : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  rel_o : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace Atoms
variable {R : Type} [CommRing R] {M : Len.{u} R} {A : Type} (X : Atoms M A) {ι κ : Type} [Fintype ι] [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toPP.Sub ι) where
  carrier := cl X.U ι
  supClosed' _ h _ h' := sup_mem_graph h h'
  infClosed' _ h _ h' := inf_mem_graph h h'

def shiftFun (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).exists_mem_graph S.2).choose, snd_mem_cl ((X.isom s).exists_mem_graph S.2).choose_spec⟩

theorem shiftFun_mem (s : ℝ) (S : X.L ι) : (S.1, (X.shiftFun s S).1) ∈ graph X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).exists_mem_graph S.2).choose_spec

theorem shiftFun_eq {s : ℝ} {S : X.L ι} {S' : M.toPP.Sub ι} (h : (S.1, S') ∈ graph X.U (X.U ∘ X.σ s) ι) :
    (X.shiftFun s S).1 = S' := (X.isom s).unique (X.shiftFun_mem s S) h

theorem shiftFun_add (s t : ℝ) (S : X.L ι) : X.shiftFun (s + t) S = X.shiftFun s (X.shiftFun t S) := by
  refine Subtype.ext (X.shiftFun_eq ?_)
  rw [show X.U ∘ X.σ (s + t) = (X.U ∘ X.σ s) ∘ X.σ t from funext (X.σ_add s t)]
  exact (X.isom s).comp_mem_graph (X.shiftFun_mem t S) (X.shiftFun_mem s _)

theorem shiftFun_zero (S : X.L ι) : X.shiftFun 0 S = S := by
  refine Subtype.ext (X.shiftFun_eq ?_)
  rw [show X.U ∘ X.σ 0 = X.U from funext X.σ_zero]
  exact S.2

def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.shiftFun s
  invFun := X.shiftFun (-s)
  left_inv S := by rw [← shiftFun_add, neg_add_cancel, shiftFun_zero]
  right_inv S := by rw [← shiftFun_add, add_neg_cancel, shiftFun_zero]
  map_rel_iff' := (X.isom s).le_iff (X.shiftFun_mem s _) (X.shiftFun_mem s _)

theorem shiftFun_pow (s : ℝ) (a : A) :
    (X.shiftFun s ⟨(X.U a).pow ι, pow_mem_graph a⟩).1 = (X.U (X.σ s a)).pow ι := X.shiftFun_eq (pow_mem_graph a)

theorem fin_of_mem {S : M.toPP.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := exists_edist_lt hS zero_lt_one
  have he' : edist S (e.eval X.U) ≠ ∞ := (he.trans ENNReal.one_lt_top).ne
  rw [← e.eval_const]
  constructor
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top he' (LenDist.rel_le_edist _ _),
      e.rel_eval_ne_top fun a => (X.fin a).1⟩) (M.rel_triangle _ _ _)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e.rel_eval_ne_top fun a => (X.fin a).2,
      ne_top_of_le_ne_top he' (LenDist.rel_le_edist' _ _)⟩) (M.rel_triangle _ _ _)

theorem rel_shift_o {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.rel_pow_pow, X.rel_o s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]

def normSys : NormSys.{u} R where
  toLen := M
  o := X.U X.o
  L := X.L
  o_mem _ _ := pow_mem_graph X.o
  fin _ h := X.fin_of_mem h
  inf_comap_mem t _ h _ h' := inf_comap_mem_graph t h h'
  map_sup_mem t _ h _ h' := map_sup_mem_graph t h h'
  map_mem' _ s hts :=
    ⟨fun _ h => map_mem_graph (onto_iff_exists_mul.2 ⟨s, hts⟩) h, fun _ h => comap_mem_graph hts h⟩
  oplus_mem' _ h _ h' := oplus_mem_graph h h'
  closed _ _ h hlim := isClosed_cl.mem_of_tendsto (LenDist.tendsto_iff.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.shiftFun_add s t
  shift_rel s _ _ S T := (X.isom s).rel_eq (X.shiftFun_mem s S) (X.shiftFun_mem s T)
  shift_o s _ _ hs :=
    ⟨le_of_mem_graph (X.chain s hs) (X.shiftFun_mem s ⟨_, pow_mem_graph X.o⟩),
      (congrArg (M.rel · _) (X.shiftFun_pow s X.o)).trans (X.rel_shift_o hs)⟩
  shift_map s _ _ _ _ t S B := X.shiftFun_eq (map_sup_mem_graph t (X.shiftFun_mem s S) (X.shiftFun_mem s B))
  shift_comap s _ _ _ _ t S B := X.shiftFun_eq (inf_comap_mem_graph t (X.shiftFun_mem s S) (X.shiftFun_mem s B))
  shift_split r _ _ _ _ _ _ s hts S :=
    ⟨X.shiftFun_eq (map_mem_graph (onto_iff_exists_mul.2 ⟨s, hts⟩) (X.shiftFun_mem r S)),
      X.shiftFun_eq (comap_mem_graph hts (X.shiftFun_mem r S))⟩
  shift_oplus r _ _ _ _ S B := X.shiftFun_eq (oplus_mem_graph (X.shiftFun_mem r S) (X.shiftFun_mem r B))

theorem shiftedLatticePow_eq (φ : ℝ) (ι : Type) [Fintype ι] : X.normSys.shiftedStandardLattice φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.shiftFun_pow (-φ) X.o

theorem gen : X.normSys.Gen X.U :=
  ⟨fun a => eval_mem_graph (.gen a), fun _ _ _ hS _ hε => exists_edist_lt hS hε⟩

theorem shift_atom (s : ℝ) (a : A) (h : X.U a ∈ X.normSys.L Unit) :
    (X.normSys.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := X.shiftFun_eq (eval_mem_graph (.gen a))

theorem near_of_mem {α : Type} {l : Filter α} {V V' : α → M.toPP.Sub Unit}
    (h : ∀ a, M.Near l (fun _ => X.U a) V) (h' : ∀ a, M.Near l V' fun _ => X.U a) {S : M.toPP.Sub ι}
    (hS : S ∈ X.L ι) : Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := exists_edist_lt hS (ENNReal.half_pos hε.ne')
  have hlim : Tendsto (fun x => M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) l (𝓝 0) := by
    simpa only [eval_const, add_zero] using Tendsto.add (e.near_eval (V := fun x _ => V x) h)
      (e.near_eval (U := fun x _ => V' x) h')
  refine (ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε.ne')).mono fun x hx => ?_
  calc _ ≤ M.rel S (e.eval X.U) + M.rel (e.eval X.U) ((V x).pow ι) +
        (M.rel ((V' x).pow ι) (e.eval X.U) + M.rel (e.eval X.U) S) :=
        add_le_add (M.rel_triangle _ _ _) (M.rel_triangle _ _ _)
    _ = edist S (e.eval X.U) + (M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) := by
        rw [LenDist.edist_def]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add he.le hx
    _ = ε := ENNReal.add_halves ε

theorem tame (h : ∀ a, M.Near atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.Near atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.normSys.Tame where
  chain s hs _ _ S := le_of_mem_graph (X.chain s hs) (X.shiftFun_mem s S)
  tails S hS := by
    simp only [shiftedLatticePow_eq, neg_neg]
    exact X.near_of_mem h h' hS
end Atoms

end AbcFoundations
