module

public import AbcConjecture.Foundations.Places.Tags.Norms.Expressions
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Distance

@[expose] public section

open Filter Topology
open scoped ENNReal AbcFoundations.LenDist
noncomputable section
namespace AbcFoundations
universe u
open PP PP.Sub

namespace FormalExpr
variable {R : Type} [CommRing R] {A : Type} {M : Len.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def graph (U V : A → M.toPP.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toPP.Sub ι × M.toPP.Sub ι) :=
  closure (Set.range fun e : FormalExpr R A ι => (e.eval U, e.eval V))

def cl (U : A → M.toPP.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toPP.Sub ι) := {S | (S, S) ∈ graph U U ι}

def Isom (U V : A → M.toPP.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : FormalExpr R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toPP.Sub Unit} {S S' T T' : M.toPP.Sub ι} {B B' : M.toPP.Sub κ}

theorem eval_mem_graph (e : FormalExpr R A ι) : (e.eval U, e.eval V) ∈ graph U V ι := subset_closure ⟨e, rfl⟩

theorem pow_mem_graph (a : A) : ((U a).pow ι, (V a).pow ι) ∈ graph U V ι := by
  obtain ⟨e, he⟩ := exists_pow.{u} (R := R) a ι
  simpa only [he] using e.eval_mem_graph (U := U) (V := V)

theorem mem_graph_iff : (S, S') ∈ graph U V ι ↔ ∃ e : ℕ → FormalExpr R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [graph, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem oplus_mem_graph (h : (S, S') ∈ graph U V ι) (h' : (B, B') ∈ graph U V κ) :
    (S.oplus B, S'.oplus B') ∈ graph U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := mem_graph_iff.1 h
  obtain ⟨e', h₁', h₂'⟩ := mem_graph_iff.1 h'
  exact mem_graph_iff.2 ⟨fun n => (e n).oplus (e' n), LenDist.tendsto_oplus h₁ h₁', LenDist.tendsto_oplus h₂ h₂'⟩

theorem map_mem_graph {t : Matrix κ ι R} (ht : Onto t) (h : (S, S') ∈ graph U V ι) :
    (S.map t, S'.map t) ∈ graph U V κ := by
  obtain ⟨e, h₁, h₂⟩ := mem_graph_iff.1 h
  exact mem_graph_iff.2 ⟨fun n => (e n).map t ht, LenDist.tendsto_map t h₁, LenDist.tendsto_map t h₂⟩

theorem inf_comap_mem_graph (t : Matrix κ ι R) (h : (S, S') ∈ graph U V ι) (h' : (B, B') ∈ graph U V κ) :
    (S ⊓ B.comap t, S' ⊓ B'.comap t) ∈ graph U V ι := by
  obtain ⟨e, h₁, h₂⟩ := mem_graph_iff.1 h
  obtain ⟨e', h₁', h₂'⟩ := mem_graph_iff.1 h'
  exact mem_graph_iff.2 ⟨fun n => .infComap t (e n) (e' n),
    LenDist.tendsto_inf h₁ (LenDist.tendsto_comap t h₁'), LenDist.tendsto_inf h₂ (LenDist.tendsto_comap t h₂')⟩

theorem map_sup_mem_graph (t : Matrix κ ι R) (h : (S, S') ∈ graph U V ι) (h' : (B, B') ∈ graph U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ graph U V κ := by
  classical
  simpa only [map_fromCols, Sub.map_one] using map_mem_graph (onto_fromCols_one t) (oplus_mem_graph h h')

theorem comap_mem_graph [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (hts : t * s = 1)
    (h : (S, S') ∈ graph U V ι) : (S.comap s, S'.comap s) ∈ graph U V κ := by
  have hle : ∀ X : M.toPP.Sub ι, X.map t ⊓ X.comap s = X.comap s := fun X => inf_eq_right.2 <| by
    rw [← Sub.map_one (X.comap s), ← hts, ← Sub.map_map]
    exact map_mono t (map_comap_le s X)
  simpa only [hle] using inf_comap_mem_graph s (map_mem_graph (onto_iff_exists_mul.2 ⟨s, hts⟩) h) h

theorem sup_mem_graph (h : (S, S') ∈ graph U V ι) (h' : (T, T') ∈ graph U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ graph U V ι := by
  classical
  simpa only [Sub.map_one] using map_sup_mem_graph 1 h h'

theorem inf_mem_graph (h : (S, S') ∈ graph U V ι) (h' : (T, T') ∈ graph U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ graph U V ι := by
  classical
  simpa only [Sub.comap_one] using inf_comap_mem_graph 1 h h'

theorem le_of_mem_graph (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ graph U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.eval_le_eval hUV) LenDist.isClosed_le h

theorem mem_cl_iff : S ∈ cl U ι ↔ ∃ e : ℕ → FormalExpr R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [cl, Set.mem_ofPred_eq, mem_graph_iff, and_self]

theorem isClosed_cl : IsClosed (cl U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem snd_mem_cl {f : A → A} (h : (S, S') ∈ graph V (U ∘ f) ι) : S' ∈ cl U ι :=
  let ⟨e, _, h₂⟩ := mem_graph_iff.1 h
  mem_cl_iff.2 ⟨fun n => (e n).mapAtoms f, by simpa only [eval_mapAtoms] using h₂⟩

theorem exists_edist_lt (h : S ∈ cl U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : FormalExpr R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := mem_cl_iff.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace Isom

theorem rel_eq (hI : Isom U V) (h : (S, S') ∈ graph U V ι) (h' : (T, T') ∈ graph U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := mem_graph_iff.1 h
  obtain ⟨e', h₁', h₂'⟩ := mem_graph_iff.1 h'
  exact tendsto_nhds_unique (LenDist.tendsto_rel h₂ h₂')
    ((LenDist.tendsto_rel h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem edist_eq (hI : Isom U V) (h : (S, S') ∈ graph U V ι) (h' : (T, T') ∈ graph U V ι) :
    edist S' T' = edist S T := by
  rw [LenDist.edist_def, LenDist.edist_def, hI.rel_eq h h', hI.rel_eq h' h]

theorem le_iff (hI : Isom U V) (h : (S, S') ∈ graph U V ι) (h' : (T, T') ∈ graph U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.rel_eq h h' ▸ M.rel_of_le hle), fun hle => M.strict (hI.rel_eq h h' ▸ M.rel_of_le hle)⟩

theorem unique (hI : Isom U V) (h : (S, S') ∈ graph U V ι) (h' : (S, T') ∈ graph U V ι) : S' = T' :=
  le_antisymm ((hI.le_iff h h').2 le_rfl) ((hI.le_iff h' h).2 le_rfl)

theorem exists_mem_graph (hI : Isom U V) (h : S ∈ cl U ι) : ∃ S', (S, S') ∈ graph U V ι := by
  obtain ⟨e, he⟩ := mem_cl_iff.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.edist_eq (eval_mem_graph _) (eval_mem_graph _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', mem_graph_iff.2 ⟨e, he, hS'⟩⟩

theorem comp_mem_graph (hI : Isom U V) {f : A → A} {S'' : M.toPP.Sub ι} (h : (S, S') ∈ graph U (U ∘ f) ι)
    (h' : (S', S'') ∈ graph U V ι) : (S, S'') ∈ graph U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := mem_graph_iff.1 h
  refine mem_graph_iff.2 ⟨e, h₁, ?_⟩
  simp only [← eval_mapAtoms] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.edist_eq (eval_mem_graph _) h'] using h₂
end Isom
end FormalExpr

end AbcFoundations
