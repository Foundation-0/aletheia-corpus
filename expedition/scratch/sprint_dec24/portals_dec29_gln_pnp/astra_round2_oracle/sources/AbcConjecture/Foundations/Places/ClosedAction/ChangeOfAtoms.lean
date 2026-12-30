module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
public import AbcConjecture.Foundations.Places.Tags.Norms.Graph

@[expose] public section

open Filter Topology
open scoped ENNReal AbcFoundations.LenDist
noncomputable section
namespace AbcFoundations.AtomChange
open Closed FormalExpr

variable {T : Closed} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

theorem window_mem_L (φ : ℝ) (hS : S ∈ T.C ι) : T.win φ S ∈ T.L ι := T.window_mem φ S hS

theorem window_window₂ {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.win φ (T.win φ' S) = T.win φ S := by
  rw [win, win, win, sup_assoc, sup_eq_right.2 (uniformizerPow_anti h o_mem_C)]

theorem window_sup₂ (φ : ℝ) (S X : T.Sub ι) : T.win φ (S ⊔ X) = T.win φ S ⊔ T.win φ X := sup_sup_distrib_right _ _ _

theorem window_map₂ (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.win φ (S.map t) = (T.win φ S).map t ⊔ T.pw φ (T.o.pow κ) := by
  have le : (T.pw φ (T.o.pow ι)).map t ≤ T.pw φ (T.o.pow κ) := by
    rw [← uniformizerPow_map φ t o_mem_C]
    exact (uniformizerPow_le_uniformizerPow_iff φ (T.map_mem'' t _ o_mem_C) o_mem_C).2 (PP.Sub.map_pow_le t _)
  rw [win, win, PP.Sub.map_sup, sup_assoc, sup_eq_right.2 le]

theorem window_oplus (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.win φ (S.oplus B) = (T.win φ S).oplus (T.win φ B) := by
  rw [win, win, win, PP.Sub.oplus_sup, PP.Sub.pow_sum, piPow_oplus φ o_mem_C o_mem_C]

theorem window_uniformizerPow (φ t : ℝ) (hS : S ∈ T.C ι) : T.win φ (T.pw t S) = T.pw t (T.win (φ - t) S) := T.power_sup_power t φ S hS

theorem mem_L_of_tendsto (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → FormalExpr ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
  T.closed _ S (fun n => T.toNormSys.eval_mem hU (e n)) (LenDist.tendsto_iff.1 h)

theorem mem_cl_of_gen (gen : T.toNormSys.Gen U) (hS : S ∈ T.L ι) : S ∈ cl (M := T.toLen) U ι := by
  choose e he using fun n : ℕ => gen.2 ι S hS (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine mem_cl_iff.2 ⟨e, LenDist.tendsto_iff.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le

theorem eval_uniformizerPow (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : FormalExpr ℤ A ι) :
    (e.eval fun a => T.pw t (U a)) = T.pw t (e.eval U) := by
  have mem : ∀ {ι : Type} [Fintype ι] (e : FormalExpr ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.L_le _ (T.toNormSys.eval_mem hU e)
  induction e with
  | gen a => rfl
  | oplus e e' ih ih' => rw [eval, eval, ih, ih', piPow_oplus t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, uniformizerPow_map t p (mem e)]
  | infComap p e e' ih ih' => rw [eval, eval, ih, ih', piPow_inf_comap t p (mem e) (mem e')]

theorem tendsto_eval_uniformizerPow (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → FormalExpr ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.pw t (U a)) atTop (𝓝 (T.pw t S)) := by
  have hS := T.L_le _ (mem_L_of_tendsto hU h)
  refine LenDist.tendsto_iff.2 ((LenDist.tendsto_iff.1 h).congr fun n => ?_)
  have he := T.L_le _ (T.toNormSys.eval_mem hU (e n))
  rw [eval_uniformizerPow hU, rel_uniformizerPow_eq_rel t he hS, rel_uniformizerPow_eq_rel t hS he]

variable (U V) in
structure Change : Prop where
  gen : T.toNormSys.Gen U
  mem : ∀ a, V a ∈ T.L Unit
  isom : Isom (M := T.toLen) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.pw t (U a) ∧ V a' = T.pw t (V a)

namespace Change
variable (c : Change U V)
include c

theorem exists_mem_graph (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ graph (M := T.toLen) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_mem_graph (mem_cl_of_gen c.gen hS)
  obtain ⟨e, -, he⟩ := mem_graph_iff.1 h
  exact ⟨S', mem_L_of_tendsto c.mem he, h⟩

theorem o_mem_graph : (T.o.pow ι, T.o.pow ι) ∈ graph (M := T.toLen) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using pow_mem_graph (M := T.toLen) (ι := ι) (U := U) (V := V) a

theorem piPow_mem_graph (t : ℝ) (h : (S, S') ∈ graph (M := T.toLen) U V ι) :
    (T.pw t S, T.pw t S') ∈ graph (M := T.toLen) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := mem_graph_iff.1 h
  refine mem_graph_iff.2 ⟨fun n => (e n).mapAtoms σ, ?_, ?_⟩
  · simpa only [eval_mapAtoms, Function.comp_def, hU] using tendsto_eval_uniformizerPow c.gen.1 t h₁
  · simpa only [eval_mapAtoms, Function.comp_def, hV] using tendsto_eval_uniformizerPow c.mem t h₂

theorem window_mem_graph (φ : ℝ) (h : (S, S') ∈ graph (M := T.toLen) U V ι) :
    (T.win φ S, T.win φ S') ∈ graph (M := T.toLen) U V ι := sup_mem_graph h (c.piPow_mem_graph φ c.o_mem_graph)
end Change

variable (U V) in
structure ClosedWindowCorrespondence (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  win : ∀ φ, (T.win φ S, T.win φ S') ∈ graph (M := T.toLen) U V ι

namespace ClosedWindowCorrespondence

theorem refl (gen : T.toNormSys.Gen U) (hS : S ∈ T.C ι) : ClosedWindowCorrespondence U U S S :=
  ⟨hS, hS, fun φ => mem_cl_of_gen gen (window_mem_L φ hS)⟩

theorem sup (h : ClosedWindowCorrespondence U V S S') (h' : ClosedWindowCorrespondence U V X X') : ClosedWindowCorrespondence U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [window_sup₂, window_sup₂]
    exact sup_mem_graph (h.win φ) (h'.win φ)⟩

theorem oplus (h : ClosedWindowCorrespondence U V S S') (h' : ClosedWindowCorrespondence U V B B') : ClosedWindowCorrespondence U V (S.oplus B) (S'.oplus B') :=
  ⟨T.oplus_mem'' _ h.left _ h'.left, T.oplus_mem'' _ h.right _ h'.right, fun φ => by
    rw [window_oplus, window_oplus]
    exact oplus_mem_graph (h.win φ) (h'.win φ)⟩
end ClosedWindowCorrespondence

namespace Change
variable (c : Change U V)
include c

theorem correspondence_of_mem_graph (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : (S, S') ∈ graph (M := T.toLen) U V ι) :
    ClosedWindowCorrespondence U V S S' := ⟨hS, hS', fun φ => c.window_mem_graph φ h⟩

theorem correspondence_atom (a : A) : ClosedWindowCorrespondence U V (U a) (V a) :=
  c.correspondence_of_mem_graph (T.L_le _ (c.gen.1 a)) (T.L_le _ (c.mem a)) (eval_mem_graph (.gen a))

theorem closedWindowCorrespondence_integers : ClosedWindowCorrespondence U V (T.o.pow ι) (T.o.pow ι) := c.correspondence_of_mem_graph o_mem_C o_mem_C c.o_mem_graph

theorem exists_closedWindowCorrespondence (hS : S ∈ T.C ι) : ∃ S', ClosedWindowCorrespondence U V S S' := by
  choose W mem hW using fun n : ℕ => c.exists_mem_graph (window_mem_L n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.window_mem_graph n (hW (n + 1))
    rw [window_window₂ (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.unique (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.window_mem_graph φ (hW ⌈φ⌉₊)
  rwa [← e, ← win, window_window₂ (Nat.le_ceil φ), window_window₂ (Nat.le_ceil φ)] at h

theorem rel_eq (h : ClosedWindowCorrespondence U V S S') (h' : ClosedWindowCorrespondence U V X X') : T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (tendsto_rel_window_of_closed h.right h'.right)
    ((tendsto_rel_window_of_closed h.left h'.left).congr fun φ => (c.isom.rel_eq (h.win φ) (h'.win φ)).symm)

theorem le_iff (h : ClosedWindowCorrespondence U V S S') (h' : ClosedWindowCorrespondence U V X X') : S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.rel_eq h h' ▸ T.rel_of_le le), fun le => T.strict (c.rel_eq h h' ▸ T.rel_of_le le)⟩

theorem unique (h : ClosedWindowCorrespondence U V S S') (h' : ClosedWindowCorrespondence U V S X') : S' = X' :=
  le_antisymm ((c.le_iff h h').2 le_rfl) ((c.le_iff h' h).2 le_rfl)

theorem closedWindowCorrespondence_map (t : Matrix κ ι ℤ) (h : ClosedWindowCorrespondence U V S S') : ClosedWindowCorrespondence U V (S.map t) (S'.map t) :=
  ⟨T.map_mem'' t _ h.left, T.map_mem'' t _ h.right, fun φ => by
    rw [window_map₂, window_map₂]
    exact map_sup_mem_graph t (h.win φ) (c.piPow_mem_graph φ c.o_mem_graph)⟩

theorem correspondence_piPow (t : ℝ) (h : ClosedWindowCorrespondence U V S S') : ClosedWindowCorrespondence U V (T.pw t S) (T.pw t S') :=
  ⟨T.power_mem_aux t _ h.left, T.power_mem_aux t _ h.right, fun φ => by
    rw [window_uniformizerPow φ t h.left, window_uniformizerPow φ t h.right]
    exact c.piPow_mem_graph t (h.win _)⟩

theorem correspondence_comp {f : A → A} {S'' : T.Sub ι} (h : ClosedWindowCorrespondence U (U ∘ f) S S') (h' : ClosedWindowCorrespondence U V S' S'') :
    ClosedWindowCorrespondence U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.comp_mem_graph (h.win φ) (h'.win φ)⟩

theorem correspondence_inf_comap (onto : ∀ Y' ∈ T.C ι, ∃ Y, ClosedWindowCorrespondence U V Y Y') (t : Matrix κ ι ℤ) (h : ClosedWindowCorrespondence U V S S')
    (h' : ClosedWindowCorrespondence U V B B') : ClosedWindowCorrespondence U V (S ⊓ B.comap t) (S' ⊓ B'.comap t) := by
  have key : ∀ {Y Y' : T.Sub ι}, ClosedWindowCorrespondence U V Y Y' → (Y' ≤ S' ⊓ B'.comap t ↔ Y ≤ S ⊓ B.comap t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← PP.Sub.map_le_iff, ← PP.Sub.map_le_iff, c.le_iff hY h,
      c.le_iff (c.closedWindowCorrespondence_map t hY) h']
  obtain ⟨Y, hY⟩ := onto _ (T.inf_comap t _ h.right _ h'.right)
  obtain ⟨Z', hZ⟩ := c.exists_closedWindowCorrespondence (T.inf_comap t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.le_iff hZ hY).1 ((key hZ).2 le_rfl))]

open Classical in
def app (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.exists_closedWindowCorrespondence h).choose else S

theorem correspondence_app (hS : S ∈ T.C ι) : ClosedWindowCorrespondence U V S (c.app S) := by
  rw [app, dite_eq_left hS]
  exact (c.exists_closedWindowCorrespondence hS).choose_spec

theorem app_eq (h : ClosedWindowCorrespondence U V S S') : c.app S = S' := c.unique (c.correspondence_app h.left) h
end Change

end AbcFoundations.AtomChange
