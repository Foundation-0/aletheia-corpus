module

public import AbcConjecture.Foundations.JetTheory.Bands.ExchangeableSequences
public import AbcConjecture.Foundations.JetTheory.Bands.FinitaryGroup
import AbcConjecture.Foundations.JetTheory.Bands.FrameMeans.Frame
import AbcConjecture.Foundations.JetTheory.Bands.FrameMeans.Mean
import AbcConjecture.Foundations.Preliminaries.ConeSums.FourPointSums
import AbcConjecture.Foundations.Preliminaries.Filtrations.ParallelSets
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteLengthSystem.{0} K}
structure Member (a : Act (FinitaryGL p) M) where
  F : Vec p → M.F
  H : Form p → M.F
  F_g : ∀ (g : FinitaryGL p) d, d ≠ 0 → a.fil g (F d) = F (g.1 d)
  H_g : ∀ (g : FinitaryGL p) φ, FinForm p φ → a.fil g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).mean = 0
  opp : Fil.Opp (F (e p 0)) (H (eStar p 0))
  inner_F_F_eq_zero : ip (F (e p 0)) (F (e p 1)) = 0
  inner_F_H_eq_zero : ip (F (e p 0)) (H (eStar p 1)) = 0
  inner_H_H_eq_zero : ip (H (eStar p 0)) (H (eStar p 1)) = 0
  flatF : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  flatH : H (eStar p 0 + eStar p 1) ⊞₂ H (eStar p 1) = H (eStar p 0) ⊞₂ H (eStar p 1)
structure Half (a : Act (FinitaryGL p) M) where
  F : Vec p → M.F
  F_g : ∀ (g : FinitaryGL p) d, d ≠ 0 → a.fil g (F d) = F (g.1 d)
  F_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).mean = 0
  inner_F_F_eq_zero : ip (F (e p 0)) (F (e p 1)) = 0
  flatF : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
namespace Member
abbrev f (X : Member a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : Member a) (i : ℕ) : M.F := X.H (eStar p i)
abbrev KeepsAt (X : Member a) (i : ℕ) (z : M.F) : Prop := Fil.Keeps (X.f i) (X.h i) z
def Eqv (X Y : Member a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def Compat (X Y : Member a) : Prop :=
  Y.KeepsAt 0 (X.f 0) ∧ Y.KeepsAt 0 (X.h 0) ∧ Y.KeepsAt 0 (X.f 1) ∧ Y.KeepsAt 0 (X.h 1)
def leg (X : Member a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (vecAt s) ⊞₂ X.H (formAt s))
abbrev ipL (X Y : Member a) : ℝ := ip (X.f 0) (Y.f 0)
def V (X : Member a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : Member a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : Member a}

section Move
open FrameMeans
variable {u v : Vec p} {φ ψ : Form p}
private theorem fil_f (X : Member a) (g : FinitaryGL p) (i : ℕ) : a.fil g (X.f i) = X.F (g.1 (e p i)) :=
  X.F_g g _ (e_ne_zero i)
private theorem fil_h (X : Member a) (g : FinitaryGL p) (i : ℕ) : a.fil g (X.h i) = X.H (coact g (eStar p i)) :=
  X.H_g g _ (finForm_eStar i)
private structure Moves (a : Act (FinitaryGL p) M) (g : FinitaryGL p) (u v : Vec p) (φ ψ : Form p) : Prop where
  f₀ : ∀ X : Member a, X.F u = a.fil g (X.f 0)
  f₁ : ∀ X : Member a, X.F v = a.fil g (X.f 1)
  h₀ : ∀ X : Member a, X.H φ = a.fil g (X.h 0)
  h₁ : ∀ X : Member a, X.H ψ = a.fil g (X.h 1)
private theorem exists_moves (a : Act (FinitaryGL p) M) (h : Fr u v φ ψ) : ∃ g, Moves a g u v φ ψ := by
  have normed : Fr u v ((φ u)⁻¹ • φ) ((ψ v)⁻¹ • ψ) :=
    ⟨h.fin₁.smul (inv_ne_zero h.ne₁), h.fin₂.smul (inv_ne_zero h.ne₂), by simp [h.ne₁], by simp [h.ne₂],
      by simp [h.eq₁], by simp [h.eq₂]⟩
  obtain ⟨g, e₀, e₁, s₀, s₁⟩ := normed.exists_g (by simp [h.ne₁]) (by simp [h.ne₂])
  exact ⟨g, fun X => by rw [fil_f, e₀], fun X => by rw [fil_f, e₁],
    fun X => by rw [fil_h, s₀, X.H_smul _ _ (inv_ne_zero h.ne₁)],
    fun X => by rw [fil_h, s₁, X.H_smul _ _ (inv_ne_zero h.ne₂)]⟩
private theorem inner_finitaryGL_fil (g : FinitaryGL p) (x y : M.F) : ip (a.fil g x) (a.fil g y) = ip x y := inner_mapFiltration₂ _ _ x y
private theorem fil_keeps (g : FinitaryGL p) {x y z : M.F} (h : Fil.Keeps x y z) :
    Fil.Keeps (a.fil g x) (a.fil g y) (a.fil g z) := (keeps_mapFiltration_iff _ _).2 h
private theorem moves_of_ne (a : Act (FinitaryGL p) M) (hu : u ≠ 0) : ∃ g, ∀ X : Member a, X.F u = a.fil g (X.f 0) := by
  obtain ⟨_, _, _, fr⟩ := exists_fr_of_ne hu
  exact (exists_moves a fr).imp fun _ m => m.f₀
private theorem moves_of_fin (a : Act (FinitaryGL p) M) (hφ : FinForm p φ) :
    ∃ g, ∀ X : Member a, X.H φ = a.fil g (X.h 0) := by
  obtain ⟨_, _, _, fr⟩ := exists_fr_of_fin hφ
  exact (exists_moves a fr).imp fun _ m => m.h₀
private theorem moves_of_pair (a : Act (FinitaryGL p) M) (hφ : FinForm p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : Member a, X.F u = a.fil g (X.f 0) ∧ X.H φ = a.fil g (X.h 0) := by
  obtain ⟨_, _, fr⟩ := exists_fr_of_pair hφ h
  exact (exists_moves a fr).imp fun _ m X => ⟨m.f₀ X, m.h₀ X⟩
end Move
open FrameMeans

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, m⟩ := moves_of_ne a hd
  rw [m, m, h.1]
theorem Eqv.H (h : Eqv X Y) {φ} (hφ : FinForm p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, m⟩ := moves_of_fin a hφ
  rw [m, m, h.2]
theorem opp' (X : Member a) {d φ} (hφ : FinForm p φ) (h : φ d ≠ 0) : Fil.Opp (X.F d) (X.H φ) := by
  obtain ⟨g, m⟩ := moves_of_pair a hφ h
  rw [(m X).1, (m X).2]
  exact (opp_mapFiltration_iff _ _).2 X.opp
theorem mean_F (X : Member a) {d} (hd : d ≠ 0) : (X.F d).mean = 0 := by
  obtain ⟨g, m⟩ := moves_of_ne a hd
  rw [m]
  exact (mean_mapFiltration₂ _ _ _).trans X.mean
theorem mean_H (X : Member a) {φ} (hφ : FinForm p φ) : (X.H φ).mean = 0 := by
  obtain ⟨d, hd⟩ := exists_vec_ne hφ
  rw [(X.opp' hφ hd).mean, X.mean_F fun e => hd (by simp [e]), neg_zero]
theorem nrm_F (X : Member a) {d} (hd : d ≠ 0) : nrm (X.F d) = nrm (X.f 0) := by
  obtain ⟨g, m⟩ := moves_of_ne a hd
  rw [m]
  exact norm_mapFiltration₂ _ _ _
theorem nrm_H (X : Member a) {φ} (hφ : FinForm p φ) : nrm (X.H φ) = nrm (X.f 0) := by
  obtain ⟨d, hd⟩ := exists_vec_ne hφ
  rw [(X.opp' hφ hd).nrm_eq, X.nrm_F fun e => hd (by simp [e])]

private theorem moves_swap (a : Act (FinitaryGL p) M) : ∃ g, Moves a g (e p 1) (e p 0) (eStar p 1) (eStar p 0) :=
  exists_moves a (fr_e one_ne_zero)
private theorem inner_f_one_h_zero (X : Member a) : ip (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, m⟩ := moves_swap a
  rw [f, h, m.f₀, m.h₁, inner_finitaryGL_fil, X.inner_F_H_eq_zero]
theorem compatible_self (X : Member a) : Compat X X :=
  ⟨X.opp.keeps_left, X.opp.keeps_right,
    (X.opp.keeps_iff _).2 (by rw [coneInner_comm _ (X.F _), X.inner_F_F_eq_zero, X.inner_f_one_h_zero, add_zero]),
    (X.opp.keeps_iff _).2 (by rw [coneInner_comm _ (X.F _), X.inner_F_H_eq_zero, coneInner_comm, X.inner_H_H_eq_zero, add_zero])⟩
private theorem Compat.keeps_fr (h : Compat X Y) {u v φ ψ} (fr : Fr u v φ ψ) :
    Fil.Keeps (Y.F u) (Y.H φ) (X.F u) ∧ Fil.Keeps (Y.F u) (Y.H φ) (X.H φ) ∧
      Fil.Keeps (Y.F u) (Y.H φ) (X.F v) ∧ Fil.Keeps (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, m⟩ := exists_moves a fr
  simp only [m.f₀, m.f₁, m.h₀, m.h₁]
  exact ⟨fil_keeps g h.1, fil_keeps g h.2.1, fil_keeps g h.2.2.1, fil_keeps g h.2.2.2⟩
theorem Compat.symm (h : Compat X Y) : Compat Y X := by
  have near := keeps_symm X.opp Y.opp h.1 h.2.1
  have swapped := h.keeps_fr (fr_e one_ne_zero)
  have far := keeps_symm X.opp (Y.opp' (finForm_eStar 1) (by simp)) swapped.2.2.1 swapped.2.2.2
  exact ⟨near.1, near.2, far.1, far.2⟩
theorem Compat.congr {X' Y'} (h : Compat X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Compat X' Y' := by
  have f₁ : X.f 1 = X'.f 1 := hX.F (e_ne_zero 1)
  have h₁ : X.h 1 = X'.h 1 := hX.H (finForm_eStar 1)
  rw [Compat, KeepsAt, KeepsAt, KeepsAt, KeepsAt, ← hX.1, ← hX.2, ← hY.1, ← hY.2, ← f₁, ← h₁]
  exact h
theorem Compat.keepsF (h : Compat X Y) {d φ v} (hφ : FinForm p φ) (hd : φ d ≠ 0) (hv : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : Fil.Keeps (Y.F d) (Y.H φ) (X.F v) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exists_fr_of_vec hφ hd hv hf
    exact (h.keeps_fr fr).2.2.1
  · obtain ⟨_, _, fr⟩ := exists_fr_of_pair hφ hd
    rw [X.F_smul c d (left_ne_zero_of_smul hv)]
    exact (h.keeps_fr fr).1
theorem Compat.keepsH (h : Compat X Y) {d φ ψ} (hφ : FinForm p φ) (hd : φ d ≠ 0) (hψ : FinForm p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : Fil.Keeps (Y.F d) (Y.H φ) (X.H ψ) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exists_fr_of_form hφ hd hψ hf
    exact (h.keeps_fr fr).2.2.2
  · obtain ⟨_, _, fr⟩ := exists_fr_of_pair hφ hd
    rw [X.H_smul c φ (left_ne_zero_of_smul hψ.1)]
    exact (h.keeps_fr fr).2.1
theorem norm_iteratedBox_f_h_sq (X : Member a) (ι : ℕ ↪ ℕ) (n) :
    nrm (iteratedBox (fun i => X.f (ι i)) n) ^ 2 = nrm (X.f 0) ^ 2 * n ∧
      nrm (iteratedBox (fun i => X.h (ι i)) n) ^ 2 = nrm (X.f 0) ^ 2 * n := by
  have opp : ∀ i, Fil.Opp (X.f (ι i)) (X.h (ι i)) := fun i => X.opp' (finForm_eStar _) (by simp)
  have fr : ∀ {i k}, i < k → Fr (e p (ι k)) (e p (ι i)) (eStar p (ι k)) (eStar p (ι i)) :=
    fun hik => fr_e (ι.injective.ne hik.ne')
  refine ⟨norm_iteratedBox_sq_of_orthogonal opp (fun i => X.nrm_F (e_ne_zero _)) (fun i k hik => ?_) n,
    norm_iteratedBox_sq_of_orthogonal (fun i => (opp i).symm) (fun i => X.nrm_H (finForm_eStar _)) (fun i k hik => ?_) n⟩
  · obtain ⟨g, m⟩ := exists_moves a (fr hik)
    exact ⟨(opp k).par (X.compatible_self.keeps_fr (fr hik)).2.2.1, by rw [f, f, m.f₀, m.f₁, inner_finitaryGL_fil, X.inner_F_F_eq_zero]⟩
  · obtain ⟨g, m⟩ := exists_moves a (fr hik)
    exact ⟨((opp k).par (X.compatible_self.keeps_fr (fr hik)).2.2.2).symm, by rw [h, h, m.h₀, m.h₁, inner_finitaryGL_fil, X.inner_H_H_eq_zero]⟩

private theorem inner_far_ends_nonpos (X Y : Member a) : (ip (X.f 1) (Y.f 0) ≤ 0 ∧ ip (X.f 1) (Y.h 0) ≤ 0) ∧
    ip (X.h 1) (Y.f 0) ≤ 0 ∧ ip (X.h 1) (Y.h 0) ≤ 0 := by
  choose g m using fun i : ℕ => exists_moves a (fr_e (p := p) (Nat.succ_ne_zero i).symm)
  have lines := fun n => (X.norm_iteratedBox_f_h_sq shE n).1.le
  have hyps := fun n => (X.norm_iteratedBox_f_h_sq shE n).2.le
  refine ⟨⟨nonpos_of_norm_partialSum_sq_le (ξ := Y.f 0) lines fun i => ?_, nonpos_of_norm_partialSum_sq_le (ξ := Y.h 0) lines fun i => ?_⟩,
    nonpos_of_norm_partialSum_sq_le (ξ := Y.f 0) hyps fun i => ?_, nonpos_of_norm_partialSum_sq_le (ξ := Y.h 0) hyps fun i => ?_⟩
  · rw [← inner_finitaryGL_fil (g i), ← (m i).f₁, ← (m i).f₀]; rfl
  · rw [← inner_finitaryGL_fil (g i), ← (m i).f₁, ← (m i).h₀]; rfl
  · rw [← inner_finitaryGL_fil (g i), ← (m i).h₁, ← (m i).f₀]; rfl
  · rw [← inner_finitaryGL_fil (g i), ← (m i).h₁, ← (m i).h₀]; rfl
private structure Table (X Y : Member a) (u v : Vec p) (φ ψ : Form p) : Prop where
  FF : ip (X.F u) (Y.F u) = ipL X Y
  InnerFH : ip (X.F u) (Y.H φ) = -ipL X Y
  HF : ip (X.H φ) (Y.F u) = -ipL X Y
  HH : ip (X.H φ) (Y.H φ) = ipL X Y
  FF' : ip (X.F v) (Y.F u) = 0
  FH' : ip (X.F v) (Y.H φ) = 0
  HF' : ip (X.H ψ) (Y.F u) = 0
  HH' : ip (X.H ψ) (Y.H φ) = 0
private theorem Compat.table (h : Compat X Y) {u v φ ψ} (fr : Fr u v φ ψ) : Table X Y u v φ ψ := by
  obtain ⟨g, m⟩ := exists_moves a fr
  obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := inner_far_ends_nonpos X Y
  have k₁ := (Y.opp.keeps_iff _).1 h.1
  have k₂ := (Y.opp.keeps_iff _).1 h.2.1
  have k₃ := (Y.opp.keeps_iff _).1 h.2.2.1
  have k₄ := (Y.opp.keeps_iff _).1 h.2.2.2
  have k₅ := (X.opp.keeps_iff _).1 h.symm.1
  rw [coneInner_comm _ (X.F _), coneInner_comm _ (X.H _)] at k₅
  constructor <;> simp only [m.f₀, m.f₁, m.h₀, m.h₁, inner_finitaryGL_fil] <;> linarith
theorem Compat.inner_line_line (h : Compat X Y) {d} (hd : d ≠ 0) : ip (X.F d) (Y.F d) = ipL X Y := by
  obtain ⟨_, _, _, fr⟩ := exists_fr_of_ne hd
  exact (h.table fr).FF
theorem Compat.inner_hyperplane_hyperplane (h : Compat X Y) {φ} (hφ : FinForm p φ) : ip (X.H φ) (Y.H φ) = ipL X Y := by
  obtain ⟨_, _, _, fr⟩ := exists_fr_of_fin hφ
  exact (h.table fr).HH
theorem Compat.inner_line_hyperplane (h : Compat X Y) {d φ} (hφ : FinForm p φ) (hd : d ≠ 0) :
    ip (X.F d) (Y.H φ) = if φ d = 0 then 0 else -ipL X Y := by
  split_ifs with h₀
  · obtain ⟨_, _, fr⟩ := exists_fr_of_zero hφ hd h₀
    exact (h.table fr).FH'
  · obtain ⟨_, _, fr⟩ := exists_fr_of_pair hφ h₀
    exact (h.table fr).InnerFH
theorem Compat.orthF (h : Compat X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    ip (X.F u) (Y.F v) = 0 := by
  obtain ⟨_, _, fr, -⟩ := exists_fr_of_vecs huv
  exact (h.table fr.symm).FF'
theorem Compat.inner_hyperplane_eq_zero_of_linearIndependent (h : Compat X Y) {φ ψ} (hφ : FinForm p φ) (hψ : FinForm p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : ip (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨_, _, fr, -⟩ := exists_fr_of_forms hφ hψ huv
  exact (h.table fr.symm).HH'
private theorem fil_box (g : FinitaryGL p) (x y : M.F) : a.fil g (x ⊞₂ y) = a.fil g x ⊞₂ a.fil g y := mapFiltration_box₂ _ _ x y
theorem line_box_line_eq_of_span_eq (X : Member a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' := by
  refine plane_eq (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => box_comm _ _)
    (fun c u v hc => by rw [X.F_smul c u hc]) (fun u _ v _ huv => ?_) trivial trivial h hs
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := exists_fr_of_vecs huv
  obtain ⟨g, rfl, rfl, -⟩ := fr.exists_g h₁ h₂
  have ne : e p 0 + e p 1 ≠ 0 := fun e => by simpa using congrArg (eStar p 0) e
  rw [← map_add, ← X.F_g g _ ne, ← fil_f, ← fil_f, ← fil_box, ← fil_box, X.flatF]
theorem hyperplane_box_hyperplane_eq_of_span_eq (X : Member a) {u v u' v'} (hu : FinForm p u) (hv : FinForm p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' := by
  refine plane_eq (P := finForms p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => box_comm _ _)
    (fun c u v hc => by rw [X.H_smul c u hc]) (fun φ hφ ψ hψ huv => ?_) hu.2 hv.2 h hs
  obtain ⟨u, v, fr, h₁, h₂⟩ := exists_fr_of_forms ⟨huv.ne_zero 0, hφ⟩ ⟨huv.ne_zero 1, hψ⟩ huv
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.exists_g h₁ h₂
  have fin : FinForm p (eStar p 0 + eStar p 1) := ⟨fun e => by simpa using LinearMap.congr_fun e (JetTheory.e p 0),
    (finForms p).add_mem (finForm_eStar 0).2 (finForm_eStar 1).2⟩
  rw [← LinearMap.add_comp, ← X.H_g g _ fin, ← fil_h, ← fil_h, ← fil_box, ← fil_box, X.flatH]
private theorem opp_sum (X : Member a) {u v φ ψ} (fr : Fr u v φ ψ) :
    Fil.Opp (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, Fil.Keeps (X.F u) (X.H φ) z → Fil.Keeps (X.F v) (X.H ψ) z →
      Fil.Keeps (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have o₁ := X.opp' fr.fin₁ fr.ne₁
  have o₂ := X.opp' fr.fin₂ fr.ne₂
  obtain ⟨k₁, k₂⟩ := (X.compatible_self.keeps_fr fr.symm).2.2
  exact ⟨o₂.box o₁ k₁ k₂, fun z h₁ h₂ => o₂.box_keeps o₁ k₁ k₂ h₂ h₁⟩
theorem opp_V (X : Member a) : Fil.Opp X.V X.V' := (X.opp_sum (fr_e zero_ne_one)).1
theorem inner_indicator_eq_zero (X : Member a) {χ : Form p} (hχ : χ = 0 ∨ FinForm p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → FinForm p ψ → ψ v ≠ 0 → Fil.KeepsSub (X.F v) (X.H ψ) S) {v ψ} (hv : χ v = 0)
    (hψ : FinForm p ψ) (h' : ψ v ≠ 0) : ip (Fil.ind S) (X.F v) = 0 ∧ ip (Fil.ind S) (X.H ψ) = 0 := by
  obtain ⟨N, hN⟩ := exists_far hχ hψ h'
  have far : ∀ i, ip (Fil.ind S) (X.f (i + N)) = ip (Fil.ind S) (X.F v) ∧
      ip (Fil.ind S) (X.h (i + N)) = -ip (Fil.ind S) (X.F v) := fun i => by
    obtain ⟨hn, ψ', fin, n₁, n₂⟩ := hN (i + N) (Nat.le_add_left N i)
    have k₁ : _ + _ = _ := h v ψ' hv fin n₁
    have k₂ : _ + _ = _ := h _ ψ' hn fin n₂
    have k₃ : _ + _ = _ := h _ _ hn (finForm_eStar (i + N)) (by simp)
    constructor <;> linarith
  have le := nonpos_of_norm_partialSum_sq_le (ξ := Fil.ind S) (fun n => (X.norm_iteratedBox_f_h_sq (addRightEmbedding N) n).1.le)
    fun i => ((coneInner_comm _ _).trans (far i).1).ge
  have ge := nonpos_of_norm_partialSum_sq_le (ξ := Fil.ind S) (fun n => (X.norm_iteratedBox_f_h_sq (addRightEmbedding N) n).2.le)
    fun i => ((coneInner_comm _ _).trans (far i).2).ge
  have k : _ + _ = _ := h v ψ hv hψ h'
  constructor <;> linarith

theorem leg_opp (X : Member a) {s t} (h : s ≠ t) : Fil.Opp (X.leg s) (X.leg t) := by
  have fr := fr_node h
  obtain ⟨k₁, k₂⟩ := (X.compatible_self.keeps_fr fr.symm).2.2
  have := (X.opp' fr.fin₂ fr.ne₂).symm.box (X.opp' fr.fin₁ fr.ne₁) k₁.symm k₂.symm
  rw [box_comm (X.H _)] at this
  exact this.smul _
private theorem Compat.inner_line_box_hyperplane (h : Compat X Y) {u v φ ψ} (fr : Fr u v φ ψ) :
    ip (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * ipL X Y ∧ ip (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2 * ipL X Y) := by
  have oX := X.opp' fr.fin₂ fr.ne₂
  have oY₁ := Y.opp' fr.fin₁ fr.ne₁
  have oY₂ := Y.opp' fr.fin₂ fr.ne₂
  have kXX := (oX.par (X.compatible_self.keeps_fr fr.symm).2.2.1).symm
  obtain ⟨kXY₁, kXY₂, kXY₃, kXY₄⟩ := h.symm.keeps_fr fr.symm
  have t := h.table fr
  have t' := h.table fr.symm
  constructor
  · rw [Par.inner_box_box₂ oX.symm oY₂.symm kXX (oX.par kXY₃).symm (oX.par kXY₂).symm
      (oY₂.par (h.keeps_fr fr.symm).2.2.1).symm (oY₂.par (Y.compatible_self.keeps_fr fr.symm).2.2.1).symm
      (oY₂.par (h.keeps_fr fr.symm).2.1).symm, t.FF, t.HF', t'.FH', t'.HH]
    ring
  · rw [Par.inner_box_box₂ oX.symm oY₁.symm kXX (oX.par kXY₁).symm (oX.par kXY₄).symm
      (oY₁.par (h.keeps_fr fr).1).symm (oY₁.par (Y.compatible_self.keeps_fr fr).2.2.1).symm
      (oY₁.par (h.keeps_fr fr).2.2.2).symm, t'.FF', t'.HF, t.InnerFH, t.HH']
    ring
private theorem exists_node (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : Member a,
    X.V = X.F (vecAt s) ⊞₂ X.F (vecAt t) ∧ X.V' = X.H (formAt t) ⊞₂ X.H (formAt s) := by
  have fr : Fr (e p 0) (e p 1) (eStar p 0) (eStar p 1) := fr_e zero_ne_one
  have fin : ∀ (c : ZMod p) (X : Member a), X.V = X.F (vecAt c) ⊞₂ X.F (vecAt OnePoint.infty) ∧
      X.V' = X.H (formAt OnePoint.infty) ⊞₂ X.H (formAt c) := fun c X =>
    ⟨X.line_box_line_eq_of_span_eq fr.indep (span_vecAt c), X.hyperplane_box_hyperplane_eq_of_span_eq fr.fin₁ fr.fin₂ fr.indep' (span_formAt c)⟩
  induction s using OnePoint.rec with
  | infty => exact ⟨_, OnePoint.infty_ne_coe 0, fun X =>
      ⟨(fin 0 X).1.trans (box_comm _ _), (fin 0 X).2.trans (box_comm _ _)⟩⟩
  | coe c => exact ⟨_, OnePoint.coe_ne_infty c, fin c⟩
theorem Compat.inner_leg_leg_eq_ite (h : Compat X Y) (s t) [Decidable (s = t)] :
    ip (X.leg s) (Y.leg t) = if s = t then ipL X Y / 2 else -ipL X Y / 2 := by
  rw [leg, leg, coneInner_smul_smul]
  split_ifs with hst
  · obtain ⟨t', ht', -⟩ := exists_node (a := a) s
    rw [← hst, (h.inner_line_box_hyperplane (fr_node ht')).1]
    push_cast
    ring
  · rw [(h.inner_line_box_hyperplane (fr_node hst)).2]
    push_cast
    ring
theorem Compat.keeps_leg (h : Compat X Y) {s t} (hst : s ≠ t) :
    Fil.Keeps (Y.leg s) (Y.leg t) (X.leg s) ∧ Fil.Keeps (Y.leg s) (Y.leg t) (X.leg t) := by
  classical
  simp only [(Y.leg_opp hst).keeps_iff, h.inner_leg_leg_eq_ite, hst, hst.symm, ↓reduceIte]
  constructor <;> ring
theorem Compat.V_keeps_leg (h : Compat X Y) (s) : Fil.Keeps Y.V Y.V' (X.leg s) ∧
    Fil.Keeps Y.V Y.V' (X.F (vecAt s)) ∧ Fil.Keeps Y.V Y.V' (X.H (formAt s)) := by
  obtain ⟨t, hst, hV⟩ := exists_node (a := a) s
  have fr := fr_node hst
  have kF := (Y.opp_sum fr).2 _ (h.keeps_fr fr).1 (h.keeps_fr fr.symm).2.2.1
  have kH := (Y.opp_sum fr).2 _ (h.keeps_fr fr).2.2.2 (h.keeps_fr fr.symm).2.1
  rw [← (hV Y).1, ← (hV Y).2] at kF kH
  exact ⟨Y.opp_V.keeps_smul (Y.opp_V.keeps_box kF kH) _, kF, kH⟩
private theorem half_box_self (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [smul_box, smul_box_smul, add_halves, one_smul]
theorem leg_box_V (X : Member a) (s) : X.leg s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (vecAt s) ∧
    X.leg s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (formAt s) := by
  obtain ⟨t, hst, hV⟩ := exists_node (a := a) s
  have fr := fr_node hst
  have o₁ := X.opp' fr.fin₁ fr.ne₁
  have o₂ := X.opp' fr.fin₂ fr.ne₂
  have k₁ := o₁.par (X.compatible_self.keeps_fr fr).2.2.2
  have k₂ := (o₂.par (X.compatible_self.keeps_fr fr.symm).2.2.1).symm
  constructor
  · rw [leg, ← smul_box, (hV X).1, Par.box_box_cancel o₂.symm k₂ k₂, half_box_self]
  · rw [leg, ← smul_box, (hV X).2, box_comm (X.F _), box_comm (X.H (formAt t)), Par.box_box_cancel o₁ k₁ k₁,
      half_box_self]
theorem Eqv.leg (h : Eqv X Y) (s) : X.leg s = Y.leg s := by
  rw [Member.leg, Member.leg, h.F (vecAt_ne_zero s), h.H (finForm_formAt s)]
private theorem fil_smul (g : FinitaryGL p) (t : ℝ≥0) (x : M.F) : a.fil g (t • x) = t • a.fil g x := mapFiltration_smul₃ _ _ t x
private theorem swap_legs (X : Member a) {m : ℕ} (hm : m ≠ 0) :
    a.fil (finitarySwap p 1 m) (X.leg (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h m ⊞₂ X.f 0) ∧
      a.fil (finitarySwap p 1 m) (X.leg OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f m ⊞₂ X.h 0) := by
  have zero : X.leg (0 : ZMod p) = (1 / 2 : ℝ≥0) • (X.h 1 ⊞₂ X.f 0) := by
    change _ • (X.F (e p 0 + (0 : ZMod p) • e p 1) ⊞₂ X.H ((0 : ZMod p) • eStar p 0 - eStar p 1)) = _
    rw [box_comm, zero_smul, zero_smul, add_zero, zero_sub, ← neg_one_smul (ZMod p),
      X.H_smul _ _ (neg_ne_zero.2 one_ne_zero)]
  have infty : X.leg OnePoint.infty = (1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0) := rfl
  simp only [zero, infty, fil_smul, fil_box, fil_f, fil_h, finitarySwap, finitaryPerm_basis, coact_finitaryPerm_dualBasis, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne zero_ne_one hm.symm, and_self]
theorem tendsto_legs (X : Member a) (n : ℕ) :
    Tendsto (indMean fun l => a.fil (finitarySwap p 1 (l + n + 1)) (X.leg (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (indMean fun l => a.fil (finitarySwap p 1 (l + n + 1)) (X.leg OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  have kept := fun l => (X.compatible_self.keeps_fr (fr_e (l + n).succ_ne_zero.symm)).2.2
  have sums := X.norm_iteratedBox_f_h_sq (addRightEmbedding (n + 1))
  simp only [fun l => (X.swap_legs (l + n).succ_ne_zero).1, fun l => (X.swap_legs (l + n).succ_ne_zero).2]
  exact ⟨tendsto_indMean_box X.opp (fun l => X.opp.par (kept l).2) (fun k => (sums k).2) _,
    tendsto_indMean_box X.opp.symm (fun l => (X.opp.par (kept l).1).symm) (fun k => (sums k).1) _⟩
end Member

end AbcFoundations.JetTheory
