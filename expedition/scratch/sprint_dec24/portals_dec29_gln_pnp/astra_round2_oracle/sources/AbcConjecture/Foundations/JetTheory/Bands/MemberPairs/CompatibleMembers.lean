module

public import AbcConjecture.Foundations.JetTheory.Bands.Member
public import AbcConjecture.Foundations.JetTheory.Bands.MemberPairs.LinearAlgebra
import AbcConjecture.Foundations.Preliminaries.ConeSums.FourPointSums
import AbcConjecture.Foundations.Preliminaries.Filtrations.ParallelSets
import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.MemberPairs
open HCone Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteLengthSystem.{0} K}
variable {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N} {X Y : Member a}

theorem fil_smul {G : Type} [Group G] (a : Act G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.fil g (t • x) = t • a.fil g x := mapFiltration_smul₃ _ _ t x
theorem fil_box {G : Type} [Group G] (a : Act G M) (g : G) (x y : M.F) :
    a.fil g (x ⊞₂ y) = a.fil g x ⊞₂ a.fil g y := mapFiltration_box₂ _ _ x y
theorem continuous_fil {G : Type} [Group G] (a : Act G M) (g : G) : Continuous (a.fil g) :=
  (isometry_mapFiltration₃ _ _).continuous

theorem exists_fil {v : Vec p} {φ : Form p} (hφ : FinForm p φ) (h : φ v ≠ 0) :
    ∃ g : FinitaryGL p, ∀ X : Member a, X.F v = a.fil g (X.f 0) ∧ X.H φ = a.fil g (X.h 0) := by
  obtain ⟨g, hv, hg⟩ := exists_grading hφ h
  refine ⟨g, fun X => ⟨by rw [X.F_g g _ (e_ne_zero 0), hv], ?_⟩⟩
  rw [X.H_g g _ (finForm_eStar 0), ← X.H_smul _ φ (inv_ne_zero h), ← hg]

theorem eStar_e_ne (i : ℕ) : eStar p i (e p i) ≠ 0 := by simp
theorem opp_at (X : Member a) (i : ℕ) : Fil.Opp (X.f i) (X.h i) := X.opp' (finForm_eStar i) (eStar_e_ne i)
theorem keeps_f (h : Compat X Y) (i j : ℕ) : Y.KeepsAt i (X.f j) :=
  h.keepsF (finForm_eStar i) (eStar_e_ne i) (e_ne_zero j) <|
    (eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem keeps_h (h : Compat X Y) (i j : ℕ) : Y.KeepsAt i (X.h j) :=
  h.keepsH (finForm_eStar i) (eStar_e_ne i) (finForm_eStar j) <|
    (eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem inner_f_h_eq_zero_of_ne (h : Compat X Y) {i j : ℕ} (hij : i ≠ j) : ip (X.f i) (Y.h j) = 0 := by
  rw [h.inner_line_hyperplane (finForm_eStar j) (e_ne_zero i), ite_eq_left (by simp [hij.symm])]
theorem inner_h_f_of_ne (h : Compat X Y) {i j : ℕ} (hij : i ≠ j) : ip (X.h i) (Y.f j) = 0 := by
  rw [coneInner_comm, inner_f_h_eq_zero_of_ne h.symm hij.symm]
theorem inner_f_f_of_ne (h : Compat X Y) {i j : ℕ} (hij : i ≠ j) : ip (X.f i) (Y.f j) = 0 := by
  have := (opp_at Y j).inner_eq_neg_inner (keeps_f h j i)
  rw [inner_f_h_eq_zero_of_ne h hij] at this
  exact neg_eq_zero.1 this.symm
theorem inner_h_h_eq_zero_of_ne (h : Compat X Y) {i j : ℕ} (hij : i ≠ j) : ip (X.h i) (Y.h j) = 0 := by
  rw [(opp_at Y j).inner_eq_neg_inner (keeps_h h j i), inner_h_f_of_ne h hij, neg_zero]

section Two
variable {L : Type*} [RkLat L] {n n' m m' x y : Fil L} (hn : Fil.Opp n n') (hm : Fil.Opp m m')
  (mn : Fil.Keeps m m' n) (nx : Fil.Keeps n n' x) (ny : Fil.Keeps n n' y) (mx : Fil.Keeps m m' x)
  (my : Fil.Keeps m m' y)
include hn hm mn nx ny mx my
theorem box_interchange : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [box_comm n x, box_comm m y, box_comm (n ⊞₂ m),
    Par.box_box_comm hn hm (hn.par nx) (hn.par ny) (hm.par mx) (hm.par my) (hm.par mn)]
theorem inner_box_box_eq_zero (h₁ : ip n x = 0) (h₂ : ip n y = 0) (h₃ : ip m x = 0) (h₄ : ip m y = 0) :
    ip (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [coneInner_comm, hm.inner_box_of_keeps mn (hm.keeps_box mx my), coneInner_comm _ n, coneInner_comm _ m, hn.inner_box_left_of_keeps nx ny,
    hm.inner_box_left_of_keeps mx my, h₁, h₂, h₃, h₄]
  simp
end Two

theorem interchange_line_line (h : Compat X Y) {u v : Vec p} {φ : Form p} (hφ : FinForm p φ) (hu : φ u ≠ 0) (hv : v ≠ 0)
    (h₀ : φ v = 0) : (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) :=
  box_interchange (X.opp' hφ hu) (Y.opp' hφ hu)
    (h.keepsF hφ hu (fun e => hu (by simp [e])) (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.compatible_self.keepsF hφ hu hv (.inl h₀)) (h.symm.keepsF hφ hu hv (.inl h₀)) (h.keepsF hφ hu hv (.inl h₀))
    (Y.compatible_self.keepsF hφ hu hv (.inl h₀))
theorem interchange_hyperplane_hyperplane (h : Compat X Y) {u : Vec p} {φ ψ : Form p} (hφ : FinForm p φ) (hu : φ u ≠ 0)
    (hψ : FinForm p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) :=
  box_interchange (X.opp' hφ hu).symm (Y.opp' hφ hu).symm
    (h.keepsH hφ hu hφ (.inr ⟨1, (one_smul _ _).symm⟩)).symm
    (X.compatible_self.keepsH hφ hu hψ (.inl h₀)).symm (h.symm.keepsH hφ hu hψ (.inl h₀)).symm
    (h.keepsH hφ hu hψ (.inl h₀)).symm (Y.compatible_self.keepsH hφ hu hψ (.inl h₀)).symm
theorem interchange_line_hyperplane (h : Compat X Y) {u : Vec p} {ψ : Form p} (hu : u ≠ 0) (hψ : FinForm p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := exists_eStar_ne hu
  have hφ := finForm_eStar (p := p) i
  exact box_interchange (X.opp' hφ hi) (Y.opp' hφ hi) (h.keepsF hφ hi hu (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.compatible_self.keepsH hφ hi hψ (.inl h₀)) (h.symm.keepsH hφ hi hψ (.inl h₀)) (h.keepsH hφ hi hψ (.inl h₀))
    (Y.compatible_self.keepsH hφ hi hψ (.inl h₀))

theorem dist_h (h : Compat X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.opp.dist_eq Y.opp (keeps_h h 0 0) (keeps_f h.symm 0 0)

section Degen
variable (d : EDegen a b) (hX : Fil.Opp (d.fil (X.f 0)) (d.fil (X.h 0)))
include hX
theorem degen_opp {v : Vec p} {φ : Form p} (hφ : FinForm p φ) (h : φ v ≠ 0) :
    Fil.Opp (d.fil (X.F v)) (d.fil (X.H φ)) := by
  obtain ⟨g, hg⟩ := exists_fil (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.fil_act, d.fil_act]
  exact (opp_mapFiltration_iff _ _).2 hX
theorem degen_box_F {v : Vec p} {φ : Form p} (hφ : FinForm p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : Fil.Keeps (X.F v) (X.H φ) z) : d.fil (z ⊞₂ X.F v) = d.fil z ⊞₂ d.fil (X.F v) :=
  degen_box d.toDegen (degen_keeps d.toDegen (degen_opp d hX hφ h) hz).2.1.le
theorem degen_box_H {v : Vec p} {φ : Form p} (hφ : FinForm p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : Fil.Keeps (X.F v) (X.H φ) z) : d.fil (z ⊞₂ X.H φ) = d.fil z ⊞₂ d.fil (X.H φ) :=
  degen_box d.toDegen (degen_keeps d.toDegen (degen_opp d hX hφ h) hz).2.2.le
end Degen

section Lim
variable {S : ℕ → Member a}
theorem exists_tendsto_F {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : Vec p} (hv : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : Member a, X.f 0 = x → X.F v = y := by
  obtain ⟨i, hi⟩ := exists_eStar_ne hv
  obtain ⟨g, hg⟩ := exists_fil (a := a) (finForm_eStar i) hi
  refine ⟨a.fil g x, ?_, fun X e => by rw [(hg X).1, e]⟩
  simpa only [(hg _).1, Function.comp_def] using ((continuous_fil a g).tendsto x).comp h
theorem exists_tendsto_H {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : Form p} (hφ : FinForm p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : Member a, X.h 0 = x → X.H φ = y := by
  obtain ⟨v, hv⟩ := exists_apply_ne hφ
  obtain ⟨g, hg⟩ := exists_fil (a := a) hφ hv
  refine ⟨a.fil g x, ?_, fun X e => by rw [(hg X).2, e]⟩
  simpa only [(hg _).2, Function.comp_def] using ((continuous_fil a g).tendsto x).comp h
theorem compatible_of_tendsto (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, Compat (S n) Y) : Compat X Y := by
  obtain ⟨y, hy, ey⟩ := exists_tendsto_F hf (e_ne_zero 1)
  obtain ⟨z, hz, ez⟩ := exists_tendsto_H hh (finForm_eStar 1)
  rw [← ey X rfl] at hy
  rw [← ez X rfl] at hz
  have cl := Y.opp.cconv_keeps.closed
  exact ⟨cl.mem_of_tendsto hf (.of_forall fun n => (h n).1), cl.mem_of_tendsto hh (.of_forall fun n => (h n).2.1),
    cl.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1), cl.mem_of_tendsto hz (.of_forall fun n => (h n).2.2.2)⟩
end Lim
section Cont
variable {E : Type*} [MetricSpace E] [HCone E] {x y : ℕ → E} {x' y' : E}
theorem tendsto_inner_of_tendsto (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => ip (x n) (y n)) atTop (𝓝 (ip x' y')) := by
  simpa only [Function.comp_def] using (continuous_coneInner.tendsto (x', y')).comp (hx.prodMk_nhds hy)
theorem inner_eq_zero_of_tendsto (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) (h : ∀ n, ip (x n) (y n) = 0) :
    ip x' y' = 0 := tendsto_nhds_unique (tendsto_inner_of_tendsto hx hy) (by simpa only [h] using tendsto_const_nhds)
theorem tendsto_box [Hadamard E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (continuous_box.tendsto (x', y')).comp (hx.prodMk_nhds hy)
end Cont

end AbcFoundations.JetTheory.MemberPairs
