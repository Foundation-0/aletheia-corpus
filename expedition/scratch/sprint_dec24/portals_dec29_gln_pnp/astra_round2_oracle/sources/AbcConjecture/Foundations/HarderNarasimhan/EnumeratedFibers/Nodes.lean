module

public import AbcConjecture.Foundations.HarderNarasimhan.Fiber
public import AbcConjecture.Foundations.Preliminaries.Filtrations.LawLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.EnumeratedFibers
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k k' : ℕ}

theorem apart_of_ne {v w : OnePoint K} (h : v ≠ w) :
    nodeMat v 0 0 * nodeMat w 0 1 ≠ nodeMat v 0 1 * nodeMat w 0 0 := by
  cases v <;> cases w <;> simp_all [nodeMat, eq_comm]

def dat (nd : Fin k ↪ OnePoint K) (y : Fin k → FiberFiltration M) (R : ℕ) : Data M k where
  g v := nodeMat (nd v)
  det v := by rw [det_nodeMat]; exact one_ne_zero
  apart _ _ h := apart_of_ne (nd.injective.ne h)
  z v := intPart R (y v)
  R _ := R
  int _ := intLab_intPart R _

theorem dat_lin (nd : Fin k ↪ OnePoint K) (y : Fin k → FiberFiltration M) (R : ℕ) (v : Fin k) :
    (dat nd y R).lin v (pt (nd v)) = 0 := (lin_nodeMat_eq_zero _ _).2 rfl

theorem exists_row_eq_smul {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  have cross : g 0 0 * g' 0 1 = g 0 1 * g' 0 0 := by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1 * h - g 0 1 * h')
    · have h₂ : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0 * h' - g' 0 0 * h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0 / g 0 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁ : g 0 1 ≠ 0 := fun h₁ => hg (by simp [h₀, h₁])
    refine ⟨g' 0 1 / g 0 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]

theorem injective_of_lin (D : Data M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.lin v (pt (nd v)) = 0) :
    Function.Injective nd := fun v w e => by
  by_contra hne
  obtain ⟨c, hc⟩ := exists_row_eq_smul (g' := D.g w) (D.det v) (pt_ne_zero (nd v)) (hg v) (e ▸ hg w)
  refine D.apart hne ?_
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  ring

theorem intPart_zero (R : ℕ) : intPart R (0 : M.F) = 0 := (IsIntegerLabel.zero.mono R.zero_le).intPart

theorem intPart_mono (R : ℕ) {x y : M.F} (h : x ≤ y) : intPart R x ≤ intPart R y :=
  fun _ => Fil.clip_mono _ h _

theorem mapFiltration_intPart {M' : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom M'.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M') (φ.app Unit A) = FiniteLengthSystem.lg A) (R : ℕ) (x : M.F) :
    FiniteLengthSystem.mapFiltration₂ φ hφ (intPart R x) = intPart R (FiniteLengthSystem.mapFiltration₂ φ hφ x) := by
  rw [intPart, intPart, ← FiniteLengthSystem.mapFiltration_clip]
  rfl

variable [Infinite K]

theorem fib_eq_of_nodes (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.lin v (pt (nd v)) = 0) (hg' : ∀ v, D'.lin (e v) (pt (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.hn.fib (c • p) = D.hn.fib p := by
  simpa using hnCurve_fiber_congr D D' e 0 (fun v => exists_row_eq_smul (D.det v) (pt_ne_zero _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc

def eFin (nd : Fin k ↪ OnePoint K) (y : Fin k → FiberFiltration M) (R : ℕ) (s : OnePoint K) : FiberFiltration M := (dat nd y R).hn.fib (pt s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → FiberFiltration M) (R R' : ℕ) (s : OnePoint K)

theorem fib_eq_eFin (D : Data M k) (hg : ∀ v, D.lin v (pt (nd v)) = 0) (hz : ∀ v, D.z v = intPart R (y v)) :
    D.hn.fib (pt s) = eFin nd y R s := by
  simpa [eFin] using fib_eq_of_nodes (dat nd y R) D (.refl _) (dat_lin nd y R) hg hz (fun w hw => (hw ⟨w, rfl⟩).elim)
    (pt s) one_ne_zero

theorem eFin_emb {nd' : Fin k' ↪ OnePoint K} {y' : Fin k' → FiberFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, nd' (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : eFin nd' y' R s = eFin nd y R s := by
  simpa [eFin] using fib_eq_of_nodes (dat nd y R) (dat nd' y' R) e (dat_lin nd y R)
    (fun v => hn v ▸ dat_lin nd' y' R (e v))
    (fun v => congrArg (intPart R) (hy v)) (fun w hw => (congrArg (intPart R) (h0 w hw)).trans (intPart_zero R))
    (pt s) one_ne_zero

theorem dist_eFin : dist (eFin nd y R s) (eFin nd y' R' s) ≤ ∑ v, dist (intPart R (y v)) (intPart R' (y' v)) :=
  dist_harderNarasimhan_fiber_le (dat nd y R) (dat nd y' R') rfl _ (pt_ne_zero s)

theorem eFin_pos (u : FiberFiltration M) : ∑ v, ip (intPart R (y v)) u ≤ ip (eFin nd y R s) u :=
  pos (dat nd y R) _ (pt_ne_zero s) u

theorem eFin_mean : (eFin nd y R s).mean = ∑ v, (intPart R (y v)).mean := (dat nd y R).mean_fib (pt_ne_zero s)

theorem val_eFin_step (s' : OnePoint K) (a : ℝ) : val ((eFin nd y R s).step a) = val ((eFin nd y R s').step a) :=
  (Subbundle₂.length_fiber_eq_rank _ (pt_ne_zero s)).trans (Subbundle₂.length_fiber_eq_rank _ (pt_ne_zero s')).symm

theorem eFin_mono (h : ∀ v, y v ≤ y' v) : eFin nd y R s ≤ eFin nd y' R s := fun a =>
  Subbundle₂.fib_mono (hnCurve_step_mono (dat nd y R) (dat nd y' R) rfl (fun v => intPart_mono R (h v)) a) _

theorem eFin_addConst (q : Fin k → ℤ) (h : ∀ v, intPart R' (y' v) = (intPart R (y v)).addConst (q v)) :
    eFin nd y' R' s = (eFin nd y R s).addConst (∑ v, q v : ℤ) := by
  simpa [eFin] using hnCurve_fiber_congr (dat nd y R) (dat nd y' R') (.refl _) q (fun v => ⟨1, (one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w, rfl⟩).elim) (pt s) 1 one_ne_zero

theorem eFin_hom {M' : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom M'.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M') (φ.app Unit A) = FiniteLengthSystem.lg A) :
    eFin nd (fun v => FiniteLengthSystem.mapFiltration₂ φ hφ (y v)) R s = FiniteLengthSystem.mapFiltration₂ φ hφ (eFin nd y R s) :=
  hnCurve_fiber_hom φ hφ (dat nd y R) (dat nd _ R) rfl (fun v => (mapFiltration_intPart φ hφ R (y v)).symm) _

theorem eFin_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → FiberFiltration M) :
    eFin nd y R s = intPart R (y 0) ⊞₂ intPart R (y 1) := hnCurve_fiber_two_nodes (dat nd y R) _ (pt_ne_zero s)

theorem eFin_one (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → FiberFiltration M) : eFin nd y R s = intPart R (y 0) :=
  hnCurve_fiber_one_node (dat nd y R) _ (pt_ne_zero s)

theorem eFin_nil (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → FiberFiltration M) : eFin nd y R s = 0 :=
  hnCurve_fiber_zero_nodes (dat nd y R) _ (pt_ne_zero s)

omit [Infinite K] in
def move (D : Data M k) (γ : GL (Fin 2) K) : Data M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  apart v w h e := by
    have hγ := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    exact D.apart h (mul_right_cancel₀ hγ (by linear_combination e))
  z := D.z
  R := D.R
  int := D.int

theorem eFin_mobius [DecidableEq K] (γ : GL (Fin 2) K) {nd' : Fin k ↪ OnePoint K} (h : ∀ v, nd' v = γ • nd v) :
    eFin nd' y R (γ • s) = eFin nd y R s := by
  rw [← fib_eq_eFin nd y R s (move (dat nd' y R) γ) (fun v => ?_) fun _ => rfl,
    hnCurve_fiber_pgl (dat nd' y R) (move (dat nd' y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c, hc, e⟩ := pt_smul γ s
    rw [e]
    exact (fib_eq_of_nodes _ _ (.refl _) (dat_lin nd' y R) (dat_lin nd' y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩ := pt_smul γ (nd v)
    have h₀ := dat_lin nd' y R v
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [Data.lin, move, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (dat nd' y R).g v 0 0 * h₁ + (dat nd' y R).g v 0 1 * h₂ + c * h₀

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem up_coe (e : ℕ) (a : K) : (Lev.frob K p).up e (a : OnePoint K) = (a ^ p ^ e : K) :=
  congrArg _ (iterate_frobenius p e a)

theorem eFin_up (e : ℕ) {nd' : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (Lev.frob K p).up e (nd' v))
    (hz : ∀ v, intPart R' (y' v) = (p : ℝ≥0) ^ e • intPart R (y v)) :
    eFin nd' y' R' s = (p : ℝ≥0) ^ e • eFin nd y R ((Lev.frob K p).up e s) := by
  have ne : (0 : K) ^ p ^ e = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hpt : pt ((Lev.frob K p).up e s) = ((pt s).1 ^ p ^ e, (pt s).2 ^ p ^ e) := by
    cases s with
    | infty => simp [pt, Lev.up, ne]
    | coe a => simp [up_coe, pt]
  rw [eFin, eFin, hpt]
  refine frob p e (dat nd y R) (dat nd' y' R') _ (pt_ne_zero s) (fun v a => ?_) hz
  simp only [dat, h]
  cases nd' v with
  | infty => fin_cases a <;> simp [nodeMat, Lev.up, ne]
  | coe b => fin_cases a <;> simp [up_coe, nodeMat, ← iterateFrobenius_def]

end AbcFoundations.JetTheory.EnumeratedFibers
