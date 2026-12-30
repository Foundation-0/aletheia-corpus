module

public import AbcConjecture.Foundations.JetTheory.Bands.GradingCells.Cells
public import AbcConjecture.Foundations.Preliminaries.Filtrations.FlatBooleanAlgebra

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
open Set Fil.Flat

def cutFloor (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem le_cutFloor {R : ℕ} {x : ℝ} {k : ℤ} : k ≤ cutFloor R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [cutFloor, Int.le_floor, le_max_iff, le_min_iff]

theorem cutFloor_mem (R : ℕ) (x : ℝ) : cutFloor R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨le_cutFloor.2 (.inl (by simp)), ?_⟩
  rw [cutFloor, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))

theorem cutFloor_eq {R : ℕ} {x : ℝ} (h : |x| ≤ R) : cutFloor R x = ⌊x⌋ := by
  rw [cutFloor, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_cutFloor (R : ℕ) : Measurable fun x => (cutFloor R x : ℝ) :=
  (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Fil.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

private theorem memLp_cutFloor (hf : Measurable f) (R : ℕ) : MemLp (fun ω => (cutFloor R (f ω) : ℝ)) 2 ν := by
  refine MemLp.of_bound ((measurable_cutFloor R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (cutFloor_mem R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this

theorem rep_intPart {x : M.F} (hx : Φ.Rep f x) (R : ℕ) : Φ.Rep (fun ω => cutFloor R (f ω)) (intPart R x) := by
  refine rep_of_ev ((measurable_cutFloor R).comp (Φ.meas hx)) (memLp_cutFloor (Φ.meas hx) R) fun a => ?_
  have mem : ∀ ω, ω ∈ (fun ω => (cutFloor R (f ω) : ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, le_cutFloor]
  rw [intPart, Fil.round_step, Fil.step_clip_eq_ite]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.ev_univ.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (ev_step hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.ev_empty.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)

structure Lvl (Φ : Fil.Flat (M.Sub Unit) ν) (c : HarderNarasimhan.Cells M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.RepresentsEvent {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.RepresentsEvent {ω | t ≤ -μ ω} (c.z'.step t)

theorem IsCellular.lvl {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : HarderNarasimhan.Cells M} (h : IsCellular n n' κ θ R c) (hn : Φ.Rep f n)
    (hn' : Φ.Rep (fun ω => -f ω) n') : Lvl Φ c fun ω => cutFloor R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => cutFloor R (κ * f ω + θ)) c.z := h.z ▸ rep_intPart (addConst (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.meas hz).neg (Φ.memLp hz).neg
  exact ⟨ev_step hz, h.eq_z' (Fil.Flat.opp hz hy) (Fil.Flat.keeps hn hn' hy) ▸ ev_step hy⟩

variable {e c c' : HarderNarasimhan.Cells M} {μ φ ψ : Ω → ℤ}
theorem Lvl.piece (h : Lvl Φ e μ) (m : ℤ) : Φ.RepresentsEvent {ω | μ ω = m} (piece e m) :=
  ((h.z m).inf (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem Lvl.shift (h : Lvl Φ c φ) (k : ℤ) : Lvl Φ (shiftCells c k) fun ω => φ ω + k :=
  ⟨fun t => (h.z (t - k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩

theorem IsMix.lvl {cs : ℤ → HarderNarasimhan.Cells M} (h : IsMix e c cs) (he : Lvl Φ e μ) (hμ : ∀ ω, μ ω ∈ rng e) {φ : ℤ → Ω → ℤ}
    (hcs : ∀ m, Lvl Φ (cs m) (φ m)) : Lvl Φ c fun ω => φ (μ ω) ω := by
  have glue : ∀ {S : M.Sub Unit} {T : ℤ → M.Sub Unit} {E : ℤ → Set Ω}, Fil.KeepsSub e.z e.z' S →
      (∀ m, S ⊓ piece e m = T m ⊓ piece e m) → (∀ m, Φ.RepresentsEvent (E m) (T m)) → Φ.RepresentsEvent {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [eq_sup_piece hS]
      simp only [eq]
      refine (RepresentsEvent.finsetSup _ fun m _ => (hE m).inf (he.piece m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.keeps.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.keeps.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem Lvl.d1_gradedFiber_step_le [Infinite K] {Λ : Lev K} (h : Lvl Φ c φ) (h' : Lvl Φ c' ψ) {B : Set Ω} (hB : MeasurableSet B)
    (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : CurveFiltration Λ M) (j : ℕ) (s : OnePoint K) (a : ℝ) :
    ValLat.d1 ((ξ.curveFiltrationGradedFiber j s c).step a) ((ξ.curveFiltrationGradedFiber j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.exists_ev hB
  obtain ⟨T, hT⟩ := Φ.exists_ev hB.compl
  have split : ∀ {E U}, Φ.RepresentsEvent E U → Splits T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.val_eq]
  refine ξ.dist_curveFiltrationGradedFiber_step_le j s c c' (hS.isCompl hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).inf hT).unique (((h'.z a).inf hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).inf hT).unique (((h'.z' a).inf hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]

end AbcFoundations.JetTheory
