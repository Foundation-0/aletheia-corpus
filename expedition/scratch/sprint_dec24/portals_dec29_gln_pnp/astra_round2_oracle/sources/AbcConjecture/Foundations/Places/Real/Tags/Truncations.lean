module

public import AbcConjecture.Foundations.Places.Real.Tags.VolumeComparison

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace RealTags
open Arith PP.Sub Matrix
variable {A : Arith} {σ : RScale} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section Tens
variable {X X' : Sp A σ} {t : X.Mat Unit} {t' : X'.Mat Unit}

def tens (v : ρ → ℤ) (t : X.Mat Unit) : X.Mat ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem tens_eq_mul (v : ρ → ℤ) (t : X.Mat Unit) : tens v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [tens, Matrix.mul_apply]

omit [Fintype ρ] in
theorem LeAtRate.tens (h : LeAtRate a X' t' X t) (v : ρ → ℤ) : LeAtRate a X' (tens v t') X (tens v t) := by
  simpa only [tens_eq_mul] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem Grow.tens (h : Grow σ a t) (v : ρ → ℤ) : Grow σ a (tens v t) := by
  simpa only [tens_eq_mul, zero_add] using (grow_const (of fun j (_ : Unit) => (v j : ℚ))).mul (isCubeRootBounded_const σ _) h

theorem leAtRate_tensor_floor (v : ρ → ℤ) (φ : ℝ) :
    LeAtRate 0 (Sp.top A σ Unit) (tens (X := Sp.top A σ Unit) v (flo σ Unit φ)) (Sp.top A σ ρ) (flo σ ρ φ) := by
  refine ⟨_, grow_const (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨mem_top _, ?_⟩⟩
  rw [tens_eq_mul, act_mul, act_floor₂, act_floor₂, _root_.map_smul]

theorem leAtRate_floor_of_forall [DecidableEq ρ] {φ : ℝ} {s : X.Mat ρ} (h : ∀ j, LeAtRate a (Sp.top A σ Unit)
    (tens (X := Sp.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (flo σ Unit φ)) X s) :
    LeAtRate a (Sp.top A σ ρ) (flo σ ρ φ) X s := by
  let col (j : ρ) := tens (X := Sp.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (flo σ Unit φ)
  have one : ∀ j, LeAtRate 0 (Sp.top A σ ρ) (fun J => col j J * sel ℚ fun _ : Unit => j) (Sp.top A σ Unit) (col j) :=
    fun j => .bel_zero_of_selection (fun _ _ => j) fun J x _ => ⟨mem_top _, by rw [act_mul, act_sel_apply_eq_comp]⟩
  have sum := LeAtRate.sum Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, tens, flo, sel, Matrix.sum_apply, Matrix.mul_apply, one_apply, eq_comm]
end Tens

variable {X : κ → Sp A σ} {X' : κ' → Sp A σ} {t : ∀ i, (X i).Mat Unit} {t' : ∀ i, (X' i).Mat Unit}

def fam (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).Mat Unit) : (Sp.sigma X).Mat ρ := cols fun i => tens (v · i) (t i)
abbrev windowSpace (ρ : Type) [Fintype ρ] (X : κ → Sp A σ) : Sp A σ := (Sp.sigma X).plus (Sp.top A σ ρ)
def win (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).Mat Unit) : (windowSpace ρ X).Mat ρ :=
  fun J => fromCols (fam v t J) (flo σ ρ φ J)

theorem mem_windowSpace {J : ℕ} {x} :
    x ∈ ((windowSpace ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (mem_top _)).trans Sp.mem_sigma

theorem bel_family_window (φ : ℝ) (v : Matrix ρ κ ℤ) : LeAtRate 0 (Sp.sigma X) (fam v t) (windowSpace ρ X) (win φ v t) :=
  .inl _ (Sp.top A σ ρ) _ _
theorem bel_floor_window (φ : ℝ) (v : Matrix ρ κ ℤ) : LeAtRate 0 (Sp.top A σ ρ) (flo σ ρ φ) (windowSpace ρ X) (win φ v t) :=
  .inr _ (Sp.top A σ ρ) _ _
theorem bel_tensor_window (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    LeAtRate 0 (X i) (tens (v · i) (t i)) (windowSpace ρ X) (win φ v t) :=
  (LeAtRate.incl X (fun i => tens (v · i) (t i)) i).trans (bel_family_window φ v)
theorem full_window (φ : ℝ) (v : Matrix ρ κ ℤ) : Full (windowSpace ρ X) (win φ v t) := (bel_floor_window φ v).full (full_floor φ)

theorem leAtRate_windowSpace {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : Sp A σ} {s : Y.Mat ρ}
    (h : ∀ i, LeAtRate a (X i) (tens (v · i) (t i)) Y s) (h' : LeAtRate a (Sp.top A σ ρ) (flo σ ρ φ) Y s) :
    LeAtRate a (windowSpace ρ X) (win φ v t) Y s :=
  (LeAtRate.sigma h).plus h'

theorem bel_window_floor {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, Grow σ c (t i)) (hc : -c ≤ φ) :
    LeAtRate 0 (windowSpace ρ X) (win φ v t) (Sp.top A σ ρ) (flo σ ρ (-c)) :=
  leAtRate_windowSpace (fun i => ((h i).tens _).leAtRate_floor_of_grow) ((leAtRate_floor_floor _ _).mono (by linarith))

theorem bel_window_mul {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → LeAtRate a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    LeAtRate a (windowSpace ρ X') (win φ' (v * q) t') (windowSpace ρ X) (win φ v t) := by
  refine leAtRate_windowSpace (fun i' => ?_) (((leAtRate_floor_floor φ φ').mono hφ).trans (bel_floor_window φ v))
  have term : ∀ i, LeAtRate a (X' i') (fun J => (q i i' : ℚ) • tens (v · i) (t' i') J) (windowSpace ρ X) (win φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using LeAtRate.zero
    · have := (LeAtRate.of_smul (hasScalarGrowth_const σ (q i i')) fun _ => rfl).trans' ((h i i' hq).tens (v · i))
      rw [zero_add] at this
      exact this.trans (bel_tensor_window φ v i)
  convert LeAtRate.sum Finset.univ term using 2 with J
  ext j k
  simp [tens, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem bel_window_fromCols [DecidableEq ρ] {X : κ ⊕ ρ → Sp A σ} {t : ∀ i, (X i).Mat Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, LeAtRate 0 (X (.inr j)) (t (.inr j)) (Sp.top A σ Unit) (flo σ Unit φ))
    (h' : ∀ j, LeAtRate 0 (Sp.top A σ Unit) (flo σ Unit φ) (X (.inr j)) (t (.inr j))) :
    LeAtRate 0 (windowSpace ρ X) (win φ' (fromCols v 1) t) (windowSpace ρ fun i => X (.inl i)) (win φ v fun i => t (.inl i)) ∧
    LeAtRate 0 (windowSpace ρ fun i => X (.inl i)) (win φ v fun i => t (.inl i)) (windowSpace ρ X) (win φ' (fromCols v 1) t) := by
  refine ⟨leAtRate_windowSpace ?_ (((leAtRate_floor_floor φ φ').mono (by linarith)).trans (bel_floor_window φ v)),
    leAtRate_windowSpace (fun i => bel_tensor_window φ' (fromCols v 1) (.inl i))
      (leAtRate_floor_of_forall fun j => ((h' j).tens _).trans (bel_tensor_window φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact bel_tensor_window (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).tens _).trans (leAtRate_tensor_floor _ φ)).trans (bel_floor_window φ v)

theorem ole_vol_window_mul_of_det (d : Degree A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    LeUpToLittleO σ (vol d (windowSpace ρ X) (win φ (p * v) t)) (vol d (windowSpace ρ X) (win φ v t)) := by
  have le : LeAtRate 0 (windowSpace ρ X) (win φ (p * v) t) (windowSpace ρ X) fun J => intCastMatrix₂ ℚ p * win φ v t J := by
    refine leAtRate_windowSpace (fun i => .trans (.of_eq fun J => ?_) ((bel_tensor_window φ v i).mul fun _ => intCastMatrix₂ ℚ p))
      (.trans ⟨_, grow_const (intCastMatrix₂ ℚ p'), .of_forall fun J x _ => ⟨mem_top _, ?_⟩⟩
        ((bel_floor_window φ v).mul fun _ => intCastMatrix₂ ℚ p))
    · ext j k
      simp [tens, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : intCastMatrix₂ ℚ p * intCastMatrix₂ ℚ p' = 1 := by
        rw [intCastMatrix₂, intCastMatrix₂, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [act_mul, act_floor₂, act_floor₂, _root_.map_smul, act_act, this, act_one]
  have det' : (intCastMatrix₂ ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.vol_leUpToLittleO_of_leAtRate_zero d (full_window φ _)).trans fun ε hε => ?_
  filter_upwards [full_window (t := t) φ v, ev_const_le σ 0 hε] with J full hJ
  rw [vol, d.ratVolume_mul_det ((windowSpace ρ X).word J) full (det' ▸ one_ne_zero), det']
  simpa [vol] using hJ

theorem vol_window_fromBlocks (d : Degree A) {X : κ ⊕ κ' → Sp A σ} (t : ∀ i, (X i).Mat Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    vol d (windowSpace (ρ ⊕ ρ') X) (win φ (fromBlocks v w 0 v') t) J =
      vol d ((windowSpace ρ fun i => X (.inl i)).plus (windowSpace ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (win φ v (fun i => t (.inl i)) J) (fromCols (fam w (fun i => t (.inr i)) J) 0) 0
          (win φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine ratVolume_reindex d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (Sp.word _ J) (fun x => ?_) ?_
  · refine mem_windowSpace.trans (Sum.forall.trans (mem_oplus.trans ?_).symm)
    exact and_congr (mem_windowSpace (X := fun i => X (.inl i))) (mem_windowSpace (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [win, fam, cols, tens, floor_matrix_apply]

end RealTags
end AbcFoundations
