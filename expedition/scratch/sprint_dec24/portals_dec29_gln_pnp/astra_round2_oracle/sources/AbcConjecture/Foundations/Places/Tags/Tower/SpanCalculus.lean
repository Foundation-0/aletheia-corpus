module

public import AbcConjecture.Foundations.Places.Tags.Defs
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.TagTower
open PP PP.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : PP.{u} R}

theorem pow_eq_sup (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (selectionMatrix₂ R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => mem_comap_selectionMatrix.2 (mem_pow.1 hx j))
    (inf_comap_le _ _ (sum_selectionMatrix_unit R ι) fun j =>
      Finset.le_sup (f := fun j : ι => U.map (selectionMatrix₂ R fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [pow_unit] using map_pow_le (selectionMatrix₂ R fun _ : Unit => j).transpose U

theorem oplus_eq_sup [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.oplus B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← map_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.map_one]

theorem span_fromCols (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    span (Matrix.fromCols v v') U = span v (fun i => U (.inl i)) ⊔ span v' fun i => U (.inr i) := by
  classical
  simp only [span, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_sup (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (span v fun i => U i ⊔ V i) = span v U ⊔ span v V := by
  simp only [span, col, Sub.map_sup]
  exact Finset.sup_sup

theorem col_le_pow (v : ι → R) (U : M.Sub Unit) : U.col v ≤ U.pow ι := by
  have h := map_pow_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit] at h

omit [Fintype ι] in
theorem onto_iff [DecidableEq ι] {v : Matrix ι κ R} : Onto v ↔ ∃ s : Matrix κ ι R, v * s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!

theorem onto_fromCols_one [DecidableEq ι] (t : Matrix ι κ R) : Onto (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  onto_iff.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : NormSys.{u} R}

theorem rel_ne_top (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.rel_triangle _ _ _)

theorem toReal_rel (A B : N.L ι) : (N.rel A.1 B.1).toReal = ValLat.rel A B := by
  let O : N.L ι := ⟨_, N.o_mem ι⟩
  let C := A ⊓ B
  have h₁ : N.rel A.1 C.1 + N.rel C.1 O.1 = N.rel A.1 O.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf C.1, ← N.rel_inf A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂ : N.rel O.1 C.1 = N.rel O.1 A.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf O.1 C.1, ← N.rel_inf O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)] at h₁'
  rw [← N.rel_inf]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal - (N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal - (N.rel O.1 C.1).toReal)
  linarith

theorem ofReal_d1 (A B : N.L ι) : ENNReal.ofReal (ValLat.d1 A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [ValLat.d1_eq, ← toReal_rel, ← toReal_rel, ← ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨rel_ne_top _ _, rel_ne_top _ _⟩)]

theorem exists_lim (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := ValLat.exists_lim a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (ofReal_d1 (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [ofReal_d1, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩

theorem exists_inf {a : ℕ → N.toPP.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (rel_ne_top ⟨_, ha 0⟩ c) (iSup_le fun n => N.rel_anti_right _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩

theorem shift_zero (A : N.L ι) : N.shift 0 ι A = A := ShiftLat.shift_zero A

def pwL (N : NormSys.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.o_mem ι⟩

@[simp] theorem coe_piPowFinite (φ : ℝ) : (pwL N φ ι).1 = N.shiftedStandardLattice φ ι := rfl

theorem piPowO_mem (φ : ℝ) : N.shiftedStandardLattice φ ι ∈ N.L ι := (pwL N φ ι).2

theorem piPowO_zero : N.shiftedStandardLattice 0 ι = N.o.pow ι := by rw [NormSys.shiftedStandardLattice, neg_zero, shift_zero]

theorem shift_piPowFinite (s φ : ℝ) : N.shift s ι (pwL N φ ι) = pwL N (φ - s) ι := by
  rw [pwL, pwL, ← N.shift_add, neg_sub, sub_eq_add_neg]

theorem antitone_piPowO : Antitone fun φ => N.shiftedStandardLattice φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.o_mem ι⟩ : N.L ι) ≤ N.shift (φ' - φ) ι ⟨_, N.o_mem ι⟩ from
    (N.shift_o (φ' - φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this

theorem map_piPowO_le (t : Matrix κ ι R) (φ : ℝ) : (N.shiftedStandardLattice φ ι).map t ≤ N.shiftedStandardLattice φ κ := by
  have h := N.shift_map (-φ) t ⟨_, N.o_mem ι⟩ ⟨_, N.o_mem κ⟩
  simp only [sup_eq_right.2 (map_pow_le t N.o)] at h
  exact le_sup_left.trans h.ge

theorem piPowO_pow (φ : ℝ) : (N.shiftedStandardLattice φ Unit).pow ι = N.shiftedStandardLattice φ ι := by
  refine le_antisymm ?_ fun x hx => mem_pow.2 fun j => ?_
  · rw [pow_eq_sup]
    exact Finset.sup_le fun j _ => map_piPowO_le _ φ
  · exact mem_comap_selectionMatrix.1 (map_le_iff.1 (map_piPowO_le (selectionMatrix₂ R fun _ : Unit => j) φ) hx)

theorem shift_sup_piPowO (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ pwL N φ ι)).1 = (N.shift s ι A).1 ⊔ N.shiftedStandardLattice (φ - s) ι := by
  rw [OrderIso.map_sup, shift_piPowFinite]
  rfl

end AbcFoundations.TagTower
