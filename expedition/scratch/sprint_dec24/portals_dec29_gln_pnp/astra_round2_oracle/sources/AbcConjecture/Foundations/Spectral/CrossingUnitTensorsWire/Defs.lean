module

public import AbcConjecture.Foundations.Spectral.BlockValue
public import AbcConjecture.Foundations.Spectral.Gauge

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open SpectralArray

noncomputable def unitEnd (l : Leg) : E2 := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace IsEdgeNumberingWire

variable {m : ℕ}

def diagEnd (m : ℕ) (e b : Bool) : Grid m := corner m (!b) (e != b)

def diag (m : ℕ) (A : Type) [DecidableEq A] : (Grid m → Bool → A) → ℚ := wireSystem (diagEnd m) fun _ => A

def source (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (Grid m → (End (2 * m) → A) × (Bool → B)) → ℚ :=
  kr (push home (lines (2 * m) A)) (diag m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem val_diag [Nonempty A] (F : PFun (Grid m)) :
    F.val (at' (diag m A) id) = diagSum F.d * Real.log (Fintype.card A) := by
  rw [diag, F.wireSystem]
  simp only [Fintype.sum_bool, diagEnd, diagSum, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem le_val_lines [Nonempty A] {g : ℕ} (F : PFun P) (y : End g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (at' (lines g A) y) := by
  rw [← F.wireSystem (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : End g)) (fun _ => A) y]
  refine F.res (Res.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [wireSystem, lines, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem dist_gridPos_home_eq_two (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (gridPos (home (i, false, j))) (gridPos (home (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [gridPos, home, Real.dist_eq] <;> field_simp <;> ring

theorem dist_diag (hm : 0 < m) (a b : Bool) :
    dist (gridPos (corner m a b)) (gridPos (corner m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [gridPos, corner, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem le_val_source [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.comap gridPos).val (at' (source m A B) id) := by
  have h1 : lines (2 * m) A ≠ 0 := fun h => by
    simpa [lines] using congrFun h fun _ => Classical.arbitrary A
  have h2 : diag m B ≠ 0 := fun h => by
    simpa [diag, wireSystem] using congrFun h fun _ _ => Classical.arbitrary B
  rw [source, PFun.mul _ _ _ _ (push_ne_zero h1 _) h2, val_diag, PFun.push']
  refine add_le_add (le_trans (le_of_eq ?_) (le_val_lines _ _)) (le_of_eq ?_)
  · simp only [PFun.comap_d, F.eucl, Function.comp, id, dist_gridPos_home_eq_two hm]
    simp
    ring
  · have h3 := dist_diag hm true true
    have h4 := dist_diag hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [diagSum, PFun.comap_d, F.eucl, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem exists_integral [Nonempty Q] (D : (Leg → Q) → ℚ) : ∃ D' : (Leg → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : PFun P) (y : Leg → P), F.val (at' D' y) = F.val (at' D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.nonneg _)
    have h := F.res (S := fun _ : Leg → Q => 1) (T := unitOn (A := Unit) univ)
      (Res.sub' (fun _ _ => ()) fun _ => by simp [unitOn]) y
    simpa [F.unit] using h
  · obtain ⟨q, hq, hint⟩ := exists_integral_smul D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def cells (m : ℕ) (D : (Leg → Q) → ℚ) : (Grid m → Σ _ : Site (2 * m), Leg → Q) → ℚ :=
  tensorDirectSum (X := fun (_ : Site (2 * m)) (_ : Grid m) => Leg → Q) fun α => push (target α) D

theorem integral_cells {D : (Leg → Q) → ℚ} (h : Integral D) : Integral (cells m D) :=
  Integral.integral_directSum fun _ => h.push _

theorem cells_ne_zero (hm : 0 < m) {D : (Leg → Q) → ℚ} (h : D ≠ 0) : cells m D ≠ 0 :=
  (IsIntegerRestriction.intRestriction_directSum _ fun _ => ⟨0, by omega⟩).res.ne_zero (push_ne_zero h _)

theorem le_val_cells (F : PFun (Grid m)) (D : (Leg → Q) → ℚ) (α : Site (2 * m)) :
    F.val (at' D (target α)) ≤ F.val (at' (cells m D) id) := by
  refine le_trans (le_of_eq ?_) (F.val_le_val_directSum _ id α)
  rw [F.push']
  rfl

theorem gridPos_target (hm : 0 < m) (α : Site (2 * m)) (l : Leg) :
    gridPos (target α l) = unitEnd l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [gridPos, target, unitEnd] <;> field_simp <;> ring
  · simp [gridPos, target, unitEnd, h]
    field_simp
    ring

end

def offPairs (m : ℕ) : Finset (Grid m × Grid m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (corner m a b, corner m (!a) (!b))}

noncomputable def pairLen (e : Grid m × Grid m) : ℝ := dist (gridPos e.1) (gridPos e.2)

theorem pairLen_pos (hm : 0 < m) : ∀ e ∈ offPairs m, 0 < pairLen e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : E2 => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem offPairs_nonempty (hm : 0 < m) : (offPairs m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [corner] at this
    omega

theorem offDiag_scale (F : PFun (Grid m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ offPairs m, F.d e.1 e.2 ≤ s * pairLen e) :
    OffDiag (F.scale s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [PFun.scale_d, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.d_self, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem exists_const (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (Leg → Q) → ℚ),
      (F.comap gridPos).val (at' (cells m D) id) ≤ F.val (at' D unitEnd) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.comap gridPos).val (at' (gauge (offPairs m) pairLen u) id) ≤ u + c := by
  set G : ℝ := ∑ v : Grid m, dist (gridPos (0 : Grid m)) (gridPos v)
  set L : ℝ := ∑ e : Grid m × Grid m, pairLen e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (Site (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(offPairs m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (Site (2 * m))) + (L + G * Real.log #(offPairs m)), fun F => ?_⟩
  have hg : (F.comap gridPos).g (id : Grid m → Grid m) ≤ G := by
    simpa [F.eucl] using (F.comap gridPos).g_le_sum (id : Grid m → Grid m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.comap gridPos).val_tensorDirectSum_le _ id (F.nonneg (at' D unitEnd)) fun α => le_of_eq ?_).trans ?_
    · rw [PFun.push', PFun.comap_val,
        ← F.translate (at' D unitEnd) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => gridPos_target hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.comap gridPos).gauge_le hu hL fun e he => ⟨pairLen_pos hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := pairLen) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [PFun.comap_d, F.eucl]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end IsEdgeNumberingWire

end AbcFoundations
