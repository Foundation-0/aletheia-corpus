import Ising.Shared.Pressure.Selection.Free

/-!
# The finite structural selector, stage F4: order and nesting of the levels

Marginalising a witness of level `R + 1` to `Ω_R` (`fss_nest_marg`) gives a witness of level `R`
(`fss_nest_marg_mem`) with the same bond means on bonds of `Ω_R` (`fss_nest_mean_marg`) and the
same energy (`fss_nest_obj_marg`): the balance factor at an interior site of level `R` only
involves spins of `Ω_R`, so the flip equation survives the summation (reindexing by the flip),
and `E_R ⊆ E_{R+1}`. Together with the free-state witness (nonemptiness) this gives the chain
`-3 ≤ L_R ≤ L_{R+1} ≤ U_{R+1} ≤ U_R ≤ 3` (`fss_order`).
-/

open Filter Topology MeasureTheory

namespace Ising3D

noncomputable section

/-- The marginal on `Ω_R` of a vector `P` on the configurations of `Ω_{R+1}`:
`Q(S) = Σ_{S' ⊆ Ω_{R+1}, S' ∩ Ω_R = S} P(S')` for `S ⊆ Ω_R`, and `0` otherwise. -/
def fss_nest_marg (R : ℕ) (P : Finset Site → ℝ) (S : Finset Site) : ℝ :=
  if S ⊆ fss_omega R then
    ∑ S' ∈ (fss_omega (R + 1)).powerset.filter (fun S' ↦ S' ∩ fss_omega R = S), P S'
  else 0

/-- Summing a function of the restricted configuration against the marginal is summing it
against the original vector. -/
theorem fss_nest_sum_marg (R : ℕ) (P f : Finset Site → ℝ) :
    ∑ S ∈ (fss_omega R).powerset, fss_nest_marg R P S * f S =
      ∑ S' ∈ (fss_omega (R + 1)).powerset, P S' * f (S' ∩ fss_omega R) := by
  have hmaps : ∀ S' ∈ (fss_omega (R + 1)).powerset,
      S' ∩ fss_omega R ∈ (fss_omega R).powerset :=
    fun S' _ ↦ Finset.mem_powerset.2 Finset.inter_subset_right
  rw [← Finset.sum_fiberwise_of_maps_to hmaps fun S' ↦ P S' * f (S' ∩ fss_omega R)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  simp only [fss_nest_marg, Finset.mem_powerset.1 hS, ↓reduceIte]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S' hS' ↦ ?_
  rw [(Finset.mem_filter.1 hS').2]

/-- A configuration and its restriction to `Ω` have the same spins on `Ω`. -/
theorem fss_nest_spin_eq {Ω T S : Finset Site} (h : T ∩ Ω = S) {y : Site} (hy : y ∈ Ω) :
    spin T y = spin S y := by
  subst h
  simp [spin, hy]

/-- Flipping a site of `Ω` commutes with the restriction to `Ω`. -/
theorem fss_nest_symmDiff_inter (T Ω : Finset Site) {x : Site} (hx : x ∈ Ω) :
    symmDiff T {x} ∩ Ω = symmDiff (T ∩ Ω) {x} := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h, hy⟩
    · exact Or.inl ⟨⟨h.1, hy⟩, h.2⟩
    · exact Or.inr ⟨h.1, fun h' ↦ h.2 h'.1⟩
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl ⟨h1, h3⟩, h2⟩
    · subst h1
      exact ⟨Or.inr ⟨rfl, fun h ↦ h2 ⟨h, hx⟩⟩, hx⟩

/-- Flipping a site of `Ω` keeps a configuration of `Ω` inside `Ω`. -/
theorem fss_nest_symmDiff_subset {T Ω : Finset Site} (hT : T ⊆ Ω) {x : Site} (hx : x ∈ Ω) :
    symmDiff T {x} ⊆ Ω := by
  intro y hy
  rcases Finset.mem_symmDiff.1 hy with h | h
  · exact hT h.1
  · rw [Finset.mem_singleton.1 h.1]
    exact hx

/-- The marginal has the same bond means on the bonds with both ends in `Ω_R`. -/
theorem fss_nest_mean_marg (R : ℕ) (P : Finset Site → ℝ) {b : Bond}
    (hb : b.1 ∈ fss_omega R ∧ b.1 + unitVec b.2 ∈ fss_omega R) :
    fss_mean R (fss_nest_marg R P) b = fss_mean (R + 1) P b := by
  unfold fss_mean
  rw [fss_nest_sum_marg]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  rw [fss_bondSpin_congr (S := S' ∩ fss_omega R) (S' := S')]
  · simp [hb.1]
  · simp [hb.2]

/-- The marginal has the same energy. -/
theorem fss_nest_obj_marg (R : ℕ) (P : Finset Site → ℝ) :
    fss_obj R (fss_nest_marg R P) = fss_obj (R + 1) P := by
  unfold fss_obj
  exact Finset.sum_congr rfl fun d _ ↦
    fss_nest_mean_marg R P (fss_bonds_ends (fss_zero_bond_mem R d))

/-- **Marginalisation.** For `R ≥ 1` the marginal on `Ω_R` of a feasible witness of level
`R + 1` is a feasible witness of level `R`. -/
theorem fss_nest_marg_mem {R : ℕ} (hR : 1 ≤ R) {K : ℝ} {P : Finset Site → ℝ}
    (hP : P ∈ fss_feasible (R + 1) K) : fss_nest_marg R P ∈ fss_feasible R K := by
  obtain ⟨-, hnn, hsum, hbal, hhom⟩ := hP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    have hS' : ¬ S ⊆ fss_omega R := fun h ↦ hS (Finset.mem_powerset.2 h)
    simp only [fss_nest_marg, hS', ↓reduceIte]
  · intro S hS
    simp only [fss_nest_marg, Finset.mem_powerset.1 hS, ↓reduceIte]
    exact Finset.sum_nonneg fun S' hS' ↦ hnn S' (Finset.mem_filter.1 hS').1
  · have h := fss_nest_sum_marg R P (fun _ ↦ 1)
    simp only [mul_one] at h
    rw [h, hsum]
  · intro x hx S hS
    have hS' : S ⊆ fss_omega R := Finset.mem_powerset.1 hS
    have hxΩ : x ∈ fss_omega R := fss_cube_subset_omega R hx
    have hxΩ' : x ∈ fss_omega (R + 1) := fss_omega_subset_succ hR hxΩ
    have hx' : x ∈ cube (R + 1 - 1) := cube_subset_cube (by omega) hx
    have hflip : symmDiff S {x} ⊆ fss_omega R := fss_nest_symmDiff_subset hS' hxΩ
    simp only [fss_nest_marg, hS', hflip, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun T ↦ symmDiff T {x}) (fun T ↦ symmDiff T {x}) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTp, hTe⟩ := Finset.mem_filter.1 hT
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (fss_nest_symmDiff_subset (Finset.mem_powerset.1 hTp) hxΩ'), ?_⟩
      rw [fss_nest_symmDiff_inter _ _ hxΩ, hTe, symmDiff_symmDiff_cancel_right]
    · intro T hT
      obtain ⟨hTp, hTe⟩ := Finset.mem_filter.1 hT
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (fss_nest_symmDiff_subset (Finset.mem_powerset.1 hTp) hxΩ'), ?_⟩
      rw [fss_nest_symmDiff_inter _ _ hxΩ, hTe]
    · intro T _
      exact symmDiff_symmDiff_cancel_right _ _
    · intro T _
      exact symmDiff_symmDiff_cancel_right _ _
    · intro T hT
      obtain ⟨hTp, hTe⟩ := Finset.mem_filter.1 hT
      have hT' : symmDiff T {x} ∈ (fss_omega (R + 1)).powerset := Finset.mem_powerset.2
        (fss_nest_symmDiff_subset (Finset.mem_powerset.1 hTp) hxΩ')
      have hinter : symmDiff T {x} ∩ fss_omega R = S := by
        rw [fss_nest_symmDiff_inter _ _ hxΩ, hTe, symmDiff_symmDiff_cancel_right]
      have hb := hbal x hx' _ hT'
      rw [symmDiff_symmDiff_cancel_right] at hb
      rw [hb, fss_nest_spin_eq hinter hxΩ]
      simp only [fss_nest_spin_eq hinter (fss_add_mem_omega hx _),
        fss_nest_spin_eq hinter (fss_sub_mem_omega hx _)]
  · intro b hb
    rw [fss_nest_mean_marg R P (fss_bonds_ends hb),
      fss_nest_mean_marg R P (fss_bonds_ends (fss_zero_bond_mem R b.2)),
      hhom b (fss_bonds_subset_succ R hb)]

/-- **(B) Order and bounds.** For `R ≥ 1`, `K ≥ 0`:
`-3 ≤ L_R ≤ L_{R+1} ≤ U_{R+1} ≤ U_R ≤ 3`, and every feasible energy lies in `[L_R, U_R]`. -/
theorem fss_order {R : ℕ} (hR : 1 ≤ R) {K : ℝ} (hK : 0 ≤ K) :
    -3 ≤ fss_L R K ∧ fss_L R K ≤ fss_L (R + 1) K ∧ fss_L (R + 1) K ≤ fss_U (R + 1) K ∧
      fss_U (R + 1) K ≤ fss_U R K ∧ fss_U R K ≤ 3 ∧
      ∀ P ∈ fss_feasible R K, fss_L R K ≤ fss_obj R P ∧ fss_obj R P ≤ fss_U R K := by
  have hR' : 1 ≤ R + 1 := by omega
  have hne : (fss_obj R '' fss_feasible R K).Nonempty :=
    ⟨_, _, (fss_freeMarginal_mem hR hK).1, rfl⟩
  have hne' : (fss_obj (R + 1) '' fss_feasible (R + 1) K).Nonempty :=
    ⟨_, _, (fss_freeMarginal_mem hR' hK).1, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, fun P hP ↦ ⟨fss_L_le_obj hP, fss_obj_le_U hP⟩⟩
  · refine le_csInf hne ?_
    rintro _ ⟨P, hP, rfl⟩
    exact (abs_le.1 (fss_abs_obj_le hP)).1
  · refine le_csInf hne' ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [← fss_nest_obj_marg]
    exact fss_L_le_obj (fss_nest_marg_mem hR hP)
  · have hP := (fss_freeMarginal_mem hR' hK).1
    exact (fss_L_le_obj hP).trans (fss_obj_le_U hP)
  · refine csSup_le hne' ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [← fss_nest_obj_marg]
    exact fss_obj_le_U (fss_nest_marg_mem hR hP)
  · refine csSup_le hne ?_
    rintro _ ⟨P, hP, rfl⟩
    exact (abs_le.1 (fss_abs_obj_le hP)).2

end

end Ising3D
