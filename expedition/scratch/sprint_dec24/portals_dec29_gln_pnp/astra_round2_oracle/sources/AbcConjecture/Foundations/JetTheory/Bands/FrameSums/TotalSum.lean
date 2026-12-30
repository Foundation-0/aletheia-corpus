module

public import AbcConjecture.Foundations.JetTheory.Bands.FrameSums.BasisIndependence

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.Top
open HCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {Q : Half a}

def tot (Q : Half a) (B : Sp p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (Comb Q B)

variable {B B' C : Sp p} {ξ : M.F} {d : Vec p}
theorem comb_tot (Q : Half a) (B : Sp p) [FiniteDimensional (ZMod p) B] : Comb Q B (tot Q B) :=
  Classical.epsilon_spec (exists_comb Q B)

variable (hQ : Q.Far)
include hQ
theorem tot_bot : tot Q ⊥ = 0 := (comb_tot Q ⊥).unique hQ .bot
theorem tot_step [FiniteDimensional (ZMod p) B] (hd : d ∉ B) : tot Q (line d ⊔ B) = Q.F d ⊞₂ tot Q B :=
  (comb_tot Q _).unique hQ ((comb_tot Q B).step hd)
theorem tot_line (hd : d ≠ 0) : tot Q (line d) = Q.F d := by
  simpa [tot_bot hQ] using tot_step hQ (B := ⊥) (d := d) (by simpa using hd)
theorem act_tot (g : FinitaryGL p) (B : Sp p) [FiniteDimensional (ZMod p) B] :
    a.fil g (tot Q B) = tot Q (B.map g.1.toLinearMap) := ((comb_tot Q B).map g).unique hQ (comb_tot Q _)
theorem nrm_tot (B : Sp p) [FiniteDimensional (ZMod p) B] : nrm (tot Q B) ^ 2 = sq Q * finrank (ZMod p) B :=
  (comb_tot Q B).nrm_sq hQ
theorem inner_totalSum_sub_mono [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ ip ξ (Q.F u)) :
    ip ξ (tot Q C) - t * finrank (ZMod p) C ≤ ip ξ (tot Q B) - t * finrank (ZMod p) B := by
  refine step_induction (P := fun D => _ ≤ ip ξ (tot Q D) - t * finrank (ZMod p) D) le le_rfl
    fun D d hD hd hd' ih => ?_
  have := finiteDimensional_of_le hD
  rw [tot_step hQ hd', finrank_step hd']
  linarith [coneInner_box_superadditive ξ (Q.F d) (tot Q D), ht d hd (ne_zero_of_notMem hd')]
theorem inner_totalSum_of_le [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    ip (tot Q C) (tot Q B) = sq Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (comb_tot Q B).sq_le_inner_line_of_comb hQ
  have up := inner_totalSum_sub_mono hQ le lines
  rw [coneInner_self, nrm_tot hQ] at up
  rw [coneInner_comm]
  exact le_antisymm (by linarith) ((comb_tot Q C).mul_finrank_le_inner fun u hu => lines u (le hu))
theorem sq_mul_finrank_le_inner_tot [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B) (le' : C ≤ B') :
    sq Q * finrank (ZMod p) C ≤ ip (tot Q B) (tot Q B') := by
  have up := inner_totalSum_sub_mono hQ le' (t := 0) fun u _ hu => coneInner_comm (Q.F u) _ ▸ (comb_tot Q B).inner_line_nonneg_of_comb hu
  rw [coneInner_comm, inner_totalSum_of_le hQ le] at up
  linarith
theorem keeps_tot {n n' : M.F} (h : Fil.Opp n n') (hk : ∀ i, Fil.Keeps n n' (Q.F (e p i))) (s : Finset ℕ) :
    Fil.Keeps n n' (tot Q (coord p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [coord_empty, tot_bot hQ]; exact h.keeps_iff_par.2 (par_zero _ _)
  | insert i s hi ih =>
    rw [coord_insert, tot_step hQ (mt e_mem_coord.1 hi)]
    exact h.keeps_box (hk i) ih

omit hQ in
theorem keeps_e {G : Member a} (h : Q.KeptBy G) (i : ℕ) : G.KeepsAt 0 (Q.F (e p i)) := by
  obtain rfl | hi := eq_or_ne i 0
  · exact h.1
  have fix : Equiv.swap 1 i 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm
  have moved := (keeps_mapFiltration_iff (a.hom (finitarySwap p 1 i)) (a.lg _ Unit)).2 h.2
  rw [← Act.fil, ← Act.fil, ← Act.fil, G.F_g _ _ (e_ne_zero 0), G.H_g _ _ (finForm_eStar 0),
    Q.F_g _ _ (e_ne_zero 1)] at moved
  have form : coact (finitarySwap p 1 i) (eStar p 0) = eStar p 0 := by rw [finitarySwap, coact_finitaryPerm_dualBasis, fix]
  rw [coact] at form
  rwa [form, finitarySwap, finitaryPerm_basis, finitaryPerm_basis, fix, Equiv.swap_apply_left] at moved

end AbcFoundations.JetTheory.Top
