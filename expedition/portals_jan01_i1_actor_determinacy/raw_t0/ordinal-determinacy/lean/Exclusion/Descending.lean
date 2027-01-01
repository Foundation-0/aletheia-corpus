import Exclusion.Def
import Comparison.Comparison

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r : Z}
set_option maxHeartbeats 1900000

def desc (D K : Z) :=
  (prod (measures D K) (measures D K)).sep fun x =>
    Ketonen D K (right x) (left x)

theorem desc_in (m : ModelsZF D) (k : K ∈ D) : desc D K ∈ D := by
  have a := measures_internal m k
  have l : Fn D left := by unfold left; model
  have r : Fn D right := by unfold right; model
  have p := m.power _ k
  apply Rel.sep m (m.product a a)
  unfold Ketonen TA.test TA.At TA.Slice
  zf

theorem desc_iff (p : P ∈ measures D K) (q : Q ∈ measures D K) :
    pair Q P ∈ desc D K ↔ Ketonen D K P Q := by
  simp only [desc,mem_sep,pair_mem_prod,left_pair,right_pair,p,q,true_and]

/-- Only the forward minimum test is used. The common point is obtained
from the countable quasi-club tests, without universal determinacy. -/
theorem no_path (m : ModelsZF D) (dc : DC D) (o : K.IsOrdinal) (a : K ∈ D) :
    NoPath D (measures D K) (desc D K) := by
  intro p old step
  have v (n : ℕ) : ev (playZ p) (natZ n) = (p n).val :=
    ev_eq (isFunc_iff.mp (play_isFunc p)).2.1 ((seqZ_apply _ _ _).mpr rfl)
  let E (i : Z) := comparisonSet D K (ev (playZ p) (insert i i)) (ev (playZ p) i)
  have d : traces D K ∈ D := countable_in m (m.power _ a)
  have e (n : ℕ) : E (natZ n) =
      comparisonSet D K (p (n+1)).val (p n).val := by
    simp only [E,← natZ_step,v]
  have inQ (n : ℕ) : E (natZ n) ∈ quasi D (powers D K) := by
    rw [e]
    exact TA.to_minimum m dc a o (measures_iff.mp (p (n+1)).property)
      (measures_iff.mp (p n).property)
      ((desc_iff (p (n+1)).property (p n).property).mp (step n))
  have g : Fn D E := by
    unfold E comparisonSet earlier Least Hits
    uniform
  have b := im_count m (omega_small m (X := omegaZ) (fun _ a => a)) g
  have t : im omegaZ E ∈ traces D (traces D K) := by
    apply small_mono b
    intro A h
    obtain ⟨i,k,rfl⟩ := im_iff.mp h
    obtain ⟨n,rfl⟩ := omegaZ_cases k
    exact (mem_sep.mp (inQ n)).1
  obtain ⟨s,c,q⟩ := quasi_tests m dc (m.power _ a) _ t
  have ls (n : ℕ) := least_exists m o (measures_iff.mp (p n).property) c
  obtain ⟨x,hx⟩ := ls 0
  obtain ⟨z,⟨i,u⟩,minimal⟩ := ZFSet.mem_wf.has_min
    {z | ∃ n : ℕ, Least K (p n).val s z} ⟨_,0,hx⟩
  obtain ⟨y,r⟩ := ls (i+1)
  have l := q _ (im_iff.mpr ⟨_,natZ_in_omega i,rfl⟩) (inQ i)
  rw [e] at l
  exact minimal y ⟨i+1,r⟩ ((earlier_iff o r u).mp (mem_sep.mp l).2)

end
end VerificationMaster.Exclusion
