import Literature.CutMove
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}


theorem constancy (m : ModelsZF D) (u : IsMeasure D I U)
    {f : Z → Z} (d : Fn D f) (k : ∀ i ∈ I, f i ∈ Cantor D) :
    ∃ A ∈ U, ∀ i ∈ A, ∀ j ∈ A, f i = f j := by
  have old := u.internal
  have h (i) (b : i ∈ omegaZ) : AE U (fun j => i ∈ f j ↔ AE U fun v => i ∈ f v) := by
    have e := m.trans _ m.omega_mem b
    by_cases a : AE U fun v => i ∈ f v
    · exact a.mono u (fun _ _ z => iff_of_true z a)
    exact (AE.other a m u (by model)).mono u (fun _ _ z => iff_of_false z a)
  obtain ⟨A,a,t⟩ := AE.count m u (omega_small m (X := omegaZ) (fun _ z => z))
    (P := fun i j => i ∈ f j ↔ AE U fun v => i ∈ f v) (by model) h
  refine ⟨A,a,fun i b j c => ?_⟩
  ext n
  by_cases p : n ∈ omegaZ
  · exact (t _ b _ p).trans (t _ c _ p).symm
  have sub := (u.parts a).2
  exact iff_of_false (fun e => p ((mem_powers.mp (k _ (sub b))).2 e))
    (fun e => p ((mem_powers.mp (k _ (sub c))).2 e))

theorem no_section (m : ModelsZF D) (u : IsMeasure D I U)
    (h : ¬ Principal D I U) {f : Z → Z} (d : Fn D f) (k : ∀ i ∈ I, f i ∈ Cantor D)
    (z : ∀ i ∈ I, ∀ j ∈ I, f i = f j → i = j) : False := by
  obtain ⟨A,a,t⟩ := constancy m u d k
  obtain ⟨i,b⟩ := u.nonempty a
  have sub := (u.parts a).2
  apply h
  apply principal_of_singleton m u (i := i)
  apply u.upward _ a _ (mem_powers.mpr ⟨m.sing (m.trans _ (dom u) (sub b)),
    fun _ y => (mem_singleton.mp y).symm ▸ sub b⟩)
  exact fun _ e => mem_singleton.mpr (z _ (sub e) _ (sub b) (t _ e _ b))

end Cuts
end
end UniversalDet.Literature
