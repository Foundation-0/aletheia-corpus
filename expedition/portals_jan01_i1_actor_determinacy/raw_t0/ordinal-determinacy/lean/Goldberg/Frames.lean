import Goldberg.Progress

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

def snapshot (D S F : Z) := joinReal D (graphOn omegaZ fun i => ev F (viewAt D S i))

def readFrame (D S r : Z) := ⋃₀ ((Fusion.maps D (Cantor D) (Cantor D)).sep fun F =>
  Lip D F ∧ snapshot D S F = r)

theorem snapshot_fn (m : ModelsZF D) (s : S ∈ D) : Fn D (snapshot D S) := by
  have q := table_mem m
  have w := m.omega_mem
  have z := natZ_mem m 0
  have f : Fn D (width D) := by unfold width Heights.fst num; model
  have g : Fn D (item D) := by unfold item Heights.snd num; model
  have r : Fn D (viewAt D S) := by unfold viewAt; model
  unfold snapshot joinReal num
  model

theorem frame_fn (m : ModelsZF D) (s : S ∈ D) : Fn D (readFrame D S) := by
  have a := cantor_mem m
  have b := Fusion.maps_old m a a
  have o := m.omega_mem
  have f := snapshot_fn m s
  unfold readFrame Lip Prefix
  uniform

theorem snapshot_real (m : ModelsZF D) (s : S ∈ D) (f : F ∈ D) : snapshot D S F ∈ Cantor D :=
  mem_powers.mpr ⟨(snapshot_fn m s).val f,by unfold snapshot joinReal; exact sep_subset⟩

theorem snapshot_at (m : ModelsZF D) (s : Dense D S) (g : Lip D F) (t : i ∈ omegaZ) :
    col D i (snapshot D S F) = ev F (viewAt D S i) := by
  let Q := graphOn omegaZ fun i => ev F (viewAt D S i)
  have e : ev Q i = ev F (viewAt D S i) := ev_graph t
  exact (unjoin m t (e.symm ▸ value g.1 (view_real s i))).trans e

theorem snapshot_inj (m : ModelsZF D) (s : Dense D S) (u : Lip D F) (v : Lip D G)
    (e : snapshot D S F = snapshot D S G) : F = G := by
  apply Coding.graph_ext u.1 v.1
  intro x a
  ext j
  by_cases t : j ∈ omegaZ
  · obtain ⟨n,rfl⟩ := omegaZ_cases t
    have b := natZ_in_omega (n+1)
    have l := natZ_lt.mpr (Nat.lt_succ_self n)
    obtain ⟨i,h,_,p⟩ := tune m s b a
    have z := view_real s i
    rw [u.2 _ a _ z _ b p _ l,v.2 _ a _ z _ b p _ l,← snapshot_at m s u h,e,snapshot_at m s v h]
  exact iff_of_false (fun h => t ((mem_powers.mp (value u.1 a)).2 h))
    (fun h => t ((mem_powers.mp (value v.1 a)).2 h))

theorem recover (m : ModelsZF D) (s : Dense D S) (f : F ∈ D) (u : Lip D F) :
    readFrame D S (snapshot D S F) = F := by
  apply singleton_union (Fusion.maps_iff.mpr ⟨f,u.1⟩)
  intro G _
  exact ⟨fun h => snapshot_inj m s h.1 u h.2,by rintro rfl; exact ⟨u,rfl⟩⟩

end
end VerificationMaster.Goldberg
