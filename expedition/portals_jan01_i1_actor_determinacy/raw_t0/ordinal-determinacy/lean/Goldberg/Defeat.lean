import Goldberg.Path

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

theorem defeat (m : ModelsZF D) (ad : AD D) (p : P ∈ D)
    (i : I ∈ D) (o : I.IsOrdinal) (h : σ ∈ Cantor D) :
    ∃ b ∈ Cantor D, Miss D I P σ b := by
  by_contra! bad
  obtain ⟨R,d,_,r⟩ := Pullback.coded m (cantor_mem m) i
    (walk_pred m p (mem_powers.mp h).1 (natZ_mem m 0))
  let A := fun b => I.sep fun a => pair b a ∈ R
  let g := fun b => firstIn (A b)
  have f : Fn D A := by unfold A; model
  have gf : Fn D g := by unfold g firstIn; model
  have t (b) (v : b ∈ Cantor D) : g b ∈ I ∧ Walk D P σ (natZ 0) b (g b) := by
    obtain ⟨a,k,l⟩ := not_not.mp (bad _ v)
    have u : g b ∈ A b := Cuts.first m i o (f.val (mem_powers.mp v).1) sep_subset
      ⟨_,mem_sep.mpr ⟨k,(r _ _).mpr ⟨v,k,l⟩⟩⟩
    exact ((r _ _).mp (mem_sep.mp u).2).2
  apply Cuts.no_rank m ad i o gf (fun _ v => (t _ v).1)
  intro b v c w e
  exact path_unique m v w (t _ v).2 (e.symm ▸ (t _ w).2)

def Defeats (D I P c : Z) :=
  c ∈ D ∧ IsFunc (Cantor D) (Cantor D) c ∧ ∀ σ ∈ Cantor D, Miss D I P σ (ev c σ)

theorem internal_defeat (m : ModelsZF D) (ad : AD D) (p : P ∈ D)
    (i : I ∈ D) (o : I.IsOrdinal) (h : Represented D K (Miss D I P)) :
    ∃ c, Defeats D I P c := by
  obtain ⟨T,t,e⟩ := h
  have a := cantor_mem m
  obtain ⟨R,d,b,r⟩ := Pullback.coded m a a (miss_pred m p i)
  have s : Suslin D R := by
    refine ⟨d,b,K,T,t,?_⟩
    intro x u y v
    rw [r,and_iff_right u,and_iff_right v]
    exact e _ u _ v
  obtain ⟨c,l,f,g⟩ := SuslinSelect.select m s (mem_powers.mpr ⟨a,fun _ x => x⟩) (by
    intro x j
    obtain ⟨y,k,u⟩ := defeat m ad p i o j
    exact ⟨_,k,(r _ _).mpr ⟨j,k,u⟩⟩)
  exact ⟨_,l,f,fun _ j => ((r _ _).mp (g _ j)).2.2⟩

theorem prev_index (i : ℕ) : ⋃₀ (natZ (i+1)) = natZ i := by
  rw [natZ_step]
  ext z
  rw [mem_sUnion]
  constructor
  · rintro ⟨y,t,v⟩
    rcases mem_insert_iff.mp t with rfl|u
    · exact v
    exact (show (natZ i).IsOrdinal from isOrdinal_toZFSet _).mem_trans v u
  exact fun e => ⟨_,mem_insert _ _,e⟩

theorem prepend_walk (m : ModelsZF D) {k : ℕ} (h : σ ∈ Cantor D)
    (v : kid D σ (natZ k ∈ b) = τ)
    (e : natZ k ∈ b ↔ a ∈ ev P (root D σ)) (w : Walk D P τ (natZ (k+1)) b a) :
    Walk D P σ (natZ k) b a := by
  obtain ⟨Q,d,f⟩ := w
  let g := fun i => if i = natZ 0 then σ else ev Q (⋃₀ i)
  let R := graphOn omegaZ g
  have a' := (mem_powers.mp h).1
  have z := natZ_mem m 0
  have j : R ∈ D := graph_mem m m.omega_mem (by unfold g; model)
  have l : ev R (natZ 0) = σ := by rw [ev_graph (natZ_in_omega _)]; simp [g]
  have r (i : ℕ) : ev R (natZ (i+1)) = ev Q (natZ i) := by
    rw [ev_graph (natZ_in_omega _)]
    simp [g,natZ_inj,prev_index]
  refine ⟨R,j,?_,l,?_⟩
  · intro i t
    obtain ⟨_|i,rfl⟩ := omegaZ_cases t
    · rwa [l]
    rw [r]
    exact f.1 _ (natZ_in_omega _)
  intro i t
  obtain ⟨i,rfl⟩ := omegaZ_cases t
  rw [← natZ_step,bit_nat m]
  cases i with
  | zero => rw [l,r,Nat.add_zero,f.2.1]; exact ⟨v.symm,e⟩
  | succ i =>
    rw [r,r,show k + (i+1) = k+1+i by omega]
    exact follow_at m f i

end
end VerificationMaster.Goldberg
