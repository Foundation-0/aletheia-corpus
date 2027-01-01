import SuslinSelect.Packing

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
def readBits (t : Z) := omegaZ.sep fun n => ev t n = natZ 1

theorem readBits_fn (m : ModelsZF D) : Fn D readBits := by
  have w := m.omega_mem
  have j := natZ_mem m 1
  unfold readBits
  model

theorem readBits_mem (m : ModelsZF D) (h : t ∈ sequences D K) : readBits t ∈ Cantor D :=
  mem_powers.mpr ⟨(readBits_fn m).val (stream.mp h).1,sep_subset⟩

theorem readBits_onto (b : Bound D K) (hx : x ∈ Cantor D) :
    ∃ t ∈ sequences D K, readBits t = x := by
  let m := b.zf
  have z := natZ_mem m 0
  have j := natZ_mem m 1
  have v := (mem_powers.mp hx).1
  let t := graphOn omegaZ (fun i => if i ∈ x then natZ 1 else natZ 0)
  have a : t ∈ D := graph_mem m m.omega_mem (by model)
  have f : IsFunc omegaZ K t := graph_fn (fun _ _ => b.omega (by
    split <;> exact natZ_in_omega _))
  refine ⟨_,stream.mpr ⟨a,f⟩,?_⟩
  ext i
  rw [readBits,mem_sep]
  by_cases h : i ∈ omegaZ
  · simp [h,t,ev_graph h,natZ_inj]
  exact iff_of_false (fun t => h t.1) (fun t => h ((mem_powers.mp hx).2 t))

theorem DataLim.bits {f : ℕ → Z} (h : DataLim f t) :
    RealLim (fun j => readBits (f j)) (readBits t) := by
  intro i b
  exact (h _ b).map fun _ l => by simp only [readBits,mem_sep,l]

theorem Bound.one (d : Bound D K) (h : t ∈ sequences D K) : fst D t ∈ sequences D K :=
  extract_data d.zf h (natZ_in_omega _)

theorem Bound.two (d : Bound D K) (h : t ∈ sequences D K) : snd D t ∈ sequences D K :=
  extract_data d.zf h (natZ_in_omega _)

theorem DataLim.one {f : ℕ → Z} (m : ModelsZF D) (h : DataLim f t) :
    DataLim (fun j => fst D (f j)) (fst D t) := h.extracts m (natZ_in_omega _)
theorem DataLim.two {f : ℕ → Z} (m : ModelsZF D) (h : DataLim f t) :
    DataLim (fun j => snd D (f j)) (snd D t) := h.extracts m (natZ_in_omega _)

theorem packed (d : Bound D K) (h : x ∈ Cantor D) (j : u ∈ sequences D K)
    (l : v ∈ sequences D K) :
    ∃ t ∈ sequences D K, readBits (fst D t) = x ∧ fst D (snd D t) = u ∧ snd D (snd D t) = v := by
  obtain ⟨a,g,c⟩ := readBits_onto d h
  obtain ⟨b,k,f,w⟩ := bundled d.zf d.label j l
  obtain ⟨t,q,r,s⟩ := bundled d.zf d.label g k
  exact ⟨t,q,by rwa [r],by rwa [s],by rwa [s]⟩

end
end VerificationMaster.SuslinSelect
