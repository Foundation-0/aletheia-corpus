import SuslinSelect.Analytic

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
def extract (D i t : Z) := graphOn omegaZ fun j => ev t (num D i j)
abbrev fst (D t : Z) := extract D (natZ 0) t
abbrev snd (D t : Z) := extract D (natZ 1) t

theorem extract_fn (m : ModelsZF D) (k : ℕ) : Fn D (extract D (natZ k)) := by
  have a := m.omega_mem
  have b := natZ_mem m k
  have c := table_mem m
  unfold extract num
  model

theorem extract_data (m : ModelsZF D) (a : t ∈ sequences D K) (b : i ∈ omegaZ) :
    extract D i t ∈ sequences D K := by
  obtain ⟨j,rfl⟩ := omegaZ_cases b
  exact stream.mpr ⟨(extract_fn m _).val (stream.mp a).1,graph_fn
    (fun _ h => value (stream.mp a).2 (num_mem m b h))⟩

theorem DataLim.extracts {f : ℕ → Z} (m : ModelsZF D) (h : DataLim f t) (b : i ∈ omegaZ) :
    DataLim (fun n => extract D i (f n)) (extract D i t) := by
  intro j a
  exact (h _ (num_mem m b a)).map (fun _ l => by unfold extract; rwa [ev_graph a,ev_graph a])

def bundle (D K t u : Z) := (prod omegaZ K).sep fun p =>
  ∃ i ∈ omegaZ, ∃ j ∈ omegaZ,
    p = pair (num D i j) (if i = natZ 0 then ev t j else ev u j)

theorem bundled (m : ModelsZF D) (k : K ∈ D) (a : t ∈ sequences D K) (b : u ∈ sequences D K) :
    ∃ v ∈ sequences D K, fst D v = t ∧ snd D v = u := by
  have z := natZ_mem m 0
  have l := (stream.mp a).1
  have r := (stream.mp b).1
  have q := table_mem m
  have w := m.omega_mem
  have old : bundle D K t u ∈ D := by
    apply Rel.sep m (m.product w k)
    have e := m.empty
    unfold num
    uniform
  let v := bundle D K t u
  have atv (i) (d : i ∈ omegaZ) (j) (e : j ∈ omegaZ) (x) :
      pair (num D i j) x ∈ v ↔ x = (if i = natZ 0 then ev t j else ev u j) := by
    constructor
    · intro h
      obtain ⟨_,_,f,_,g,c⟩ := mem_sep.mp h
      obtain ⟨p,rfl⟩ := pair_inj.mp c
      obtain ⟨rfl,rfl⟩ := (num_inj m d e f g).mp p
      rfl
    rintro rfl
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨num_mem m d e,by
      split
      · exact value (stream.mp a).2 e
      exact value (stream.mp b).2 e⟩,i,d,j,e,rfl⟩
  have fn : IsFunc omegaZ K v := by
    refine ⟨sep_subset,?_⟩
    intro n h
    obtain ⟨p,rfl⟩ := omegaZ_cases h
    have e := atv _ (natZ_in_omega p.unpair.1) _ (natZ_in_omega p.unpair.2)
    rw [num_eq m,Nat.pair_unpair] at e
    exact ⟨_,(e _).mpr rfl,fun _ => (e _).mp⟩
  have run (i) (f : i ∈ omegaZ) (j) (g : j ∈ omegaZ) :
      ev v (num D i j) = if i = natZ 0 then ev t j else ev u j :=
    ev_eq (isFunc_iff.mp fn).2.1 ((atv _ f _ g _).mpr rfl)
  refine ⟨_,stream.mpr ⟨old,fn⟩,?_,?_⟩
  · ext x
    constructor
    · intro h
      obtain ⟨i,g,rfl⟩ := mem_graphOn.mp h
      rw [run _ (natZ_in_omega _) i g,ite_eq_left rfl]
      exact entry (stream.mp a).2 g
    intro h
    obtain ⟨i,g,j,_,rfl⟩ := mem_prod.mp ((stream.mp a).2.1 h)
    exact pair_graphOn.mpr ⟨g,by rw [run _ (natZ_in_omega _) i g,ite_eq_left rfl,
      ev_eq (isFunc_iff.mp (stream.mp a).2).2.1 h]⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,g,rfl⟩ := mem_graphOn.mp h
    rw [run _ (natZ_in_omega _) i g,ite_eq_right (by simp [natZ_inj])]
    exact entry (stream.mp b).2 g
  intro h
  obtain ⟨i,g,j,_,rfl⟩ := mem_prod.mp ((stream.mp b).2.1 h)
  exact pair_graphOn.mpr ⟨g,by rw [run _ (natZ_in_omega _) i g,ite_eq_right (by simp [natZ_inj]),
    ev_eq (isFunc_iff.mp (stream.mp b).2).2.1 h]⟩

end
end VerificationMaster.SuslinSelect
