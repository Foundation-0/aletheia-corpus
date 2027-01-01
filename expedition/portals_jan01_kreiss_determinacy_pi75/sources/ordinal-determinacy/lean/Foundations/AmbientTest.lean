import Foundations.SimulationWitness

/-! View the graph of a map between full rank segments as a test
in the ambient transitive world. -/
namespace UniversalDet.Foundations.Simulation
noncomputable section
open ZFSet OrdinalDefinition
variable {M S T D X Y : Z} {j : Z → Z} {η ζ : Ord}

theorem power_eq (hx : X ∈ rankIn M η) :
    X.powerset ∩ rankIn M η = X.powerset ∩ M := by
  ext z
  simp only [mem_inter,mem_powerset,rankIn_iff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(rank_mono h.1).trans_lt (rankIn_iff.mp hx).2⟩⟩

theorem capacity (v : ModelsZF (rankIn M η)) (hx : X ∈ rankIn M η) :
    Capacity M (rankIn M η) X := by
  have p := v.product v.omega_mem hx
  have s : Space M X ∈ rankIn M η := by
    unfold Space; rw [← power_eq p]; exact v.power _ p
  exact ⟨hx,v.omega_mem,s,by rw [← power_eq s]; exact v.power _ s⟩

theorem expand {R : Z → Prop} {A : Z} {n : ℕ}
    (t : T.IsTransitive) (hs : Space M X ∈ T) (ha : A ∈ T)
    (k : Table T (natZ n) X A R) : Table M (natZ n) X A R := by
  intro p hp
  exact ⟨fun h => (k p (t _ ha h)).mp h,fun h => (k p (t _ hs (space hp h.1))).mpr h⟩

theorem Frame.enlarge (f : Frame M S T S X j) (hs : Space M (j X) ∈ T)
    {R : Rule} (k : Step (op R) T omegaZ (graphOn S j) X (j X)) :
    Step (op R) M omegaZ (graphOn S j) X (j X) := by
  intro n hn B _ b _ C _ c _ x y
  obtain ⟨u,rfl⟩ := pair_graphOn.mp x
  obtain ⟨v,rfl⟩ := pair_graphOn.mp y
  obtain ⟨i,rfl⟩ := omegaZ_cases hn
  obtain ⟨A,ha,a,h,g,left,right⟩ := k _ hn _ (f.inc u) _ (f.elem.maps u)
    _ (f.inc v) _ (f.elem.maps v) x y
  exact ⟨_,f.sub ha,_,f.sub h,g,expand f.dst (f.inc f.cap.2.2.1) ha left,
    expand f.dst hs h right⟩

theorem ambient (m : ModelsZF M) (v : ModelsZF (rankIn M η)) (w : ModelsZF (rankIn M ζ))
    (le : η ≤ ζ) (e : Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j)
    (fix : ∀ i ∈ omegaZ, j i = i) (hx : X ∈ rankIn M η) :
    Test M omegaZ (graphOn (rankIn M η) j) X (j X) := by
  have inc : rankIn M η ⊆ rankIn M ζ :=
    fun _ h => rankIn_iff.mpr ⟨(rankIn_iff.mp h).1,(rankIn_iff.mp h).2.trans_le le⟩
  have f : Frame M (rankIn M η) (rankIn M ζ) (rankIn M η) X j :=
    ⟨m,v.trans,v.trans,w.trans,fun _ h => h,inc,fun _ h => (rankIn_iff.mp h).1,capacity v hx,e,fix⟩
  have hs := (capacity w (e.maps hx)).2.2.1
  obtain ⟨⟨total,u,nat,mem,act⟩,eq,elem,neg,conj,ex⟩ := f.witness
  refine ⟨⟨total,u,nat,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro p _ q _ A _ a _ x y
    obtain ⟨s,rfl⟩ := pair_graphOn.mp x
    obtain ⟨t,rfl⟩ := pair_graphOn.mp y
    exact e.mem s t
  · intro n hn p hp fn
    obtain ⟨k,rfl⟩ := omegaZ_cases hn
    have ps := v.trans _ f.cap.2.2.1 (space hp fn)
    obtain ⟨q,hq,r⟩ := act _ hn p (inc ps) fn
    exact ⟨_,f.sub hq,r⟩
  · exact f.enlarge (R := fun U i k p => Match U i k p Eq) hs eq
  · exact f.enlarge (R := fun U i k p => Match U i k p (· ∈ ·)) hs elem
  · exact f.enlarge (R := fun _ B _ p => p ∉ B) hs neg
  · exact f.enlarge (R := fun _ B C p => p ∈ B ∧ p ∈ C) hs conj
  exact f.enlarge (R := fun _ B _ p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q) hs ex

end
end UniversalDet.Foundations.Simulation
