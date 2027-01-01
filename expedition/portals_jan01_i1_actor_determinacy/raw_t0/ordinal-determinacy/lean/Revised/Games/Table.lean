import Expanded.Outer

/-! An internal table for the two kinds of binary strategy. Each code
is a subset of a countable set, including one entry tagging the seat.
The table pairs the code index with all internal plays following it. -/
namespace UniversalDet.Revised.Games
noncomputable section
open ZFSet Search.Code Search.Code.Small Companion TA Boundary Integration Foundations
open Classical
variable {W D K H I e F R i j p u : Z} {Ω : Cardinal.{0}}

abbrev bits := natZ 2
abbrev Move := Letter bits
def roster (W : Z) := prod (Positions W bits) omegaZ
def marker (b : Seat) := pair (posZ ([] : List Move)) (natZ (if b = .first then 2 else 3))
def label (b : Seat) (s : Strategy Move) := insert (marker b) (strategyZ s)
theorem bits_mem (m : ModelsZF W) : bits ∈ W := natZ_mem m _
theorem sub : bits ⊆ omegaZ :=
  (isOrdinal_toZFSet _).subset_of_mem (natZ_in_omega _)
theorem roster_mem (m : ModelsZF W) : roster W ∈ W :=
  m.product (positions_in m (bits_mem m)) m.omega_mem

theorem strategy (m : ModelsZF W) (s : Strategy Move) :
    IsFunc (Positions W bits) bits (strategyZ s) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨l,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨position m (bits_mem m) l,(s l).property⟩
  intro p hp
  obtain ⟨l,rfl⟩ := as_list hp
  exact ⟨_,(strategyZ_at s l _).mpr rfl,fun _ h => ((strategyZ_at s l _).mp h).symm⟩

theorem decode (m : ModelsZF W) (h : IsFunc (Positions W bits) bits u) :
    ∃ s : Strategy Move, strategyZ s = u := by
  let s : Strategy Move := fun l => ⟨ev u (posZ l),value h (position m (bits_mem m) l)⟩
  refine ⟨s,Match.agree (strategy m s) h (isFunc_iff.mp h).2.1 ?_ (fun _ z => z)⟩
  intro z hz
  obtain ⟨l,rfl⟩ := mem_range.mp hz
  exact entry h (position m (bits_mem m) l)

theorem tagged (m : ModelsZF W) (b : Seat) {s : Strategy Move} (a : strategyZ s ∈ W) :
    label b s ∈ powers W (roster W) := by
  have t := bits_mem m
  have l : marker b ∈ roster W := pair_mem_prod.mpr
    ⟨position m t ([] : List Move),natZ_in_omega _⟩
  refine mem_powers.mpr ⟨m.adjoin (m.trans _ (roster_mem m) l) a,?_⟩
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|h
  · exact l
  obtain ⟨k,rfl⟩ := mem_range.mp h
  exact pair_mem_prod.mpr ⟨position m t k,sub (s k).property⟩

theorem unmarked (b : Seat) (s : Strategy Move) : marker b ∉ strategyZ s := by
  intro h
  have k := (strategyZ_at s [] _).mp h
  have e := (s []).property
  rw [k] at e
  have n := natZ_lt.mp e
  split at n <;> omega

theorem injective {b c : Seat} {s t : Strategy Move} (h : label b s = label c t) :
    b = c ∧ s = t := by
  have z : marker b ∈ label c t := h ▸ show marker b ∈ label b s from mem_insert _ _
  have l := natZ_inj.mp (pair_inj.mp ((mem_insert_iff.mp z).resolve_right (unmarked b t))).2
  have k : b = c := by cases b <;> cases c <;> simp_all
  refine ⟨k,?_⟩
  funext p
  have a : pair (posZ p) (s p).val ∈ strategyZ s := (strategyZ_at s p _).mpr rfl
  have w : pair (posZ p) (s p).val ∈ label c t :=
    h ▸ show pair (posZ p) (s p).val ∈ label b s from mem_insert_iff.mpr (.inr a)
  have r := (mem_insert_iff.mp w).resolve_left (fun e => unmarked c s (e ▸ a))
  exact Subtype.ext ((strategyZ_at t p _).mp r).symm

def table (W I F : Z) (b : Seat) := filterPairs (prod I (sequences W bits)) fun i p =>
  ∃ t ∈ W, IsFunc (Positions W bits) bits t ∧
    ∃ z ∈ W, pair i z ∈ F ∧ marker b ∈ z ∧
      (∀ x ∈ t, x ∈ z) ∧ (∀ x ∈ z, x = marker b ∨ x ∈ t) ∧
      Acts omegaZ bits (Positions W bits) (rounds b) t p

set_option maxHeartbeats 1600000 in
theorem table_mem (m : ModelsZF W) (hi : I ∈ W) (hf : F ∈ W) (b : Seat) :
    table W I F b ∈ W := by
  have a := bits_mem m
  have h := positions_in m a
  have z : marker b ∈ W :=
    m.ordered (posZ_internal m a ([] : List Move)) (natZ_mem m _)
  have r := rounds_mem m b
  have v := m.omega_mem
  let data := ![Positions W bits,bits,F,marker b,omegaZ,rounds b]
  have hv : InModel W data := by
    intro j
    fin_cases j
    · exact h
    · exact a
    · exact hf
    · exact z
    · exact v
    exact r
  let pred : Forcing.Binary (Fin 6) := fun M f i p =>
    ∃ t ∈ M, IsFunc (f 0) (f 1) t ∧
      ∃ z ∈ M, pair i z ∈ f 2 ∧ f 3 ∈ z ∧
        (∀ x ∈ t, x ∈ z) ∧ (∀ x ∈ z, x = f 3 ∨ x ∈ t) ∧
        Acts (f 4) (f 1) (f 0) (f 5) t p
  have code : Forcing.Definable pred := by
    intro β f i p
    unfold pred Acts
    firstOrder
  exact internal_pairs m (m.product hi (sequences_in m a)) (@code) hv

theorem table_iff (m : ModelsZF W) {b : Seat} {x : Play Move} (hi : i ∈ I)
    (hx : playZ x ∈ W) : pair i (playZ x) ∈ table W I F b ↔
      ∃ s : Strategy Move, strategyZ s ∈ W ∧ pair i (label b s) ∈ F ∧ Follows b s x := by
  rw [table,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨hi,all_sequences x hx⟩)]
  constructor
  · rintro ⟨t,ht,fn,z,_,f,h,d,k,p⟩
    obtain ⟨s,rfl⟩ := decode m fn
    have a : z = label b s := by
      ext y
      exact ⟨fun l => mem_insert_iff.mpr (k _ l),fun l =>
        (mem_insert_iff.mp l).elim (fun e => e ▸ h) (d _)⟩
    exact ⟨s,ht,a ▸ f,(acts_iff m (bits_mem m) b s x).mp p⟩
  rintro ⟨s,hs,f,p⟩
  exact ⟨_,hs,strategy m s,_,(mem_powers.mp (tagged m b hs)).1,f,mem_insert _ _,
    fun _ l => mem_insert_iff.mpr (.inr l),fun _ l => mem_insert_iff.mp l,
    (acts_iff m (bits_mem m) b s x).mpr p⟩

end
end UniversalDet.Revised.Games
