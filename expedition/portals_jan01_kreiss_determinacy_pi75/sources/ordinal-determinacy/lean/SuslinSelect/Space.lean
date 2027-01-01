import Literature.Seeds

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
def Space (D K : Z) := prod (Cantor D) (prod (Cantor D) (sequences D K))

def At (T x y t : Z) := pair x (pair y t) ∈ T

def Agree (n y t z u : Z) :=
  ∀ i ∈ n, (i ∈ y ↔ i ∈ z) ∧ ev t i = ev u i

/-- The complement of T is open in the relative product of the two
Cantor spaces and the ordinal sequence space of the transitive world. -/
structure Closed (D K T : Z) : Prop where
  labels : K ∈ D
  ord : K.IsOrdinal
  old : T ∈ D
  typed : T ⊆ Space D K
  limit : ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, ∀ t ∈ sequences D K,
    (∀ n ∈ omegaZ, ∃ a ∈ Cantor D, ∃ b ∈ Cantor D, ∃ u ∈ sequences D K,
      At T a b u ∧ (∀ i ∈ n, i ∈ x ↔ i ∈ a) ∧ Agree n y t b u) → At T x y t

def Projection (D K T x y : Z) := ∃ t ∈ sequences D K, At T x y t

def Suslin (D R : Z) :=
  R ∈ D ∧ R ⊆ prod (Cantor D) (Cantor D) ∧
  ∃ K T, Closed D K T ∧ ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
    pair x y ∈ R ↔ Projection D K T x y

def DensePairs (D U P : Z) :=
  ∀ A ∈ pos D U P, ∀ R ∈ D, R ⊆ prod A (Cantor D) →
    (∀ x ∈ A, ∃ y ∈ Cantor D, pair x y ∈ R) →
    ∃ B ∈ pos D U P, B ⊆ A ∧ ∃ S, Suslin D S ∧ S ⊆ R ∧
      ∀ x ∈ B, ∃ y ∈ Cantor D, pair x y ∈ S

theorem Space.old (m : ModelsZF D) (k : K ∈ D) : Space D K ∈ D :=
  m.product (cantor_mem m) (m.product (cantor_mem m) (sequences_in m k))

theorem Closed.types (c : Closed D K T) (a : At T x y t) :
    x ∈ Cantor D ∧ y ∈ Cantor D ∧ t ∈ sequences D K := by
  obtain ⟨b,h⟩ := pair_mem_prod.mp (c.typed a)
  exact ⟨b,pair_mem_prod.mp h⟩

theorem stream : t ∈ sequences D K ↔ t ∈ D ∧ IsFunc omegaZ K t :=
  ⟨fun h => ⟨(mem_powers.mp (mem_sep.mp h).1).1,(mem_sep.mp h).2⟩,
    fun h => mem_sep.mpr ⟨mem_powers.mpr ⟨h.1,h.2.1⟩,h.2⟩⟩

theorem Agree.refl : Agree n y t y t := fun _ _ => ⟨Iff.rfl,rfl⟩

theorem Agree.trans (h : Agree n y t z u) (g : Agree n z u x v) :
    Agree n y t x v :=
  fun _ b => ⟨(h _ b).1.trans (g _ b).1,(h _ b).2.trans (g _ b).2⟩

theorem Agree.symm (h : Agree n y t z u) : Agree n z u y t :=
  fun _ b => ⟨(h _ b).1.symm,(h _ b).2.symm⟩

theorem Agree.weaken (h : Agree n y t z u) (b : i ∈ n) (o : n.IsOrdinal) :
    Agree i y t z u := fun _ a => h _ (o.mem_trans a b)

end
end VerificationMaster.SuslinSelect
