import Foundations.RankCapture
import Foundations.ReflectedAxioms

/-! The union of the Berkeley sections satisfies ZF under the tower
and sequence-closure conditions used to prove rank capture. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M a b : Z} {δ : Ord}
  (m : ModelsZFC M) (high : Companion.Abundant M) (large : LargeSections M)
include m high large

theorem definitions : Levy.Definitions M (N M).carrier := by
  intro α ha B h
  obtain ⟨γ,k,w⟩ := (component_mem m.1).mp (rank_mem m high large ha)
  have t := component_zf m.1 k
  exact into m.1 k (Construct.definable_in t w t.empty h)

theorem together (ha : a ∈ (N M).carrier) (hb : b ∈ (N M).carrier) :
    ∃ γ : Ord, γ.toZFSet ∈ M ∧ a ∈ component M γ.toZFSet ∧ b ∈ component M γ.toZFSet := by
  obtain ⟨γ,_,k,_,w⟩ := capture m high large
    (m.1.pair _ (sub M ha) _ (sub M hb)) (m.1.rankOrdinal (sub M ha))
  exact ⟨γ,k,w _ (mem_pair.mpr (.inl rfl)) ha,w _ (mem_pair.mpr (.inr rfl)) hb⟩

theorem powers (ha : a ∈ (N M).carrier) :
    a.powerset ∩ (N M).carrier ∈ (N M).carrier := by
  obtain ⟨γ,_,k,_,w⟩ := capture m high large
    (m.1.power _ (sub M ha)) (m.1.rankOrdinal (sub M ha))
  have eq : a.powerset ∩ (N M).carrier = a.powerset ∩ component M γ.toZFSet := by
    ext x
    rw [mem_inter,mem_inter]
    exact and_congr_right fun l => ⟨fun z => w _ (mem_inter.mpr ⟨l,sub M z⟩) z,
      fun z => into m.1 k z⟩
  rw [eq]
  exact into m.1 k ((component_zf m.1 k).power _
    (w _ (mem_inter.mpr ⟨mem_powerset.mpr (fun _ h => h),sub M ha⟩) ha))

theorem union_zf : ModelsZF (N M).carrier where
  trans := transitive m.1
  empty := ordinals m.1 m.1.empty (by simp)
  pair := by
    intro a ha b hb
    obtain ⟨γ,k,u,v⟩ := together m high large ha hb
    exact into m.1 k ((component_zf m.1 k).pair _ u _ v)
  union := by
    intro a ha
    obtain ⟨γ,k,u⟩ := (component_mem m.1).mp ha
    exact into m.1 k ((component_zf m.1 k).union _ u)
  power := fun _ ha => powers m high large ha
  infinity := omegaZ_eq ▸ (ordinals m.1 m.1.omega_mem (isOrdinal_toZFSet Ordinal.omega0) :
    omegaZ ∈ (N M).carrier)
  sep := Levy.separates m.1 (describes m.1) (transitive m.1) (definitions m high large)
  repl := Levy.replaces m.1 (describes m.1) (transitive m.1) (definitions m high large)

omit high large in
theorem model (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (supply : Cross.Supply M) (sc : SupercompactIn M δ) (s : OrdinaryTower M δ)
    (r : RepresentsAll s) (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a) :
    ModelsZF (N M).carrier :=
  union_zf m (abundant m.1 unb supply) (large_sections m cnt unb supply sc s r ord)

omit large in
theorem model_of_comparison (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) {s : OrdinaryTower M δ} (h : CanonicalAt s N) :
    ModelsZF (N M).carrier :=
  union_zf m high (large_of_comparison m cnt unb sc h)

end
end UniversalDet.Foundations.Berkeley
