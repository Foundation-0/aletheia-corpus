import Foundations.Absorption
import UniversalDet.MeasureTrace

/-! Describe the exact inner family of countably complete measures by
a formula of set theory. Completeness here quantifies over lists in J. -/
namespace UniversalDet.Foundations.Point
noncomputable section
open ZFSet Search.Code Measure
variable {J I C U : Z} {ι : Type}

def Complete (J w I U : Z) :=
  ∀ f ∈ J, IsFunc w U f → ∃ B ∈ U, ∀ z ∈ J, z ∈ B ↔ z ∈ I ∧ allEntries w U f z

def TestUltra (J w I C U : Z) :=
  (∀ A ∈ U, A ∈ C) ∧ I ∈ U ∧ (∀ A ∈ U, ∃ z ∈ A, z ∈ A) ∧
  (∀ A ∈ U, ∀ B ∈ C, (∀ x ∈ A, x ∈ B) → B ∈ U) ∧
  (∀ A ∈ U, ∀ B ∈ U, ∃ D ∈ U, ∀ z ∈ J, z ∈ D ↔ z ∈ A ∧ z ∈ B) ∧
  (∀ A ∈ C, A ∈ U ∨ ∃ D ∈ U, ∀ z ∈ J, z ∈ D ↔ z ∈ I ∧ z ∉ A) ∧ Complete J w I U

theorem ultra_code (w i c u : ι) :
    Expressible (fun J v => TestUltra J (v w) (v i) (v c) (v u)) := by
  unfold TestUltra
  iterate 6
    apply Expressible.conj
    · firstOrder
  unfold Complete allEntries
  firstOrder

theorem complete_iff (m : ModelsZF J) (hi : I ∈ J) (hu : U ∈ J) :
    Complete J omegaZ I U ↔
      ∀ x : ℕ → Z, seqZ x ∈ J → (∀ n, x n ∈ U) → meet I x ∈ U := by
  have t {x : ℕ → Z} (v : ∀ n, x n ∈ U) (z : Z) (_ : z ∈ J) :
      z ∈ meet I x ↔ z ∈ I ∧ allEntries omegaZ U (seqZ x) z := by
    rw [meet,mem_sep,entries_iff v]
  constructor
  · intro r x h v
    let p : Play (Letter U) := fun i => ⟨_,v i⟩
    obtain ⟨B,hB,e⟩ := r _ h (play_isFunc p)
    have eq := Names.determine m (meet_mem m hi hu h v) (m.trans _ hu hB) (t v) e
    rwa [← eq]
  intro r f h g
  obtain ⟨p,rfl⟩ := isFunc_iff_play.mp g
  exact ⟨_,r (fun i => (p i).val) h (fun i => (p i).property),t (fun i => (p i).property)⟩

theorem ultra_iff (m : ModelsZF J) (hi : I ∈ J) (hc : C ∈ J) (hu : U ∈ J) :
    TestUltra J omegaZ I C U ↔ Ultra J I C U := by
  unfold TestUltra
  rw [complete_iff m hi hu]
  constructor
  · rintro ⟨s,i,p,u,t,d,c⟩
    refine ⟨fun {_} => s _,i,?_,fun _ a _ b k => u _ a _ b (fun _ h => k h),?_,?_,c⟩
    · intro h
      obtain ⟨z,k,_⟩ := p _ h
      exact notMem_empty _ k
    · intro A ha B hb
      obtain ⟨D,hD,l⟩ := t _ ha _ hb
      have eq := Names.determine m (m.intersection (m.trans _ hu ha) (m.trans _ hu hb))
        (m.trans _ hu hD) (fun _ _ => mem_inter) l
      rwa [← eq]
    intro A ha
    rcases d _ ha with h|⟨D,h,l⟩
    · exact .inl h
    have eq := Names.determine m (m.difference hi (m.trans _ hc ha))
      (m.trans _ hu h) (fun _ _ => mem_sdiff) l
    exact .inr (eq ▸ h)
  intro u
  refine ⟨fun _ h => u.onAlgebra h,u.unit,?_,fun A h B k l =>
    u.upward A h B k (fun {_} => l _),fun A h B k => ⟨_,u.inter A h B k,fun _ _ => mem_inter⟩,
    fun A h => (u.decides A h).imp_right (fun k => ⟨_,k,fun _ _ => mem_sdiff⟩),u.complete⟩
  intro A h
  by_contra k
  have eq : A = ∅ := by
    ext x
    exact ⟨fun e => (k ⟨_,e,e⟩).elim,fun e => (notMem_empty _ e).elim⟩
  exact u.proper (eq ▸ h)

def family (J I C : Z) := (C.powerset ∩ J).sep (Ultra J I C)

theorem mem_family : U ∈ family J I C ↔ U ∈ J ∧ Ultra J I C U :=
  ⟨fun h => ⟨(mem_inter.mp (mem_sep.mp h).1).2,(mem_sep.mp h).2⟩,
    fun h => mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr h.2.onAlgebra,h.1⟩,h.2⟩⟩

theorem family_in (m : ModelsZF J) (hi : I ∈ J) (hc : C ∈ J) : family J I C ∈ J := by
  have eq : family J I C = (C.powerset ∩ J).sep (TestUltra J omegaZ I C) := by
    ext U
    rw [family,mem_sep,mem_sep]
    exact and_congr_right fun k => (ultra_iff m hi hc (mem_inter.mp k).2).symm
  rw [eq]
  exact (ultra_code (ι := Option (Fin 3)) (some 0) (some 1) (some 2) none).sep
    m (m.power _ hc) ![omegaZ,I,C] (by intro i; fin_cases i; exact m.omega_mem; exact hi; exact hc)

end
end UniversalDet.Foundations.Point
