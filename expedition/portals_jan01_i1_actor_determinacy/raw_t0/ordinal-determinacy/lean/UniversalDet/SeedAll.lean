import UniversalDet.SeedStep
import UniversalDet.LimitRowFormula

/-! From arbitrarily prescribed conditions to all generics. The
larger generic is not required to contain an arbitrary smaller filter. -/
namespace UniversalDet
open ZFSet Iteration Columns Search.Code.Collapse Forcing
noncomputable section
variable {M N P R t g : Z} {γ δ θ : Ord} {j : Z → Z}

theorem Forcing.Base.dense_truth {α : Type} [Fintype α] (b : Base M P R)
    (ht : IsTop P R t) {C : Z → (α → Z) → Prop} (code : Expressible C)
    {v : α → Z} (hv : InModel M v)
    (through : ∀ p ∈ P, ∃ h, Generic M P R h ∧ p ∈ h ∧ C (extension M h) v)
    (gen : Generic M P R g) : C (extension M g) v := by
  obtain ⟨φ,expr⟩ := code
  have known : InModel M (check t ∘ v) := fun i => check_mem b.model (b.point ht.1) (hv i)
  have test {h : Z} (hh : Generic M P R h) :
      Holds (extension M h) φ (val h ∘ check t ∘ v) ↔ C (extension M h) v := by
    rw [show val h ∘ check t ∘ v = v from funext fun i => val_check (ht.member hh) _]
    exact expr _ (b.transitive h) _ _ (fun i => b.ground hh (hv i))
  by_contra neg
  have k : Holds (extension M g) (.neg φ) (val g ∘ check t ∘ v) :=
    fun a => neg ((test gen).mp a)
  obtain ⟨p,hp,u⟩ := (b.truth gen (.neg φ) _ known).mp k
  obtain ⟨h,hh,ph,q⟩ := through p (gen.cond p hp)
  exact b.sound hh ph (.neg φ) _ known u ((test hh).mpr q)

theorem Columns.Ground.top (r : Ground M γ δ) (pos : 0 < γ) :
    IsTop (order M γ δ) (reverse (order M γ δ)) ∅ :=
  ⟨r.empty pos,fun _ hp => reverse_mem.mpr
    ⟨hp,r.empty pos,fun _ e => (notMem_empty _ e).elim⟩⟩

theorem Rows.elementary (m : ModelsZF M) (n : ModelsZF N)
    (e : Elementary (fun _ => False) M N id) (hg : γ.toZFSet ∈ M) :
    Rows.Level M γ ↔ Rows.Level N γ := by
  rw [← Rows.test_iff m hg,← Rows.test_iff n (show γ.toZFSet ∈ N from e.maps hg)]
  exact (Rows.test_code 0 1).transfer e m.trans n.trans ![omegaZ,γ.toZFSet]
    (by intro i; fin_cases i; exact m.omega_mem; exact hg)

namespace Seed
theorem Step.all (s : Step M N γ δ θ j) (count : (N : Set Z).Countable)
    (gen : Generic M (order M γ δ) (reverse (order M γ δ)) g) :
    Rows.Level (extension M g) δ := by
  have ht := s.lower.top (Ordinal.omega0_pos.trans s.lower.infinite)
  have b := s.lower.base
  apply (Rows.test_iff (b.zf gen) (b.ground gen s.lower.height)).mp
  let v := ![omegaZ,δ.toZFSet]
  have hv : InModel M v := by
    intro i; fin_cases i; exact b.model.omega_mem; exact s.lower.height
  apply b.dense_truth ht (Rows.test_code 0 1) hv _ gen
  intro p hp
  obtain ⟨h,hh,ph⟩ := s.upper.base.through count (s.project.sub hp)
  have k := s.projected hh
  exact ⟨_,k,mem_inter.mpr ⟨ph,hp⟩,
    (Rows.test_iff (b.zf k) (b.ground k s.lower.height)).mpr (s.raised hh)⟩

end Seed
end
end UniversalDet
