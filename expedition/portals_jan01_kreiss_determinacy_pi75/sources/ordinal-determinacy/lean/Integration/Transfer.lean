import Integration.Model

/-! Isolate cover and transfer. No such input is used in canonical. -/
namespace UniversalDet.Integration
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
variable {D I J U V X Y K W F G R i j : Z}

open Foundations TA.Application
variable {Ω : Cardinal.{0}} {δ : Ord}

def Cover37 (W : Z) :=
  ModelsZFC W → UnboundedSupercompacts W → ∀ δ, ExtendibleIn W δ →
    (∃ κ < δ, SupercompactIn W κ) → Cover W (Berkeley.N W).carrier δ

theorem cover_only (h : Berkeley37 W) : Cover37 W :=
  fun w l δ d b => (h w l δ d b).1

theorem Joint.approx (r : Joint Ω D K W) (d : ExtendibleIn W δ)
    (small : ∃ κ < δ, ExtendibleIn W κ) : Approx.Property W D δ := by
  rw [r.identity]
  exact r.approximation _ d small

/-- Just one gap with cover suffices. Approximation already belongs
to the actual joint witness. -/
theorem Joint.transfer_at (r : Joint Ω D K W) (d : ExtendibleIn W δ)
    (s : ∃ κ < δ, ExtendibleIn W κ) (c : Cover W D δ) (t : Hamkins39 W) :
    (∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧ UnboundedExtendibles D := by
  have l := r.exteriorLarge
  have w := r.zfc
  have f := t w (unbounded_supercompacts w.1 l) δ (inaccessible w d) D r.inner c (r.approx d s)
  refine ⟨f,?_⟩
  intro α a
  have h : (max α δ).toZFSet ∈ W := by
    rcases le_total α δ with k|k
    · rw [max_eq_right k]
      exact d.2.1.1
    · rw [max_eq_left k]
      exact r.inner.sub a
  obtain ⟨η,k,p⟩ := l _ h
  exact ⟨η,(le_max_left _ _).trans_lt k,f η ((le_max_right _ _).trans_lt k) p⟩

theorem Joint.transfer (r : Joint Ω D K W) (c : Cover37 W) (t : Hamkins39 W) :
    UnboundedExtendibles D ∧
    ∃ δ, ExtendibleIn W δ ∧ Inaccessible W δ ∧ Cover W D δ ∧ Approx.Property W D δ ∧
      ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η := by
  obtain ⟨κ,_,u⟩ := r.exteriorLarge Ordinal.omega0 r.zfc.1.omega_mem
  obtain ⟨δ,k,d⟩ := r.exteriorLarge κ u.2.1.1
  have cov : Cover W D δ := by
    rw [r.identity]
    exact c r.zfc (unbounded_supercompacts r.zfc.1 r.exteriorLarge) δ d
      ⟨κ,k,supercompact_of_extendible r.zfc.1 u⟩
  have s : ∃ κ < δ, ExtendibleIn W κ := ⟨κ,k,u⟩
  obtain ⟨f,l⟩ := r.transfer_at d s cov t
  exact ⟨l,δ,d,inaccessible r.zfc d,cov,r.approx d s,f⟩

theorem with_extendibles (v : Vopenka Ω) (h : Berkeley.TowerTheorem)
    (n : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ)
    (c : ∀ W, Cover37 W) (t : ∀ W, Hamkins39 W) :
    ∃ D K W, Joint Ω D K W ∧ UnboundedExtendibles D ∧
      ∃ δ, ExtendibleIn W δ ∧ Inaccessible W δ ∧ Cover W D δ ∧ Approx.Property W D δ ∧
        ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η := by
  obtain ⟨D,K,W,r⟩ := joint v h n
  exact ⟨D,K,W,r,r.transfer (c W) (t W)⟩

end
end UniversalDet.Integration
