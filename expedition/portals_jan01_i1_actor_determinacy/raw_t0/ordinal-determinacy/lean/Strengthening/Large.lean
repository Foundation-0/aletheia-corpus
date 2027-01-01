import Cover.Result
import Transfer.Result

namespace UniversalDet.Stronger
noncomputable section
open ZFSet Foundations Integration
variable {D K W : Z} {Ω : Cardinal.{0}} {δ : Ord}

/-- Both sides of the gap at any such δ. The proof of transfer
uses approximation directly on the canonical rank cuts. -/
theorem transfer_at (r : Joint Ω D K W) (d : ExtendibleIn W δ)
    (s : ∃ κ < δ, ExtendibleIn W κ) :
    TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
      Approx.Property W D δ ∧ (∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧
      UnboundedExtendibles D :=
  ⟨TA.Application.inaccessible r.zfc d, Cover.proved r d s, r.approx d s,
    Transfer.proved r d s, Transfer.unbounded r d s⟩

theorem transfer (r : Joint Ω D K W) :
    UnboundedExtendibles D ∧
    ∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
      Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η := by
  obtain ⟨κ,_,u⟩ := r.exteriorLarge Ordinal.omega0 r.zfc.1.omega_mem
  obtain ⟨δ,k,d⟩ := r.exteriorLarge κ u.2.1.1
  obtain ⟨a,c,p,t,b⟩ := transfer_at r d ⟨κ,k,u⟩
  exact ⟨b,δ,d,a,c,p,t⟩

theorem with_extendibles (v : Vopenka Ω) :
    ∃ D K W, Joint Ω D K W ∧ UnboundedExtendibles D ∧
      ∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
        Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η := by
  obtain ⟨D,K,W,r,_,_⟩ := Unified.paper v
  exact ⟨D,K,W,r,transfer r⟩

end
end UniversalDet.Stronger
