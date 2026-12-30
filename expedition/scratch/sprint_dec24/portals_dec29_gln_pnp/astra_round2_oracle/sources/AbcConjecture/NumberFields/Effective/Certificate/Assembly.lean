import AbcConjecture.NumberFields.Effective.Certificate.Statement
import AbcConjecture.NumberFields.Effective.Certificate.Computability

namespace AbcNumberFields.E.Cert

theorem certWith (h1 : CountOf) (h2 : AuxOf) (h3 : AuxiliaryElementOf) (h4 : ElimOf) (h5 : CertificateOfElimination₂) :
    CertificateWith s0 mOf kapOf := by
  intro l
  have hc : CountBody 2 4 cA (mOf l) l := h1 2 4 bC cC (by norm_num [bC]) (by norm_num [bC, cC]) l
  exact h5 (cA + 2) (mOf l) l _ (h3 cA (mOf l) l (h2 2 3 cA (mOf l) l hc)) (h4 _ _)

theorem certEff (h1 : CountOf) (h2 : AuxOf) (h3 : AuxiliaryElementOf) (h4 : ElimOf) (h5 : CertificateOfElimination₂) : EffectiveCertificate :=
  ⟨s0, mOf, kapOf, comp_mOf, comp_kapOf, certWith h1 h2 h3 h4 h5⟩

end AbcNumberFields.E.Cert
