import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.TransferAtPointStatement
import AbcConjecture.NumberFields.Effective.Homogenization.KillTransferEnd

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' tT kap bK homogenisingSubst ev_ev ev_congr_of_truncate truncate_map_universal_mul_inverseSeries)

theorem endPhi : EndPhi := by
  intro ι s n k τ p _ P x v _ hx hv
  rw [show homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ P =
      ev (JetTheory.Kb p) (fun _ : ι => n) (fun l => uni p (fun _ : Tw' ι Unit s => n) (JetTheory.Kb p) (Sum.inl l) *
        bK (ι := ι) (φ := Unit) (s := s) p (JetTheory.Kb p) n (kap n k τ l)) P from rfl, ev_ev]
  refine ev_congr_of_truncate (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := truncate_map_universal_mul_inverseSeries (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ kap n k τ l * WittVector.truncate n (x tT) ^ kap n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, hv, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ kap n k τ l := by
    calc b = (WittVector.truncate n v ^ kap n k τ l * WittVector.truncate n (x tT) ^ kap n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ kap n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end AbcNumberFields.DegreeFree.Homog
