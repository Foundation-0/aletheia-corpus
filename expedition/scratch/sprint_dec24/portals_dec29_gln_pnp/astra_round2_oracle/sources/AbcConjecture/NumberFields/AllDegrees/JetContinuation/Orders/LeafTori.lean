import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafToriStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.CommutingLevels

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree

theorem leafTori_of (comm : LeafLevelsCommute) (keeps : LeafSumKeeps) (fine : LeafFine) : LeafTori := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t Za N N' hc hred hunif hNu hNd hN'u hN'd
  obtain ⟨c', hc'⟩ := fine p W Dg S U lam m hU hI ok o ho ι c Za N' hc hred hunif hN'u hN'd
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' hNu hNd hN'u hN'd
  have hk := keeps p W Dg S U lam m hU hI ok o ho ι c Za N N' hc hred hunif hNu hNd hN'u hN'd
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : rootUnit D t⁻¹ = (rootUnit D t)⁻¹ := by simp [rootUnit]
  rw [e]
  exact LeafToriCarry.near_tor_inv (Fact.out : p.Prime).ne_zero hC hk hD (rootUnit D t)

end AbcNumberFields.DegreeFree.Continued
