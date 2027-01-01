import Foundations.RepresentationStability

/-! Test the common image on all ground catalog entries in one
first-order assertion in the extension. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode
variable {H B S T : Z} {α : Ord} {s : OrdinaryTower M δ} {u : OrdinaryTower V δ}
  {f : Probe M Y δ} {ι : Type}

def Reports (V w Y H S T : Z) :=
  ∀ a ∈ V, ∀ p ∈ V, pair a p ∈ H →
    (a ∈ T → Chosen true V w Y p S) ∧ (a ∉ T → Chosen false V w Y p S)

theorem reports_code (w y h s t : ι) :
    Expressible (fun W v => Reports W (v w) (v y) (v h) (v s) (v t)) := by
  unfold Reports
  apply Expressible.univ
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.conj
  · apply Expressible.impl
    · firstOrder
    apply chosen_code
  apply Expressible.impl
  · firstOrder
  apply chosen_code

theorem reports (b : Board M Y δ M) (c : Board M Y δ V)
    (ha : α.toZFSet ∈ M) (cat : Catalog b α H) (st : Stable b.tower c.tower)
    (hs : S ∈ V) (img : ∀ k, (c.tower.images k).map S = T) :
    Reports V omegaZ Y H S T := by
  intro a _ p _ hit
  obtain ⟨β,lt,rfl,t,ht,rfl,r⟩ := (cat a p).mp hit
  have hb := b.ground.trans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  let z := raiseProbe b.ground c.sub c.old t
  let d := board c.tower c.model c.count c.limit (c.sub c.bound) c.ordinal c.inhabited
  have hz : z.Visible V := c.sub ht
  have val : d.RepresentsAt z β := (d.rep_iff hz).mpr
    (st _ b.bound b.ordinal b.inhabited t ht β hb ((b.rep_iff ht).mp r))
  have read (yes : Bool) (k : sign yes β.toZFSet T) : Chosen yes V omegaZ Y (label z) S := by
    apply (chosen_iff yes c.model.1 hz).mpr
    apply (d.tests_iff yes hz hs).mpr
    intro i
    rw [val i]
    change sign yes β.toZFSet ((c.tower.images i).map S)
    rwa [img i]
  exact ⟨read true,read false⟩

def Novel (V S T : Z) (v : Fin 5 → Z) :=
  (∀ x ∈ S, x ∈ v 0) ∧ S ∉ v 1 ∧ Reports V (v 2) (v 3) (v 4) S T

theorem novel_code :
    Expressible (fun W (v : Option (Option (Fin 5)) → Z) =>
      Novel W (v none) (v (some none)) (fun i => v (some (some i)))) := by
  unfold Novel
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply reports_code

theorem force_novel (b : Base M P R) (ht : IsTop P R t) (gen : Generic M P R g)
    (hx : X ∈ M) (hy : Y ∈ M) (hh : H ∈ M) (hs : S ∈ M) (hT : T ∈ M)
    (sub : val g S ⊆ X) (fresh : val g S ∉ M)
    (r : Reports (extension M g) omegaZ Y H (val g S) (val g T)) :
    ∃ p ∈ g, ∀ h, Generic M P R h → p ∈ h →
      Novel (extension M h) (val h S) (val h T) ![X,X.powerset ∩ M,omegaZ,Y,H] := by
  apply pair_truth (F := Novel) b ht gen novel_code hs hT
  · intro i; fin_cases i; exact hx; exact b.model.power _ hx; exact b.model.omega_mem; exact hy; exact hh
  exact ⟨fun _ h => sub h,fun w => fresh (mem_inter.mp w).2,r⟩

end
end UniversalDet.Foundations.Persist
