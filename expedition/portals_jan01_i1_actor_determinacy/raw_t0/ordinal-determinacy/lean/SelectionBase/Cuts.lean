import SelectionBase.Countable

namespace VerificationMaster.SelectionBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback SuslinSelect Classical
variable {W D T X Y I J H K L F G A B C E M R U P s i j k x y z d a b u r w v g : Z}
set_option maxHeartbeats 1400000

theorem restrict (s : i ⊆ j) (g : CutTree.Available D j) : CutTree.Available D i := by
  obtain ⟨R,r,E,e,⟨x,h,z⟩,q,w⟩ := g
  refine ⟨_,r,_,e,⟨_,h,fun _ t => z _ (s t)⟩,?_,?_⟩
  · intro t a A b
    obtain ⟨l,k⟩ := mem_powers.mp b
    obtain ⟨v,c,y,p⟩ := q t a A (mem_powers.mpr ⟨l,fun _ u => s (k u)⟩)
    exact ⟨_,c,y,p.imp (fun f _ d => f _ (s d)) (fun f _ d => f _ (s d))⟩
  exact fun _ u => w _ (s u)

theorem nonempty (m : ModelsZF D) (h : I ∈ D)
    (g : ∀ i ∈ I, i.Nonempty → CutTree.Available D i) :
    ∀ i ∈ I, CutTree.Available D i := by
  intro i t
  by_cases a : i.Nonempty
  · exact g _ t a
  exact of_enumeration m (m.trans _ h t) m.empty fun _ u => (a ⟨_,u⟩).elim

theorem below_omegaOne (m : ModelsZF D) (k : OmegaOne D I) :
    ∀ i ∈ I, CutTree.Available D i := by
  intro i u
  exact countable m (subset_count m (k.small i u) (m.trans _ k.old u)
    (fun _ e => e) (fun _ e => e))

/-- It suffices to have winning cut trees at a cofinal family of uncountable
proper segments. No selection of a family of strategies is needed. -/
theorem cofinal (m : ModelsZF D) (g : ∀ i ∈ I, i ∉ CountableIn D i →
    ∃ j, i ⊆ j ∧ CutTree.Available D j) :
    ∀ i ∈ I, CutTree.Available D i := by
  intro i t
  by_cases a : i ∈ CountableIn D i
  · exact countable m a
  obtain ⟨_,b,v⟩ := g _ t a
  exact restrict b v

theorem total_nonempty (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (b : I ∈ K) (a : omegaZ ∈ I)
    (g : ∀ i ∈ I, i.Nonempty → CutTree.Available D i)
    (p : P ∈ D) (o : J.IsOrdinal) (f : IsFunc (Cantor D) J P)
    (onto : I ⊆ im (Cantor D) (ev P)) (s : StrictSuslin D P) :
    ComparisonStep.Total D I :=
  total w lr ad t b a (nonempty lr.1.1 (lr.1.1.trans _ t.1 b) g) p o f onto s

end
end VerificationMaster.SelectionBase
