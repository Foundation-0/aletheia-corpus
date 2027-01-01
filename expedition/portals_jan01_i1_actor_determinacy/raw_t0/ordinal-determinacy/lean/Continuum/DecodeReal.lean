import Continuum.RealDiagram

namespace CanonicalContinuum.Star
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet

theorem diagram_unique (t : T.IsTransitive) (v : U.IsTransitive) (f : Approx.Surjects I T F)
    (g : Approx.Surjects I U G) (p : Diagram I T F A) (q : Diagram I U G A)
    (k : i ∈ I) (a : pair i x ∈ F) (b : pair i y ∈ G) : x = y := by
  induction x using ZFSet.inductionOn generalizing i y with
  | _ x ih =>
    have u := (pair_mem_prod.mp (f.1.1 a)).2
    have w := (pair_mem_prod.mp (g.1.1 b)).2
    ext z
    constructor
    · intro h
      obtain ⟨j,d,e⟩ := f.2 _ (t _ u h)
      obtain ⟨r,s,l⟩ := (isFunc_iff.mp g.1).2.2 _ d
      have c := (q j d i k r s y w l b).mp ((p j d i k z (t _ u h) x u e a).mpr h)
      exact (ih z h d e l).symm ▸ c
    intro h
    obtain ⟨j,d,e⟩ := g.2 _ (v _ w h)
    obtain ⟨r,s,l⟩ := (isFunc_iff.mp f.1).2.2 _ d
    have c := (p j d i k r s x u l a).mp ((q j d i k z (v _ w h) y w e b).mpr h)
    exact ih r c d l e ▸ c

def Entry (M I J p x : Z) :=
  ∃ i ∈ I, ∃ A ∈ J, p = pair i A ∧ ∃ T ∈ M, (∀ y ∈ T, ∀ z ∈ y, z ∈ T) ∧
    ∃ F ∈ M, Approx.Surjects I T F ∧ pair i x ∈ F ∧ Diagram I T F A

theorem entry_code (k j p x : ι) :
    Expressible (fun M v => Entry M (v k) (v j) (v p) (v x)) := by
  unfold Entry Approx.Surjects Diagram
  firstOrder

theorem entries (m : ModelsZF M) (k : Κ ∈ M) :
    Lists M (prod Κ (space M (prod Κ Κ))) (hereditary M Κ) := by
  let L := space M (prod Κ Κ)
  let Y := hereditary M Κ
  let J := prod Κ L
  let H := filterPairs (prod J Y) (Entry M Κ L)
  have a : L ∈ M := m.power _ (m.product k k)
  have h : H ∈ M := Long.filter_in m (m.product (m.product k a) (hereditary_mem m k))
    (entry_code (some (some (some 0))) (some (some (some 1))) (some none) none)
    (i := ![Κ,L]) (by intro i; fin_cases i; exact k; exact a) (fun _ _ _ => Iff.rfl)
  refine ⟨H,h,?_,?_⟩
  · intro p x y r s
    obtain ⟨_,i,d,A,_,rfl,T,_,t,F,_,f,u,w⟩ := pair_filterPairs.mp r
    obtain ⟨_,j,_,B,_,e,U,_,v,G,_,g,b,z⟩ := pair_filterPairs.mp s
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact diagram_unique t v f g w z d u b
  intro x r
  obtain ⟨T,t,e,y,F,f,o⟩ := (test_iff m k).mpr ((member m).mp r)
  obtain ⟨A,u,w⟩ := diagram m k t f (isFunc_unique o.1)
  obtain ⟨i,b,c⟩ := o.2 _ y
  have l : pair i A ∈ J := pair_mem_prod.mpr ⟨b,u⟩
  exact ⟨_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,r⟩,i,b,A,u,rfl,T,t,e,F,f,o,c,w⟩⟩

end
end CanonicalContinuum.Star
