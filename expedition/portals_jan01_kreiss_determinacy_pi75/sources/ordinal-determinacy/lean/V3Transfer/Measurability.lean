import V3Transfer.Result
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}
open UniversalDet.MitchellChoice.Descent

theorem measure_rank (_m : ModelsZF M) (b : Order.IsSuccLimit γ) (l : κ < γ) :
    Cutoffs.Measurable (rankIn M γ) κ ↔ Cutoffs.Measurable M κ := by
  have z : (Λ).rank < γ := by rwa [Ordinal.rank_toZFSet]
  have k : Λ ∈ rankIn M γ ↔ Λ ∈ M := rankIn_iff.trans (and_iff_left z)
  have e : powers (rankIn M γ) Λ = powers M Λ := by
    ext A
    rw [mem_powers,mem_powers,rankIn_iff]
    exact ⟨fun ⟨⟨p,_⟩,h⟩ => ⟨p,h⟩,fun ⟨p,h⟩ => ⟨⟨p,(rank_mono h).trans_lt z⟩,h⟩⟩
  have c : CardinalIn (rankIn M γ) κ ↔ CardinalIn M κ := by
    refine ⟨fun q => ⟨k.mp q.1,?_⟩,fun q => ⟨k.mpr q.1,?_⟩⟩
    · rintro β i ⟨F,f,p,t⟩
      exact q.2 _ i ⟨F,rankIn_iff.mpr ⟨f,(rank_mono p.1).trans_lt
        (rank_product_bound b (by rw [Ordinal.rank_toZFSet]; exact i.trans l) z)⟩,p,t⟩
    rintro β i ⟨F,f,p⟩
    exact q.2 _ i ⟨_,(rankIn_iff.mp f).1,p⟩
  have sub (U) (w : Cutoffs.FilterOn M Λ U) : U.rank < γ := by
    have y : U ⊆ (Λ).powerset := fun _ p => (mem_inter.mp (w.subsets p)).1
    exact (rank_mono y).trans_lt (by rw [rank_powerset]; exact b.succ_lt z)
  constructor
  · rintro ⟨i,j,U,u,n,a⟩
    have w : Cutoffs.FilterOn M Λ U := by
      refine ⟨(rankIn_iff.mp u.internal).1,?_,u.unit,u.proper,?_,u.inter,?_⟩
      · rw [← e]; exact u.subsets
      · rw [← e]; exact u.upward
      · rw [← e]; exact u.decides
    refine ⟨i,c.mp j,U,w,n,?_⟩
    intro J d F f g
    exact a _ d _ (rankIn_iff.mpr ⟨f,(rank_mono g.1).trans_lt
      (rank_product_bound b ((rank_lt_of_mem d).trans z) (sub _ w))⟩) g
  rintro ⟨i,j,U,u,n,a⟩
  refine ⟨i,c.mpr j,U,?_,n,fun _ d _ f => a _ d _ (rankIn_iff.mp f).1⟩
  refine ⟨rankIn_iff.mpr ⟨u.internal,sub _ u⟩,?_,u.unit,u.proper,?_,u.inter,?_⟩
  · rw [e]; exact u.subsets
  · rw [e]; exact u.upward
  · rw [e]; exact u.decides

def hasMeasure (M : Z) :=
  ∃ I ∈ M, Listing.OrdinalTest I ∧ ∃ w ∈ M, Seed.Omega w ∧ w ∈ I ∧
    (∀ J ∈ I, ¬ ∃ f ∈ M, IsFunc J I f ∧ ∀ y ∈ I, ∃ x ∈ J, pair x y ∈ f) ∧
    ∃ U ∈ M, MitchellChoice.Descent.Law M I w U

theorem measure_code : Expressible (fun M (_ : Fin 0 → Z) => hasMeasure M) := by
  unfold hasMeasure Listing.OrdinalTest MitchellChoice.Descent.Law TA.Slice TA.Opposite Seed.Omega Listing.OrdinalTest Limit.NoLast
  firstOrder

theorem measure_iff (m : ModelsZFC M) : hasMeasure M ↔ ∃ κ, Cutoffs.Measurable M κ := by
  constructor
  · rintro ⟨I,h,j,w,_,i,t,c,U,x,e⟩
    obtain rfl := Seed.omega_iff.mp i
    have o := Listing.ordinal_iff.mp j
    have y := o.toZFSet_rank_eq
    refine ⟨I.rank,(Expanded.Normalize.measurable_iff m).mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp (y.symm ▸ t),⟨y.symm ▸ h,?_⟩,_,y.symm ▸ (law_iff m.1 h x).mp e⟩⟩
    intro β l
    rw [y]
    exact c _ (y ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  rintro ⟨κ,u⟩
  obtain ⟨b,c,U,h⟩ := (Expanded.Normalize.measurable_iff m).mp u
  exact ⟨_,c.1,Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),_,m.1.omega_mem,Seed.omega_iff.mpr rfl,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr b,fun J j => by
      obtain ⟨α,d,rfl⟩ := Ordinal.mem_toZFSet_iff.mp j
      exact c.2 α d,_,h.internal,(law_iff m.1 c.1 h.internal).mpr h⟩

theorem elem_measure (m : ModelsZFC M) (v : ModelsZFC V) (e : Elementary (fun _ => False) M V id) :
    (∃ κ, Cutoffs.Measurable V κ) ↔ ∃ κ, Cutoffs.Measurable M κ := by
  rw [← measure_iff v,← measure_iff m]
  exact (measure_code.transfer e m.1.trans v.1.trans Fin.elim0 (fun i => i.elim0)).symm

end
end V3Transfer
