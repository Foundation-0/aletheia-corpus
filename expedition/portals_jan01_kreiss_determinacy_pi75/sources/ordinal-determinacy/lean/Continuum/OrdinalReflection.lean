import Continuum.ReflectedLanding
namespace CanonicalContinuum.Seeds
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ
variable {e Z₀ : Z}
local notation "Θ" => β.toZFSet

theorem reduce (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (a : Next M Ordinal.omega0 α) (ref : OrdinalReflection M α) : Reflects M Λ := by
  intro X x l A h _ t B b _ v
  have n : omegaZ ∈ Λ := Ordinal.toZFSet_mem_toZFSet_iff.mpr (a.above m.1 m.1.omega_mem)
  obtain ⟨β,lt,g⟩ := unb _ (m.1.rankOrdinal x)
  have ab : α < β := by
    have z := (rank_mono l).trans_lt lt
    rwa [Ordinal.rank_toZFSet] at z
  have th := g.2.1.1
  have sm : X ⊆ rankIn M β := fun _ p =>
    rankIn_iff.mpr ⟨m.1.trans _ x p,(rank_lt_of_mem p).trans lt⟩
  obtain ⟨e,u,f⟩ := Magidor.onto_subset m g x sm ⟨_,l n⟩
  obtain ⟨δ,r,sc⟩ := unb _ th
  obtain ⟨s,_⟩ := Concrete.tower_theorem _ m cnt unb δ sc
  have p : Point M α δ s := ⟨m,a,sc.2.1.limit m.1 sc.1.le,ab.trans r⟩
  have z := lt.trans r
  have j : β.toZFSet.rank < δ := by rw [Ordinal.rank_toZFSet]; exact r
  have hv (C : Z) (c : C ∈ M) : InModel M ![CountableIn M X,X,e,C,Λ] := by
    intro i; fin_cases i; exact countable_in m.1 x; exact x; exact u; exact c; exact a.mem
  obtain ⟨P,q,w,H⟩ := p.realize landing_code (hv A h) th j
  obtain ⟨Q,k,i,K⟩ := p.realize landing_code (hv B b) th j
  obtain ⟨D,d,L,F,⟨o,om,ofn⟩,v₁,v₂⟩ :=
    ref β g.2.1 ab P q w ((H _ th (fun _ i => i)).mpr (p.landing x z l th u f h t))
      Q k i ((K _ th (fun _ i => i)).mpr (p.landing x z l th u f b v))
  obtain ⟨Y,y,S,ls,range⟩ := range_sample m.1 th x u f d F
  obtain ⟨inc,m₁⟩ := p.landed x z h d L y S range ((H _ d F).mp v₁)
  have m₂ := (p.landed x z b d L y S range ((K _ d F).mp v₂)).2
  have ol : Lists M Λ D := ⟨_,om,isFunc_unique ofn.1,ofn.2⟩
  obtain ⟨e',c₁,c₂,c₃⟩ := ol.chain ls m.1 a.mem d y
  exact ⟨Y,y,inc,S,Columns.total m.1 a.mem y ⟨_,inc n⟩ c₁ c₂ c₃,m₁,m₂⟩

end
end CanonicalContinuum.Seeds
