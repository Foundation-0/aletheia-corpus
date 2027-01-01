import Continuum.RefereeSeparation
namespace CanonicalContinuum.Labels
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T

def Reads (M x y : Z) :=
  ∃ j ∈ M, ∃ r ∈ M, y = pair j r ∧ ∃ n ∈ M, ∃ p ∈ M, r = pair n p ∧
    ∃ A ∈ M, Generated M A ∧ Parameters.Numbered M A j ∧ only readOp M A p n p x

theorem reads_code (x y : ι) : Expressible (fun M v => Reads M (v x) (v y)) := by
  unfold Reads
  iterate 2
    iterate 2 apply Expressible.bound
    apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (generated_code _)
  apply Expressible.conj (Parameters.numbered_code _ _)
  apply only_code code_read

theorem unique (m : ModelsZF M) (a : Reads M x z) (b : Reads M y z) (i : y ∈ M) : x = y := by
  obtain ⟨_,_,_,_,rfl,_,_,_,_,rfl,_,_,_,p,h⟩ := a
  obtain ⟨_,_,_,_,e,_,_,_,_,v,_,_,_,q,k⟩ := b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp v
  obtain rfl := Parameters.identifies m p q
  exact (h.2 _ i k.1).symm

theorem argument (m : ModelsZF M) (t : T ∈ I₀) (a : Y ∈ M)
    (e : Parameters.Allowed T (natZ n) Y p) : p ∈ I₀ := by
  have v := Parameters.model m (Parameters.definable m t)
  apply Parameters.introduce m (Parameters.sub t) (Parameters.arg_def m a e)
  intro z i
  obtain ⟨j,b,x,u,rfl⟩ := mem_prod.mp (e.1.1 i)
  have k := v.trans _ (natZ_mem v n) b
  apply v.ordered k
  rcases e.2 _ b _ u i with l|l
  · exact Parameters.ord_mem m (m.trans _ a u) (Listing.ordinal_iff.mp l)
  exact v.trans _ t l

theorem encode (m : ModelsZF M) (t : T ∈ I₀) (a : Def M π x) :
    ∃ y ∈ I₀, Reads M x y := by
  obtain ⟨_,_,o,_,h,_,j,p,i,e,A,k,g,l⟩ := Parameters.complete m a
  obtain rfl := Seed.omega_iff.mp o
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  obtain ⟨z,⟨u,r⟩,_⟩ := Parameters.number_od m (OrdinalDefinition.sound m g)
  have v := Parameters.model m (Parameters.definable m t)
  have b : z ∈ I₀ := by
    obtain ⟨_,c,_,d,f,rfl⟩ := r.1
    have o := Listing.ordinal_iff.mp f.1
    exact v.ordered (Parameters.ord_mem m c o) (Parameters.ord_mem m (m.trans _ c d) (o.mem d))
  have q := v.ordered (natZ_mem v n) (argument m t j e)
  exact ⟨_,v.ordered b q,_,u,_,Parameters.sub q,rfl,_,natZ_mem m n,_,i,rfl,_,k,g,r,l⟩

end
end CanonicalContinuum.Labels
