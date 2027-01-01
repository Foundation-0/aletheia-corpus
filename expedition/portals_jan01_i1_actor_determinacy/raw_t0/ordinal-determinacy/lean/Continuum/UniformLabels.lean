import Continuum.LabelDefinition
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
open UniversalDet.OrdinalDefinition
variable {c d e f g h w : Z}

def Bound : Forcing.Binary (Fin 1) := fun M v x i => Listing.OrdinalTest i ∧ Room M (v 0) i x

theorem bound_code : Forcing.Definable Bound := by
  intro σ r i j
  unfold Bound
  apply Expressible.conj
  · unfold Listing.OrdinalTest; firstOrder
  apply room_code

theorem bound (m : ModelsZF M) (t : T ∈ M) (a : A ∈ M) (w : ∀ x ∈ A, Def M (Params T) x) :
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ M ∧ ∀ x ∈ A, Room M T α.toZFSet x := by
  obtain ⟨B,k,u⟩ := Forcing.collection m a bound_code
    (show InModel M (fun _ : Fin 1 => T) from fun _ => t)
  refine ⟨_,m.rankOrdinal k,?_⟩
  intro x j
  obtain ⟨_,_,l,p⟩ := label_def m (w x j)
  obtain ⟨d,r,e,h⟩ := u _ j ⟨_,l,Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),p⟩
  have y := sub (rank_lt_of_mem r).le
  rw [(Listing.ordinal_iff.mp e).toZFSet_rank_eq] at y
  exact fun U b v z F i f => h U b v (fun _ g => z _ (y g)) F i f

theorem decodable (m : ModelsZF M) (a : A ∈ M)
    (w : ∀ x ∈ A, Room M T A₀ x) (l : A₀ ⊆ U) (p : T ⊆ U) (u : U ∈ M)
    (f : Lists M U (prod U U)) : Lists M U A := by
  obtain ⟨F,b,v,r⟩ := f
  have d : Full U F := fun _ x _ y => r _ (pair_mem_prod.mpr ⟨x,y⟩)
  let G := filterPairs (prod U A) (Computes M U F)
  have g : G ∈ M := by
    let c := fun i : Fin 2 => some (some (some i))
    have e : Expressible (fun M (v : Three (Fin 2) → Z) =>
      Computes M (v (c 0)) (v (c 1)) (v (some none)) (v none)) := computes_code _ _ _ _
    obtain ⟨φ,h⟩ := e
    have q : InModel M ![U,F] := by intro i; fin_cases i; exact u; exact b
    have k := m.product u a
    apply m.filter k _ _ q φ
    exact fun _ i _ j _ y => h _ m.trans (fun _ => False) _ (((q.cons (m.trans _ k y)).cons i).cons j)
  refine ⟨_,g,?_,?_⟩
  · intro i x y s c
    obtain ⟨k,z⟩ := pair_filterPairs.mp s
    exact computes_unique m v (pair_mem_prod.mp k).1 z (pair_filterPairs.mp c).2
  intro x i
  obtain ⟨z,j,e⟩ := w _ i U u (fun _ h => p h) (fun _ h => l h) F b d
  exact ⟨_,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,i⟩,e⟩⟩

def parameters (V J I : Z) (α : UniversalDet.Ord) :=
  constants (rankIn J α) (lists V I (rankIn J α))

theorem classify (c : Setup V J I) (m : ModelsZF (world V J I)) (a : A₀ ∈ V) :
    parameters V J I α ∈ world V J I ∧
    ∀ x ∈ part V J I α, Def (world V J I) (Params (parameters V J I α)) x := by
  have g := c.rank_in a
  have h := c.family_in a
  have v := constants_mem (c.zf a) g h
  refine ⟨part_in a v,?_⟩
  intro x i
  obtain ⟨β,b,r⟩ := (Construct.mem_section c.model (c.seed_mem a) c.model.empty).mp i
  have t : Def (world V J I) (Params (parameters V J I α)) (seed V J I α) :=
    parameter (part_in a (c.seed_in a)) (.inr (mem_insert _ _))
  exact by_stages m t (fun _ j => seed_defs m (part_in a (c.width_in a)) c.ord
    (part_in a g) (part_in a h) rfl j) (c.world_ord b) r

end
end CanonicalContinuum.Long
