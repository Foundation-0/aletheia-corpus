import Continuum.LabelReader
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

theorem decode (m : ModelsZF M) (t : T ∈ I₀) (x₀ : x ∈ M) (i : y ∈ I₀)
    (a : Reads M x y) : Def M π x := by
  obtain ⟨_,_,_,_,rfl,n,_,p,_,rfl,A,_,g,_,h⟩ := a
  have v := Parameters.model m (Parameters.definable m t)
  have d := snd_in v.trans i
  have u := (od_iff.mp (OrdinalDefinition.sound m g)).enlarge
    (U := Params T) (fun _ s => .inl s)
  apply Def.by_unique m x₀ (only_code code_read (some (0 : Fin 3)) (some 1) (some 2)
    (some 1) none) ![A,p,n]
  · intro j; fin_cases j
    · exact u
    · exact Parameters.definable m (snd_in v.trans d)
    exact Parameters.definable m (fst_in v.trans d)
  intro z k
  change only readOp M A p n p z ↔ z = x
  exact ⟨fun b => h.2 _ k b.1,fun b => b.symm ▸ h⟩

theorem label_set (m : ModelsZF M) (t : T ∈ I₀) (a : A ∈ M) :
    ∃ B ∈ I₀, ∀ x ∈ A, Def M π x ↔ ∃ y ∈ B, Reads M x y := by
  have c : Forcing.Definable (fun M (v : Env (Fin 1)) x y =>
    Parameters.Inside M (v 0) y ∧ Reads M x y) :=
    fun f x y => (Parameters.code (f 0) y).conj (reads_code x y)
  obtain ⟨U,b,w⟩ := Forcing.collection (T := fun M (v : Env (Fin 1)) x y =>
      Parameters.Inside M (v 0) y ∧ Reads M x y) m a (@c) (v := ![T]) (by
    intro j; fin_cases j; exact Parameters.sub t)
  let L := rankIn M U.rank
  have l : Def M π L := (rank_def m (m.rankOrdinal b)).enlarge (fun _ i => .inl i)
  let B := L ∩ I₀
  have i : Def M π B := by
    have e : Expressible (fun M (v : Option (Fin 2) → Z) =>
        v none ∈ v (some 0) ∧ Parameters.Inside M (v (some 1)) (v none)) :=
      (Expressible.member _ _).conj (Parameters.code _ _)
    refine Def.by_members m (Parameters.portion m (Parameters.sub t) l.1)
      e ![L,T] (by intro j; fin_cases j; exact l; exact Parameters.definable m t) ?_
    intro z _
    rw [mem_inter,Parameters.member m]
    rfl
  refine ⟨B,Parameters.introduce m (Parameters.sub t) i (fun _ j => (mem_inter.mp j).2),?_⟩
  intro x j
  constructor
  · intro d
    obtain ⟨_,k,g⟩ := encode m t d
    obtain ⟨_,u,p,q⟩ := w x j ⟨_,Parameters.sub k,(Parameters.member m).mp k,g⟩
    exact ⟨_,mem_inter.mpr ⟨rankIn_iff.mpr ⟨m.trans _ b u,rank_lt_of_mem u⟩,
      (Parameters.member m).mpr p⟩,q⟩
  rintro ⟨_,v,r⟩
  exact decode m t (m.trans _ a j) (mem_inter.mp v).2 r

end
end CanonicalContinuum.Labels
