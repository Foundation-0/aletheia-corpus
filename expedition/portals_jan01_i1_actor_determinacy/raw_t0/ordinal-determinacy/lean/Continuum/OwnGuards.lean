import Continuum.OwnSteps
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

def Fits (w K I x p : Z) := ∀ i ∈ w, ∀ y ∈ K, pair i y ∈ p → y ∈ I ∧ y ∈ x

theorem fits_iff :
    Fits w₀ K I x (posZ b₀) ↔ ∀ a ∈ b₀, a.val ∈ I ∩ x := by
  constructor
  · intro h a j
    obtain ⟨n,r,rfl⟩ := List.mem_iff_getElem.mp j
    exact mem_inter.mpr (h _ (natZ_in_omega n) _ b₀[n].property (posZ_at _ _ _))
  intro h i v y _ p
  obtain ⟨n,rfl⟩ := omegaZ_cases v
  obtain ⟨l,rfl⟩ := (posZ_iff b₀ n y).mp p
  exact mem_inter.mp (h _ (List.getElem_mem l))

theorem fits_pos (p : B ∈ H₀)
    (g : Fits w₀ K I x B) : B ∈ Positions M (I ∩ x) := by
  obtain ⟨b,rfl⟩ := as_list p
  have j := fits_iff.mp g
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr ?_,(mem_inter.mp (mem_sep.mp p).1).2⟩,
    _,natZ_in_omega b.length,?_,(posZ_isFunc b).2⟩
  · intro z v
    obtain ⟨i,l,rfl⟩ := (posZ_mem_iff _ _).mp v
    exact pair_mem_prod.mpr ⟨natZ_in_omega _,j _ (List.getElem_mem l)⟩
  intro z v
  obtain ⟨i,l,rfl⟩ := (posZ_mem_iff _ _).mp v
  exact pair_mem_prod.mpr ⟨natZ_lt.mpr l,j _ (List.getElem_mem l)⟩

def guards (M K Y : Z) (seat : Seat) := filterPairs (prod (Positions M K) K)
  (Gate M omegaZ (natZ 0) K Y (Positions M K) (sequences M K) (rounds seat))

theorem Family.guards_in (d : Family M K Y) (seat : Seat) : guards M K Y seat ∈ M := by
  let c := fun i : Fin 7 => some (some (some i))
  have e : Expressible (fun M (v : Three (Fin 7) → Z) =>
      Gate M (v (c 0)) (v (c 1)) (v (c 2)) (v (c 3)) (v (c 4)) (v (c 5)) (v (c 6))
        (v (some none)) (v none)) := gate_code _ _ _ _ _ _ _ _ _
  have m := d.model.1
  have k := d.alphabet
  apply Long.filter_in m (m.product (positions_in m k) k) e
    (i := ![omegaZ,natZ 0,K,Y,H₀,U₀,rounds seat])
  · intro i; fin_cases i
    · exact m.omega_mem
    · exact natZ_mem m _
    · exact k
    · exact d.set
    · exact positions_in m k
    · exact sequences_in m k
    exact rounds_mem m _
  exact fun _ _ _ => Iff.rfl

end
end CanonicalContinuum.OwnMoves
