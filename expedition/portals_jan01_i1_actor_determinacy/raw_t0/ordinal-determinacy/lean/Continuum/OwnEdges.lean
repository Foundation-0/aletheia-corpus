import Continuum.OwnGate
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

def Continues (M w o K Y H U R L B : Z) :=
  ∃ n ∈ w, IsFunc n K L ∧ ∃ z ∈ K, Gate M w o K Y H U R L z ∧
    pair n z ∈ B ∧ (∀ t ∈ L, t ∈ B) ∧ (∀ t ∈ B, t = pair n z ∨ t ∈ L)

def edges (M K Y : Z) (seat : Seat) := filterPairs (prod (Positions M K) (Positions M K))
  (Continues M omegaZ (natZ 0) K Y (Positions M K) (sequences M K) (rounds seat))

theorem continues_code (w o k y h u r l b : ι) :
    Expressible (fun M v =>
      Continues M (v w) (v o) (v k) (v y) (v h) (v u) (v r) (v l) (v b)) := by
  unfold Continues
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj (gate_code _ _ _ _ _ _ _ _ _)
  firstOrder

theorem positions_hod (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) :
    H₀ ∈ HOD M := by
  have h := Parameters.hod_zf m
  have i := Parameters.ordinal_hod m k o
  rw [positions_eq m h i k]
  exact positions_in h i

theorem edges_def (m : ModelsZF M) (k : Λ ∈ M) (d : Def M π Y)
    (r : ∀ x, x.IsOrdinal → π x) (seat : Seat) : Def M π (edges M Λ Y seat) := by
  have a := (od_iff.mp (HOD.od (positions_hod m k (isOrdinal_toZFSet _)))).enlarge r
  let f := fun i : Fin 7 => some (some i)
  have e : Expressible (fun M (v : Option (Option (Fin 7)) → Z) =>
      Continues M (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5))
        (v (f 6)) (v (some none)) (v none)) := continues_code _ _ _ _ _ _ _ _ _
  apply Parameters.pairs m a a
  apply Parameters.substitute (Pred.of_code m e)
    (v := ![omegaZ,natZ 0,Λ,Y,Positions M Λ,sequences M Λ,rounds seat])
  intro i; fin_cases i
  · exact parameter m.omega_mem (r _ (isOrdinal_toZFSet _))
  · exact parameter (natZ_mem m _) (r _ ((isOrdinal_toZFSet Ω₀).mem (natZ_in_omega 0)))
  · exact parameter k (r _ (isOrdinal_toZFSet _))
  · exact d
  · exact a
  · exact (sequences_def m k).enlarge r
  exact (od_iff.mp (HOD.od (rounds_mem (Parameters.hod_zf m) seat))).enlarge r

theorem edges_mem (m : ModelsZF M) (k : Λ ∈ M) (d : Y ∈ M) (seat : Seat) :
    edges M Λ Y seat ∈ M :=
  (edges_def m k (parameter (T := fun _ => True) d trivial) (fun _ _ => trivial) seat).1

theorem edges_hod (m : ModelsZF M) (k : Λ ∈ M) (d : OD M Y) (seat : Seat) :
    edges M Λ Y seat ∈ HOD M := by
  have a := positions_hod m k (isOrdinal_toZFSet _)
  have z₀ := Parameters.hod_zf m
  have s : edges M Λ Y seat ⊆ prod (Positions M Λ) (Positions M Λ) := by
    unfold edges filterPairs; exact sep_subset
  exact Parameters.join_hod m (od_iff.mpr (edges_def m k (od_iff.mp d) (fun _ h => h) seat))
    (fun _ i => z₀.trans _ (z₀.product a a) (s i))

end
end CanonicalContinuum.OwnMoves
