import V3Main.Arrows
import Continuum.Length
import Continuum.LabelBook
import V3Reflection.World
import Continuum.BranchCountable

namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

def weave (K x y : Z) := filterPairs (prod w₀ K) fun i a =>
  (∃ j ∈ w₀, pair j i ∈ rounds .first ∧ pair j a ∈ x) ∨
   ∃ j ∈ w₀, pair j i ∈ rounds .second ∧ pair j a ∈ y

theorem weave_mem (m : ModelsZF M) (k : K ∈ M) (u : x ∈ M) (v : y ∈ M) :
    weave K x y ∈ M := by
  let w := fun i : Fin 5 => some (some (some i))
  have e : Expressible (fun _ (v : Forcing.Three (Fin 5) → Z) =>
      (∃ j ∈ v (w 0), pair j (v (some none)) ∈ v (w 1) ∧ pair j (v none) ∈ v (w 2)) ∨
       ∃ j ∈ v (w 0), pair j (v (some none)) ∈ v (w 3) ∧ pair j (v none) ∈ v (w 4)) := by
    firstOrder
  have a : InModel M ![w₀,rounds .first,x,rounds .second,y] := by
    intro i; fin_cases i <;> first | exact m.omega_mem | exact rounds_mem m _ | assumption
  exact Long.filter_in m (m.product m.omega_mem k) e a (fun _ _ _ => Iff.rfl)

theorem weave_at (u : IsFunc w₀ K x) (v : IsFunc w₀ K y) (s : Seat) (n : ℕ) (a : Z) :
    pair (natZ (playerIndex s n)) a ∈ weave K x y ↔
      pair (natZ n) a ∈ (match s with | .first => x | .second => y) := by
  constructor
  · intro h
    rcases (pair_filterPairs.mp h).2 with ⟨j,b,t,l⟩ | ⟨j,b,t,l⟩
    all_goals
      obtain ⟨i,rfl⟩ := omegaZ_cases b
      have eq := natZ_inj.mp ((rounds_at _ _ _).mp t)
      cases s <;> simp only [playerIndex] at eq
      first | exact (show i = n by omega) ▸ l | omega
      first | exact (show i = n by omega) ▸ l | omega
  · cases s
    · intro h
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,(pair_mem_prod.mp (u.1 h)).2⟩,
        .inl ⟨_,natZ_in_omega _,(rounds_at _ _ _).mpr rfl,h⟩⟩
    · intro h
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,(pair_mem_prod.mp (v.1 h)).2⟩,
        .inr ⟨_,natZ_in_omega _,(rounds_at _ _ _).mpr rfl,h⟩⟩

theorem weave_graph (u : IsFunc w₀ K x) (v : IsFunc w₀ K y) :
    IsFunc w₀ K (weave K x y) := by
  refine ⟨by unfold weave filterPairs; exact sep_subset,?_⟩
  intro i b
  obtain ⟨n,rfl⟩ := omegaZ_cases b
  have t := turn_index (seat := turn n) (n := n) rfl
  generalize e : n / 2 = j at t
  cases k : turn n
  · rw [k] at t
    rw [t]
    exact (existsUnique_congr (weave_at u v .first j)).mpr (u.2 _ (natZ_in_omega j))
  · rw [k] at t
    rw [t]
    exact (existsUnique_congr (weave_at u v .second j)).mpr (v.2 _ (natZ_in_omega j))

theorem unweave (m : ModelsZF M) (k : K ∈ M) (u : IsFunc w₀ K x) (v : IsFunc w₀ K y)
    (q : weave K x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have back (s : Seat) (X : Z) (ex : IsFunc w₀ K X)
      (h : ∀ n a, pair (natZ (playerIndex s n)) a ∈ weave K x y ↔ pair (natZ n) a ∈ X) :
      X ∈ M := by
    have eq : X = Iteration.compose w₀ w₀ K (rounds s) (weave K x y) := by
      ext p
      constructor
      · intro l
        obtain ⟨i,b,a,r,rfl⟩ := mem_prod.mp (ex.1 l)
        obtain ⟨n,rfl⟩ := omegaZ_cases b
        exact pair_mem_compose.mpr ⟨natZ_in_omega _,r,_,natZ_in_omega _,
          (rounds_at _ _ _).mpr rfl,(h _ _).mpr l⟩
      intro l
      obtain ⟨i,b,a,_,rfl,_⟩ := mem_pairSep.mp l
      obtain ⟨n,rfl⟩ := omegaZ_cases b
      obtain ⟨_,_,j,_,r,t⟩ := pair_mem_compose.mp l
      obtain rfl := (rounds_at _ _ _).mp r
      exact (h _ _).mp t
    rw [eq]
    exact m.compose_mem m.omega_mem m.omega_mem k (rounds_mem m _) q
  exact ⟨back .first _ u (weave_at u v .first),back .second _ v (weave_at u v .second)⟩

end
end V3Main
