import UniversalDet.ComparisonPreserveRelative
import UniversalDet.ComparisonNames
import UniversalDet.Statement

/-!
# Set-coded names for the stationary preservation calculation

Use a nice name for the graph of a sequence of optional outputs on each
finite input. Entries are actual Kuratowski pairs of checked ground
tuples and conditions. We prove the readout from the membership equation
for evaluation, without requiring that all generics be sets of a ground
universe. Existence of such a nice name with dense coherent decisions
is a separate set-forcing dependency.
-/

namespace UniversalDet.Comparison.Preserve

open ZFSet
noncomputable section

universe u

variable {P : Type u}

def optional : Option Z → Z
  | none => ∅
  | some x => {x}

theorem optional_injective : Function.Injective optional := by
  intro x y e
  cases x <;> cases y <;> simp_all [optional]
  · rename_i x
    have hx : x ∈ ({x} : Z) := ZFSet.mem_singleton.mpr rfl
    rw [← e] at hx
    exact ZFSet.notMem_empty _ hx
  · rename_i x
    have hx : x ∈ ({x} : Z) := ZFSet.mem_singleton.mpr rfl
    rw [e] at hx
    exact ZFSet.notMem_empty _ hx

/-- The argument is represented by a subset of the support, the output
number by its finite ordinal, and the output by a singleton or ∅. -/
def label (S : Z) (t : Set Z) (n : ℕ) (y : Option Z) : Z :=
  pair (ZFSet.sep (· ∈ t) S) (pair (natZ n) (optional y))

theorem label_injective {S : Z} {t u : Set Z} {n m : ℕ} {y z : Option Z}
    (ht : t ⊆ (S : Set Z)) (hu : u ⊆ (S : Set Z))
    (e : label S t n y = label S u m z) : t = u ∧ n = m ∧ y = z := by
  obtain ⟨a, b⟩ := ZFSet.pair_inj.mp e
  obtain ⟨c, d⟩ := ZFSet.pair_inj.mp b
  refine ⟨?_, natZ_inj.mp c, optional_injective d⟩
  ext x
  constructor
  · intro hx
    have h : x ∈ ZFSet.sep (· ∈ t) S := ZFSet.mem_sep.mpr ⟨ht hx, hx⟩
    rw [a] at h
    exact (ZFSet.mem_sep.mp h).2
  · intro hx
    have h : x ∈ ZFSet.sep (· ∈ u) S := ZFSet.mem_sep.mpr ⟨hu hx, hx⟩
    rw [← a] at h
    exact (ZFSet.mem_sep.mp h).2

/-- The positive rows of the raw set name τ, restricted to the ground
tuples we use. -/
def rows (code : P ↪ Z) (check : Z → Z) (S τ : Z) : Name P :=
  {e | pair (check (label S e.2.1 e.2.2.1 e.2.2.2)) (code e.1) ∈ τ}

def CheckedRows (check : Z → Z) (τ : Z) : Prop :=
  ∀ σ r : Z, pair σ r ∈ τ → ∃ z : Z, σ = check z

def CodesFilter (code : P ↪ Z) (G : Set P) (g : Z) : Prop :=
  ∀ u : Z, u ∈ g ↔ ∃ q ∈ G, code q = u

variable {code : P ↪ Z} {G : Set P} {g S τ : Z} {check : Z → Z} {eval : Z → Z → Z}

theorem read_rows (reads : Reads eval) (chk : ∀ z : Z, eval g (check z) = z)
    (cg : CodesFilter code G g) (nice : CheckedRows check τ)
    (t : Set Z) (x : Z) :
    x ∈ outputs (rows code check S τ) G t ↔
      ∃ n : ℕ, label S t n (some x) ∈ eval g τ := by
  constructor
  · rintro ⟨n, q, hq, h⟩
    exact ⟨n, (reads _ _ _).mpr ⟨_, _, (cg _).mpr ⟨q, hq, rfl⟩, h, chk _⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨σ, r, hr, hp, he⟩ := (reads _ _ _).mp hn
    obtain ⟨q, hq, rfl⟩ := (cg _).mp hr
    obtain ⟨z, rfl⟩ := nice _ _ hp
    rw [chk] at he
    subst z
    exact ⟨n, q, hq, hp⟩

def Interprets (S graph : Z) (o : Ops Z) : Prop :=
  ∀ t : Set Z, t.Finite → t ⊆ (S : Set Z) → ∀ x ∈ S,
    x ∈ o.val t ↔ ∃ n : ℕ, label S t n (some x) ∈ graph

theorem read_by_rows (reads : Reads eval) (chk : ∀ z : Z, eval g (check z) = z)
    (cg : CodesFilter code G g) (nice : CheckedRows check τ)
    {o : Ops Z} (ho : Interprets S (eval g τ) o) :
    ReadBy G (S : Set Z) (rows code check S τ) o := by
  intro t ht hs x hx
  exact (read_rows reads chk cg nice _ _).mpr ((ho t ht hs _ hx.2).mp hx.1)

variable [Preorder P]

/-- The obligations on raw names distinguish their interpretation, the
ordinary forcing decisions, and membership of the particular definable
sets in the ground. No stationarity claim is an obligation on a name. -/
theorem stationary_from_raw {old : Set (Set P)} {before after : Set (Ops Z)}
    {W : Set Z} {T : Set Z → Prop}
    (closed : CountablyClosed P) (hw : ∀ q, code q ∈ W)
    (hs : (S : Set Z) ⊆ W) (stat : StationaryUsing before (S : Set Z) T)
    (gen : MeetsGround old G) (reads : Reads eval)
    (chk : ∀ z : Z, eval g (check z) = z) (cg : CodesFilter code G g)
    (names : ∀ o ∈ after, ∃ p ∈ G, ∃ τ : Z,
      CheckedRows check τ ∧ Interprets S (eval g τ) o ∧
      Decides p (S : Set Z) (rows code check S τ) ∧
      Coded before code (rows code check S τ) (S : Set Z) W p ∧
      monitor (rows code check S τ) (S : Set Z) T p ∈ old) :
    StationaryUsing after (S : Set Z) T := by
  apply stationary_relative closed hw hs stat gen
  intro o ho
  obtain ⟨p, hp, τ, nice, hg, hd, hc, hm⟩ := names o ho
  exact ⟨p, hp, _, hd, hc, hm, read_by_rows reads chk cg nice hg⟩

end
end UniversalDet.Comparison.Preserve
