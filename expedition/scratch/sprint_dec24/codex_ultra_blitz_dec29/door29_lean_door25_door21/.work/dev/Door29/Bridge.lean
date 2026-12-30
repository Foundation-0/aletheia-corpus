import Door29.Support
import Door29.Embeddings

/-!
## Lattice comparison

The main frames used to store the E alternants have indices 1, 5 and
256. Keeping the comparison explicit prevents identifying a sublattice
gcd with the original generator.
-/
namespace Door21
open Frame Roots

theorem actual_G2 {q : Nat} (hp : Prime q) :
    q ∣ frameGcd ⟨.G,2⟩ (smallCoeff ⟨.G,2⟩) (rows 2 cartanG2) ↔ q ≤ 6 := by
  rw [corootG_eq]
  exact mixed_support ⟨.G,2⟩ rfl hp

theorem actual_F4 {q : Nat} (hp : Prime q) :
    q ∣ frameGcd ⟨.F,4⟩ (smallCoeff ⟨.F,4⟩) (rows 4 cartanF4) ↔ q ≤ 12 := by
  rw [corootF_eq]
  exact mixed_support ⟨.F,4⟩ rfl hp

def eData (n : Nat) : Rows × Rows × Rows × Rows :=
  if n = 6 then (cartanE6,positiveE6,pairingsE6,preimageE6)
  else if n = 7 then (cartanE7,positiveE7,pairingsE7,preimageE7)
  else (cartanE8,positiveE8,pairingsE8,preimageE8)

def corootRows (n : Nat) := rows n (eData n).1
def frameRows (n : Nat) := rows n (eData n).2.2.1

theorem main_axes_integral (n : Nat) (hn : Valid ⟨.E,n⟩) (i : Fin n) :
    Span (corootRows n) (frameRows n i) := by
  refine ⟨rows n (eData n).2.2.2 i, ?_⟩
  funext j
  change n = 6 ∨ n = 7 ∨ n = 8 at hn
  rcases hn with rfl | rfl | rfl
  · exact (embeddingE6.2.2.2.2 i j).2.2
  · exact (embeddingE7.2.2.2.2 i j).2.2
  · exact (embeddingE8.2.2.2.2 i j).2.2

/-- Literal squared root product in fundamental coordinates. -/
def rootCoeff (n : Nat) (a : List Nat) : Int :=
  let rs := (eData n).2.1.map (List.map Int.toNat)
  (Packing.coeff a (Packing.expand n (rs ++ rs)) : Int)

def rootGcd (n : Nat) := frameGcd ⟨.E,n⟩ (rootCoeff n) (corootRows n)

/-- Comparison of the two E specifications at a histogram. -/
def AgreesAt (n : Nat) (a : List Nat) : Prop :=
  ∀ v : Hist n, List.ofFn v = a →
    (polar (rootCoeff n) ((word v).map (frameRows n))).natAbs =
    entry (frameCoeff ⟨.E,n⟩) a

def top (n : Nat) : List Nat :=
  if n = 6 then [4,4,4,4,4,52] else if n = 7 then [5,5,5,5,5,5,96]
  else [12,12,12,12,12,12,12,156]

def Agreement (n : Nat) : Prop :=
  AgreesAt n (List.replicate n (h ⟨.E,n⟩)) ∧ AgreesAt n (top n)

theorem rootGcd_dvd (n : Nat) (hn : Valid ⟨.E,n⟩) (a : List Nat)
    (hl : a.length = n) (hw : wt a = degree ⟨.E,n⟩) (ha : AgreesAt n a) :
    rootGcd n ∣ entry (frameCoeff ⟨.E,n⟩) a := by
  obtain ⟨v,rfl⟩ := hist_exists a hl
  rw [← ha v rfl]
  apply frameGcd_common ⟨.E,n⟩ (rootCoeff n) (corootRows n)
  · rw [List.length_map, word_length, hw]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact main_axes_integral n hn i

theorem gcd_entries {c : List Nat → Int} {a b : List Nat}
    {x y z : Nat} (ha : entry c a = x) (hb : entry c b = y) (hc : Nat.gcd x y ∣ z) :
    Nat.gcd (entry c a) (entry c b) ∣ z := by rw [ha,hb]; exact hc

theorem leading_cut (n : Nat) (hn : Valid ⟨.E,n⟩) :
    Nat.gcd (entry (frameCoeff ⟨.E,n⟩) (List.replicate n (h ⟨.E,n⟩)))
      (entry (frameCoeff ⟨.E,n⟩) (top n)) ∣ fac (h ⟨.E,n⟩) ^ 32 := by
  change n = 6 ∨ n = 7 ∨ n = 8 at hn
  rcases hn with rfl | rfl | rfl
  · exact gcd_entries (z := fac 12 ^ 32) Orbit.E6_middle Orbit.E6_top (by decide +kernel)
  · exact gcd_entries (z := fac 18 ^ 32) Orbit.E7_middle Orbit.E7_top (by decide +kernel)
  · exact gcd_entries (z := fac 30 ^ 32) Orbit.E8_middle Orbit.E8_top (by decide +kernel)

theorem root_support_E (n : Nat) (hn : Valid ⟨.E,n⟩) (ha : Agreement n)
    {q : Nat} (hp : Prime q) : q ∣ rootGcd n ↔ q ≤ h ⟨.E,n⟩ := by
  constructor
  · intro hd
    have f := rootGcd_dvd n hn _ List.length_replicate (wt_replicate _ _) ha.1
    have hl : (top n).length = n := by
      change n = 6 ∨ n = 7 ∨ n = 8 at hn
      rcases hn with rfl | rfl | rfl <;> rfl
    have hw : wt (top n) = degree ⟨.E,n⟩ := by
      change n = 6 ∨ n = 7 ∨ n = 8 at hn
      rcases hn with rfl | rfl | rfl <;> rfl
    have b := rootGcd_dvd n hn _ hl hw ha.2
    apply (prime_fac_iff hp _).mp
    apply prime_dvd_pow hp _ 32
    exact Nat.dvd_trans (Nat.dvd_trans hd (Nat.dvd_gcd f b)) (leading_cut n hn)
  · intro hl
    exact Nat.dvd_trans (mixed_lower ⟨.E,n⟩ hn (rootCoeff n) hp hl)
      (mixed_dvd_frameGcd ⟨.E,n⟩ _ _)

def M (g : TypeId) (hg : Valid g) : Nat :=
  match g.fam with
  | .G => frameGcd ⟨.G,2⟩ (smallCoeff ⟨.G,2⟩) (rows 2 cartanG2)
  | .F => frameGcd ⟨.F,4⟩ (smallCoeff ⟨.F,4⟩) (rows 4 cartanF4)
  | .E => rootGcd g.n
  | _ => classicalGcd g hg

theorem coroot_support (g : TypeId) (hg : Valid g)
    (hE : g.fam = .E → Agreement g.n) {q : Nat} (hp : Prime q) :
    q ∣ M g hg ↔ q ≤ h g := by
  obtain ⟨f,n⟩ := g
  cases f with
  | A | B | C | D => exact classical_lattice_support _ hg (by simp [Classical]) hp
  | G => exact actual_G2 hp
  | F => exact actual_F4 hp
  | E => exact root_support_E _ hg (hE rfl) hp

end Door21
