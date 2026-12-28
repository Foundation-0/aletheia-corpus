import CodingHomology.Checker.Codes
/-
Certificates about the number of words: optimal codes, impossible parameters and codes that cannot be extended.
-/
namespace CodingHomology

/-- The three upper bounds. -/
inductive Ceiling where
  | singleton | hamming | plotkin
  deriving DecidableEq, Repr

/-- The bound holds for these numbers. -/
def Ceiling.applies (b : Ceiling) (n d : Nat) : Bool :=
  match b with
  | .singleton => decide (1 ≤ d ∧ d ≤ n + 1)
  | .hamming => decide (1 ≤ d)
  | .plotkin => decide (n < 2 * d ∧ d ≤ n)

/-- The largest number of words that the bound allows. -/
def Ceiling.value (b : Ceiling) (n d : Nat) : Nat :=
  match b with
  | .singleton => 2 ^ (n + 1 - d)
  | .hamming => 2 ^ n / ballOf n ((d - 1) / 2)
  | .plotkin => 2 * (d / (2 * d - n))

theorem Ceiling.sound {b : Ceiling} {n d : Nat} (h : b.applies n d = true) {L : List (Vec F2 n)} (hL : Separated d L) :
    L.length ≤ b.value n d := by
  cases b with
  | singleton => have := of_decide_eq_true h; exact singleton_bound hL this.1 this.2
  | hamming =>
    have h1 : 1 ≤ d := of_decide_eq_true h
    show _ ≤ 2 ^ n / ballOf n _
    rw [ballOf_eq, Nat.le_div_iff_mul_le (ball_pos _ _)]
    exact hamming_bound (List.Pairwise.imp (fun h => Nat.le_trans (by omega) h) hL)
  | plotkin => have := of_decide_eq_true h; exact plotkin_bound hL this.1 this.2

/-- A list of words that meets one of the upper bounds. -/
structure OptimalCert where
  length : Nat
  distance : Nat
  words : List Nat
  bound : Ceiling

namespace OptimalCert
variable (c : OptimalCert)

def faults : List Tag :=
  need (apart c.length c.distance c.words) .tooClose ++
  (need (c.bound.applies c.length c.distance) .boundNotApplicable ++
  need (decide (c.bound.value c.length c.distance ≤ c.words.length)) .notTight)

/-- The words have the stated distance, and no list with this distance is longer. -/
def Claim : Prop :=
  Separated c.distance (c.words.map (bits c.length)) ∧
    ∀ L : List (Vec F2 c.length), Separated c.distance L → L.length ≤ c.words.length

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_cons, need_nil, decide_eq_true_eq, apart_iff] at h
  exact ⟨h.1, fun L hL => Nat.le_trans (Ceiling.sound h.2.1 hL) h.2.2⟩
end OptimalCert

/-- No code has these parameters, because one of the bounds is too small. -/
structure ExcludedCert where
  length : Nat
  dimension : Nat
  distance : Nat
  bound : Ceiling

namespace ExcludedCert
variable (c : ExcludedCert)

def faults : List Tag :=
  need (c.bound.applies c.length c.distance) .boundNotApplicable ++
  need (decide (c.bound.value c.length c.distance < 2 ^ c.dimension)) .boundAllows

/-- Lists of words with this distance are shorter than `2 ^ dimension`, and no linear code has the parameters. -/
def Claim : Prop :=
  (∀ L : List (Vec F2 c.length), Separated c.distance L → L.length < 2 ^ c.dimension) ∧
    ∀ C : Vec F2 c.length → Prop, ¬ IsCode C c.dimension c.distance

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_nil, decide_eq_true_eq] at h
  have h1 : ∀ L : List (Vec F2 c.length), Separated c.distance L → L.length < 2 ^ c.dimension := fun L hL =>
    Nat.lt_of_le_of_lt (Ceiling.sound h.1 hL) h.2
  refine ⟨h1, fun C hC => ?_⟩
  obtain ⟨L, h2, h3, _⟩ := linear_list hC.subspace hC.dim hC.dist.1
  exact absurd (h1 L h3) (by omega)
end ExcludedCert

/-- A list of words to which no further word can be added. -/
structure MaximalCert where
  length : Nat
  distance : Nat
  words : List Nat

namespace MaximalCert
variable (c : MaximalCert)

def faults : List Tag :=
  need (decide (1 ≤ c.distance)) .distanceZero ++
  (need (apart c.length c.distance c.words) .tooClose ++
  need (covers c.length (c.distance - 1) c.words) .uncovered)

/-- The words have the stated distance, every vector is closer than that to one of them, and so the sphere-covering bound
holds. -/
def Claim : Prop :=
  Separated c.distance (c.words.map (bits c.length)) ∧
    (∀ v : Vec F2 c.length, ∃ w ∈ c.words.map (bits c.length), dist v w < c.distance) ∧
    2 ^ c.length ≤ c.words.length * ball c.length (c.distance - 1)

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_cons, need_nil, decide_eq_true_eq, apart_iff] at h
  have h1 := covers_sound h.2.2
  refine ⟨h.2.1, fun v => ?_, ?_⟩
  · obtain ⟨w, hw, h2⟩ := h1 v
    exact ⟨w, hw, by omega⟩
  · have := covering_bound h1
    rwa [List.length_map] at this
end MaximalCert

end CodingHomology
