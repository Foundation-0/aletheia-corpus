import Init

namespace StrikeLocal

-- For finite valuations the least allowed row height is the largest
-- truncated difference.  Columns are enumerated, rows may be arbitrary.
variable {I J : Type} (A : I → J → Nat) (c : J → Nat)

def base (i : I) : List J → Nat
  | [] => 0
  | j::js => max (c j - A i j) (base i js)

theorem base_le (i : I) (js : List J) (u : Nat) :
    base A c i js ≤ u ↔ ∀ j ∈ js, c j ≤ u + A i j := by
  induction js with
  | nil => simp [base]
  | cons j js ih =>
    simp only [base, Nat.max_le, ih, List.forall_mem_cons, Nat.sub_le_iff_le_add]

def cover (twice : Bool) (p : I → Prop) :=
  ∃ i, p i ∧ (twice = true → ∃ k, k ≠ i ∧ p k)

def feasible (js : List J) (twice : Bool) (x : I → Nat) :=
  (∀ i, ∀ j ∈ js, c j ≤ x i + A i j) ∧
  (∀ j ∈ js, cover twice fun i => x i + A i j = c j)

theorem alternative (js : List J) (twice : Bool) :
    (∃ x, feasible A c js twice x) ↔
    ¬ ∃ j ∈ js, ¬ cover twice (fun i => base A c i js + A i j = c j) := by
  have least (i : I) := (base_le A c i js _).mp (Nat.le_refl _)
  constructor
  · rintro ⟨x, hx, hit⟩ ⟨j,hj,bad⟩
    have keep (i : I) (h : x i + A i j = c j) : base A c i js + A i j = c j := by
      have := (base_le A c i js _).mpr (hx i)
      have := least i j hj
      omega
    obtain ⟨i,hi,h2⟩ := hit j hj
    apply bad
    refine ⟨i, keep i hi, fun t => ?_⟩
    obtain ⟨k,ne,hk⟩ := h2 t
    exact ⟨k,ne,keep k hk⟩
  · intro h
    refine ⟨fun i => base A c i js, least, fun j hj => ?_⟩
    exact Classical.byContradiction fun bad => h ⟨j,hj,bad⟩

theorem extraDigit :
    280182^2 + 1 = 40193 * 5^9 ∧ 40193 % 5 ≠ 0 ∧
    (102662389557^2 + 1) % 5^16 = 0 ∧
    (102662389557 - 280182) % 5^9 = 0 ∧
    (102662389557 - 280182) % 5^10 ≠ 0 ∧
    (102662389557 + 280182) % 5 ≠ 0 := by decide +kernel

-- P(x) is even. Homogeneous evaluation of its degree-24 polynomial in x².
def coeff : List Int :=
  [1, -3456, 579456, -39625728, 1497954816, -35782471680, 583456329728,
   -6832518856704, 59570604933120, -397107008634880, 2064791072931840,
   -8500299631165440, 28011510450094080, -74448984852135936, 160303703377575936,
   -280058255978266624, 396366279591591936, -452180272956309504, 411985976135516160,
   -295364007592722432, 162828875980603392, -66568831992070144, 18999560927969280,
   -3377699720527872, 281474976710656]

def num : Nat := 2332949477400685870479422552750554152819413703643270483574060214016920
def scaled (n : Int) : List Int → Int
  | [] => 0
  | a::p => a * (60^80)^p.length + n*n*scaled n p

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem cellSigns : 0 < scaled num coeff ∧ scaled (num+1) coeff < 0 := by
  decide +kernel

theorem tenth :
    num / 60^30 = 10552802792603178 ∧
    (2*num+60^30) / (2*60^30) = 10552802792603178 ∧
    (2*(num+1)+60^30) / (2*60^30) = 10552802792603178 ∧
    10552802792603178 % 60 = 18 := by decide +kernel

#print axioms alternative
#print axioms extraDigit
#print axioms cellSigns
#print axioms tenth
end StrikeLocal
