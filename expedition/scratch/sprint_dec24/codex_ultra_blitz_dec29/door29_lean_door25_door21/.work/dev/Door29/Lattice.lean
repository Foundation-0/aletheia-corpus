import Door29.Frame
import Door29.Heights

/-!
## Classical coroot lattices and the two unimodular exceptional frames

Use the sum-congruence model in §3.1 and the standard coordinates of
the fundamental coweights in G₂, F₄. The gcd in this file uses the full
set of lattice tuples, via its finite generator description.
-/
namespace Door21.Frame

variable {n : Nat}

def coordSum (v : Vec n) := total (List.finRange n) v

theorem sum_axis (d : Nat) (i : Fin n) : coordSum (axis d i) = d := by
  rw [coordSum, total, sumI_single _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
  · simp [axis]
  · intro j _ hne
    simp [axis, Ne.symm hne]

theorem sum_kronecker (a : Vec n) (j : Fin n) :
    total (List.finRange n) (fun i => a i * axis 1 i j) = a j := by
  rw [total, sumI_single _ _ j (List.nodup_finRange _) (List.mem_finRange j)]
  · simp [axis]
  · intro i _ hne
    simp [axis, hne]

theorem total_mul_right {α : Type} (l : List α) (f : α → Int) (d : Int) :
    total l (fun i => f i * d) = total l f * d := by
  rw [Int.mul_comm, ← total_mul]
  simp only [Int.mul_comm]

theorem total_sub {α : Type} (l : List α) (f h : α → Int) :
    total l (fun i => f i - h i) = total l f - total l h := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x - h x + total xs (fun i => f i - h i) =
      f x + total xs f - (h x + total xs h)
    rw [ih]
    omega

theorem total_fin_succ (f : Fin (n+1) → Int) :
    total (List.finRange (n+1)) f = f 0 + total (List.finRange n) (fun i => f i.succ) := by
  rw [List.finRange_succ, total, List.map_cons, List.map_map]
  rfl

/-- Generators d eₖ and eᵢ−eₖ. Keeping i=k adds a harmless zero generator. -/
def congruenceFrame (d : Nat) (k : Fin n) : Fin (n+1) → Vec n :=
  Fin.cases (axis d k) fun i j => axis 1 i j - axis 1 k j

theorem congruence_formula (d : Nat) (k : Fin n) (a : Vec (n+1)) (j : Fin n) :
    combine (congruenceFrame d k) a j =
      a 0 * axis d k j + (a j.succ - coordSum (fun i => a i.succ) * axis 1 k j) := by
  rw [combine, total_fin_succ]
  simp only [congruenceFrame, Fin.cases_zero, Fin.cases_succ, Int.mul_sub]
  rw [total_sub, sum_kronecker, total_mul_right]
  rfl

theorem congruence_span (d : Nat) (k : Fin n) (x : Vec n) :
    Span (congruenceFrame d k) x ↔ (d : Int) ∣ coordSum x := by
  constructor
  · intro hs
    obtain ⟨a, rfl⟩ := hs
    let z : Vec n := fun i => a i.succ
    have he : combine (congruenceFrame d k) a =
        fun j => a 0 * axis d k j + (z j - coordSum z * axis 1 k j) :=
      funext (congruence_formula d k a)
    rw [he, coordSum, total_add, total_sub, total_mul, total_mul]
    change (d : Int) ∣ a 0 * coordSum (axis d k) +
      (coordSum z - coordSum z * coordSum (axis 1 k))
    rw [sum_axis, sum_axis, Int.natCast_one, Int.mul_one, Int.sub_self, Int.add_zero]
    exact Int.dvd_mul_left _ _
  · intro hd
    obtain ⟨z, hz⟩ := hd
    refine ⟨Fin.cases z x, ?_⟩
    funext j
    rw [congruence_formula]
    simp only [Fin.cases_zero, Fin.cases_succ]
    rw [hz, Int.mul_comm (d : Int) z]
    by_cases he : k = j
    · simp [axis, he]
      omega
    · simp [axis, he]

def ambientCoeff (g : TypeId) (a : List Nat) : Int :=
  (((K g)^2 : Nat) : Int) * determinantCoeff g a

def classicalLattice (g : TypeId) (x : Vec g.n) : Prop :=
  (scale g : Int) ∣ coordSum x

def classicalGcd (g : TypeId) (hg : Valid g) : Nat :=
  frameGcd g (ambientCoeff g) (congruenceFrame (scale g) ⟨0, valid_rank g hg⟩)

theorem classicalGcd_iff (g : TypeId) (hg : Valid g) (d : Nat) :
    d ∣ classicalGcd g hg ↔ Common g (ambientCoeff g) (classicalLattice g) d := by
  rw [classicalGcd, frameGcd_iff]
  have he : Span (congruenceFrame (scale g) ⟨0, valid_rank g hg⟩) = classicalLattice g :=
    funext fun x => propext (congruence_span _ _ x)
  rw [he]

theorem classical_axes (g : TypeId) (i : Fin g.n) :
    classicalLattice g (axis (scale g) i) := by
  rw [classicalLattice, sum_axis]
  exact Int.dvd_refl _

theorem scale_entry (g : TypeId) (a : List Nat) :
    entry (scaledCoeff g) a = scale g ^ wt a * entry (ambientCoeff g) a := by
  simp only [entry, scaledCoeff, ambientCoeff, Int.natAbs_mul, Int.natAbs_natCast]
  simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem classicalGcd_dvd_scaled (g : TypeId) (hg : Valid g) :
    classicalGcd g hg ∣ mixed g (scaledCoeff g) := by
  rw [dvd_mixed_iff]
  intro a ha
  obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
  rw [scale_entry, hw]
  exact common_axes g _ _ _ _ (classical_axes g) ((classicalGcd_iff g hg _).mp
    (Nat.dvd_refl _)) _ hl hw

theorem classical_lattice_support (g : TypeId) (hg : Valid g) (hc : Classical g)
    {q : Nat} (hp : Prime q) : q ∣ classicalGcd g hg ↔ q ≤ h g := by
  constructor
  · intro hd
    exact (scaled_support g hg hc hp).mp (Nat.dvd_trans hd (classicalGcd_dvd_scaled g hg))
  · intro hl
    apply (classicalGcd_iff _ _ _).mpr
    intro w hw _
    exact Nat.dvd_trans ((prime_fac_iff hp _).mpr hl) (height_forced_frame g hg _ w hw)

theorem classical_common_support (g : TypeId) (hg : Valid g) (hc : Classical g)
    {q : Nat} (hp : Prime q) :
    Common g (ambientCoeff g) (classicalLattice g) q ↔ q ≤ h g :=
  (classicalGcd_iff g hg q).symm.trans (classical_lattice_support g hg hc hp)

/-- The all-slot polar magnitude at h copies of each scaled axis. -/
theorem classical_balanced (g : TypeId) (hc : Classical g) :
    let w := (word (fun _ : Fin g.n => h g)).map (axis (scale g))
    w.length = degree g ∧ (∀ x ∈ w, classicalLattice g x) ∧
      (polar (ambientCoeff g) w).natAbs = balancedNat g := by
  have hrep : List.ofFn (fun _ : Fin g.n => h g) = List.replicate g.n (h g) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_replicate]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map, word_length, hrep, wt_replicate]
    rfl
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact classical_axes g i
  · rw [polar_word, hrep, ← scale_entry, balanced_entry g hc]

/-- In fundamental coweight coordinates the simple coroots are exactly
    the rows of the Cartan matrix. -/
def rows (n : Nat) (A : Roots.Rows) : Fin n → Vec n :=
  fun i j => ((A[i.val]?).getD [])[j.val]?.getD 0

def inverseG : Roots.Rows := [[2,3],[1,2]]
def inverseF : Roots.Rows := [[2,3,2,1],[3,6,4,2],[4,8,6,3],[2,4,3,2]]

theorem inverseG_ok : ∀ i j : Fin 2,
    combine (rows 2 Roots.cartanG2) (rows 2 inverseG i) j = axis 1 i j := by decide +kernel
theorem inverseF_ok : ∀ i j : Fin 4,
    combine (rows 4 Roots.cartanF4) (rows 4 inverseF i) j = axis 1 i j := by decide +kernel

theorem corootG_eq (c : Coeff) :
    frameGcd ⟨.G,2⟩ c (rows 2 Roots.cartanG2) = mixed ⟨.G,2⟩ c :=
  frameGcd_eq _ _ _ (fun i => ⟨rows 2 inverseG i, funext (inverseG_ok i)⟩)
theorem corootF_eq (c : Coeff) :
    frameGcd ⟨.F,4⟩ c (rows 4 Roots.cartanF4) = mixed ⟨.F,4⟩ c :=
  frameGcd_eq _ _ _ (fun i => ⟨rows 4 inverseF i, funext (inverseF_ok i)⟩)

end Door21.Frame
