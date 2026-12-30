import Door29.Coxeter
import Door29.Packing

namespace Door21

/-! The two exceptional Cartan matrices of determinant one, in fundamental
    coweight coordinates. Rows are the positive roots in simple coordinates,
    sorted by height and then lexicographically as in the source verifier. -/

def rootsG : List (List Nat) :=
  [[0,1],[1,0],[1,1],[2,1],[3,1],[3,2]]

def rootsF : List (List Nat) :=
  [[0,0,0,1],[0,0,1,0],[0,1,0,0],[1,0,0,0],
   [0,0,1,1],[0,1,1,0],[1,1,0,0],[0,1,1,1],
   [0,1,2,0],[1,1,1,0],[0,1,2,1],[1,1,1,1],
   [1,1,2,0],[0,1,2,2],[1,1,2,1],[1,2,2,0],
   [1,1,2,2],[1,2,2,1],[1,2,2,2],[1,2,3,1],
   [1,2,3,2],[1,2,4,2],[1,3,4,2],[2,3,4,2]]

def smallRoots (g : TypeId) : List (List Nat) :=
  match g.fam with
  | .G => rootsG
  | .F => rootsF
  | _ => []

/-- Ordinary integer coefficient of the squared product, defined by
    convolution. In particular the definition contains no packed digits. -/
def smallCoeff (g : TypeId) (a : List Nat) : Int :=
  (Packing.coeff a (Packing.expand g.n (smallRoots g ++ smallRoots g)) : Int)

theorem small_height_G :
    (rootsG.map wt).prod = heightProd ⟨.G,2⟩ ∧
    rootsG.length * 2 = degree ⟨.G,2⟩ := by decide

theorem small_height_F :
    (rootsF.map wt).prod = heightProd ⟨.F,4⟩ ∧
    rootsF.length * 2 = degree ⟨.F,4⟩ := by decide

theorem small_entry_packed (g : TypeId) (w a : List Nat) (b : Nat)
    (hw : w.length = g.n) (hrs : ∀ r ∈ smallRoots g, r.length = g.n)
    (hb : Packing.pack w 1 (smallRoots g) ^ 2 < b)
    (hx : ∀ x : List Nat, x.length = g.n →
      wt x = (smallRoots g).length + (smallRoots g).length →
      Packing.dot x w = Packing.dot a w → x = a) :
    entry (smallCoeff g) a =
      ((Packing.pack w b (smallRoots g) ^ 2 / b^(Packing.dot a w)) % b) * afac a := by
  rw [entry, smallCoeff, Int.natAbs_natCast,
    Packing.extract_square _ _ _ _ _ hw hrs hb hx]

theorem small_entry_G (i j : Nat) (hw : i+j=12) :
    entry (smallCoeff ⟨.G,2⟩) [i,j] =
      ((Packing.pack [1,0] (2^16) rootsG ^ 2 / (2^16)^(Packing.dot [i,j] [1,0])) %
        (2^16)) * afac [i,j] := by
  apply small_entry_packed ⟨.G,2⟩ [1,0] [i,j] (2^16) rfl (by decide) (by decide +kernel)
  intro x hl hd hx
  change x.length = 2 at hl
  change wt x = 12 at hd
  match x with
  | [a,b] =>
    simp [Packing.dot] at hd hx
    simp
    omega
  | [] | [_] | _ :: _ :: _ :: _ => simp at hl

/-- Radix 49 is larger than the total degree. Three digits determine
    the fourth exponent as the difference from 48. -/
theorem small_entry_F (i j k l : Nat) (hw : i+j+k+l=48) :
    entry (smallCoeff ⟨.F,4⟩) [i,j,k,l] =
      ((Packing.pack [1,49,2401,0] (2^90) rootsF ^ 2 /
        (2^90)^(Packing.dot [i,j,k,l] [1,49,2401,0])) % (2^90)) * afac [i,j,k,l] := by
  apply small_entry_packed ⟨.F,4⟩ [1,49,2401,0] [i,j,k,l] (2^90) rfl
    (by decide) (by decide +kernel)
  intro x hl hd hx
  change x.length = 4 at hl
  change wt x = 48 at hd
  match x with
  | [a,b,c,d] =>
    simp [Packing.dot] at hd hx
    have : c = k := by omega
    simp
    omega
  | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at hl

theorem small_g1 : entry (smallCoeff ⟨.G,2⟩) [6,6] = 1566604800 := by
  rw [small_entry_G 6 6 rfl]
  decide +kernel

theorem small_g2 : entry (smallCoeff ⟨.G,2⟩) [5,7] = 834624000 := by
  rw [small_entry_G 5 7 rfl]
  decide +kernel

theorem small_f1 : entry (smallCoeff ⟨.F,4⟩) [12,12,12,12] =
    5844681556700408542607126251261170960572897820672000000000 := by
  rw [small_entry_F 12 12 12 12 rfl]
  decide +kernel

theorem small_f2 : entry (smallCoeff ⟨.F,4⟩) [11,11,11,15] =
    1893768145521848540994593058558481182524732080128000000000 := by
  rw [small_entry_F 11 11 11 15 rfl]
  decide +kernel

end Door21
