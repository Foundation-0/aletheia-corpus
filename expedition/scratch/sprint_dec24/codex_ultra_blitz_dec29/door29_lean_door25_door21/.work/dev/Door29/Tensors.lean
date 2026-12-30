import Door29.Columns
import Door29.Targets

/-!
# Five Door 25 decompositions

Each theorem quantifies over all three indices. A length certifies the
number of products in a particular scheme, without asserting minimality.
The positive common denominator multiplies the *target*. Each column's
multiplier is checked to be an exact quotient.
-/

namespace Door25

/-- Zero extension of a finite vector. `Valid` checks every length. -/
def coord : List Int → Vec
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, i+1 => coord as i

def entry (l : List Term) (D : Int) (i j k : Nat) : Int :=
  (l.map fun t => D / t.d * coord t.u i * coord t.v j * coord t.w k).sum

abbrev Valid (l : List Term) (D : Int) (n r : Nat) : Prop :=
  l.length = r ∧ 0 < D ∧ ∀ t ∈ l, (0 < t.d ∧ t.d * (D / t.d) = D ∧
    ∀ v ∈ [t.u, t.v, t.w], (v.length = n ∧ ∃ a ∈ v, a ≠ 0))

abbrev Ternary (l : List Term) : Prop :=
  ∀ t ∈ l, (t.d = 1 ∧ ∀ v ∈ [t.u, t.v, t.w], ∀ a ∈ v, (a = -1 ∨ a = 0 ∨ a = 1))

abbrev Entrywise (l : List Term) (D : Int) (n : Nat) (op : Vec → Vec → Vec) : Prop :=
  ∀ i j k : Fin n, entry l D i j k = D * op (unit i) (unit j) k

theorem divisor_dvd {l : List Term} {D : Int} {n r : Nat}
    (h : Valid l D n r) {t : Term} (ht : t ∈ l) : t.d ∣ D :=
  ⟨D / t.d, (h.2.2 t ht).2.1.symm⟩

section Certificates
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

theorem z21_valid : Valid Z21 1 8 21 ∧ Ternary Z21 := by decide +kernel
theorem f20_valid : Valid F20 24 7 20 := by decide +kernel
theorem f21_valid : Valid F21T 1 7 21 ∧ Ternary F21T := by decide +kernel
theorem o24_valid : Valid O24 24 8 24 := by decide +kernel
theorem o28_valid : Valid O28T 1 8 28 ∧ Ternary O28T := by decide +kernel

theorem z21_exact : Entrywise Z21 1 8 zorn := by decide +kernel
theorem f20_exact : Entrywise F20 24 7 fano := by decide +kernel
theorem f21_exact : Entrywise F21T 1 7 fano := by decide +kernel
theorem o24_exact : Entrywise O24 24 8 compact := by decide +kernel
theorem o28_exact : Entrywise O28T 1 8 compact := by decide +kernel

/-- The columns of P have Gram matrix 2I. -/
theorem zorn_gram : ∀ i j : Fin 8,
    ((List.range 8).map fun k => toZorn (unit i) k * toZorn (unit j) k).sum =
    2 * unit i j := by decide +kernel

/-- P transports the entire split tensor into Zorn coordinates. -/
theorem split_to_zorn : ∀ i j k : Fin 8,
    toZorn (split (unit i) (unit j)) k =
    zorn (toZorn (unit i)) (toZorn (unit j)) k := by decide +kernel

theorem imaginary_compact : ∀ i j k : Fin 7,
    compact (unit (i.val+1)) (unit (j.val+1)) (k.val+1) =
    fano (unit i) (unit j) k := by decide +kernel

end Certificates

end Door25
