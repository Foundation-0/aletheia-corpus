import Door29.Eval

/-! # A Weyl-equivariant system of linear coordinates on the finite torus -/

namespace Door21.Torus.Transfer
open Lean.Grind Semiring Ring
open AddCommMonoid (zero_add)
attribute [local instance] Ring.intCast
variable {R : Type} [CommRing R] {n : Nat}

def coord (A : Fin n → V n) (S : List (V n)) (X : V n → R) (i : Fin n) : R :=
  (S.map fun a => Int.cast (dot (A i) a) * X (plus a a)).sum

def F (A : Fin n → V n) (S : List (V n)) (X : V n → R) (r : V n) : R :=
  ((List.finRange n).map fun i => Int.cast (r i) * coord A S X i).sum

theorem F_basis (A : Fin n → V n) (S : List (V n)) (X : V n → R) (i : Fin n) :
    F A S X (basis i) = coord A S X i := by
  rw [F, Weyl.sum_one _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
  · simp only [basis, ite_true, intCast_one, one_mul]
  · intro j _ h
    rw [basis, ite_eq_right h, intCast_zero, zero_mul]

theorem F_pairing (A : Fin n → V n) (S : List (V n)) (X : V n → R) (r : V n) :
    F A S X r = (S.map (fun a => Int.cast (pairing A r a) * X (plus a a))).sum := by
  induction S with
  | nil =>
    simp only [F, coord, List.map_nil, List.sum_nil, mul_zero]
    exact eval_sum_zero _ _ (fun _ _ => rfl)
  | cons a S ih =>
    have piece (l : List (Fin n)) :
        (l.map (fun i => Int.cast (r i) * (Int.cast (dot (A i) a) * X (plus a a)))).sum =
        Int.cast ((l.map (fun i => r i * dot (A i) a)).sum) * X (plus a a) := by
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil, intCast_zero, zero_mul]
      | cons i l ihl =>
        simp only [List.map_cons, List.sum_cons, intCast_add, intCast_mul, right_distrib,
          mul_assoc, ihl]
    simp only [F, coord, List.map_cons, List.sum_cons, left_distrib, eval_sum_add, piece] at *
    rw [ih]
    rfl

theorem sum_perm {α : Type} {l m : List α} (p : l.Perm m) (f : α → R) :
    (l.map f).sum = (m.map f).sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | swap x y t =>
    simp only [List.map_cons, List.sum_cons]
    exact AddCommMonoid.add_left_comm _ _ _

theorem F_refl {A : Fin n → V n} {S : List (V n)}
    (hd : ∀ i, A i i = 2) (hs : ∀ i j, A i j = A j i) (i : Fin n)
    (he : (S.map (refl A i)).Perm S) (X : V n → R) (r : V n) :
    F A S X (refl A i r) = F A S (fun a => X (refl A i a)) r := by
  rw [F_pairing, F_pairing,
    ← sum_perm he (fun a => Int.cast (pairing A (refl A i r) a) * X (plus a a))]
  simp only [List.map_map, Function.comp_def, ← pairing_move hs, Weyl.r_twice hd, Weyl.r_plus]

end Door21.Torus.Transfer
