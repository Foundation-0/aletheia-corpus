import Door29.Torus

namespace Door21.Torus

variable {n : Nat}

structure DenData (A : Fin n → V n) (P : List (V n)) (rho : V n) (h : Nat) : Prop where
  top : peak P = rho
  pos : ∀ r ∈ P, 0 < ht r
  pair : ∀ i, dot (A i) rho = 2
  flip : ∀ i, ∃ L : List (V n), P.Perm (basis i :: L) ∧ (L.map (refl A i)).Perm L
  diag : ∀ i, A i i = 2
  bound : ∀ x, Orbit (refl A) rho x → ∀ i, (dot (A i) x).natAbs ≤ 2*(h-1)
  dominant : ∀ x, (∀ i, 2 ≤ dot (A i) x) → ht x ≤ ht rho → x = rho

end Door21.Torus
