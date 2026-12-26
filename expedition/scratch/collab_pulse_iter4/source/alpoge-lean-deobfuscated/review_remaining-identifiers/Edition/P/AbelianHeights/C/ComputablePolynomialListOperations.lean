/- Reading edition
Proves computability of Boolean and list combinators and of every list-encoded integer
polynomial operation, including arithmetic, derivatives, truncation and specialization,
assembling them into one computability statement.
-/

module
public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates
public import P.AbelianHeights.C.ComputabilityCombinators

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

variable {α β : Type} [Primcodable α] [Primcodable β]

@[fun_prop] private theorem computable_list_take {f : α → List β} {n : α → ℕ} (hf : Computable f)
    (hn : Computable n) : Computable fun a => (f a).take (n a) :=
  Primrec.list_take.to_comp.comp hn hf

@[fun_prop] private theorem computable_beq [BEq β] [LawfulBEq β] {f g : α → β}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a == g a := by
  classical
  exact (ListComputable.ite2 (ListComputable.computable_pred_eq hf hg) (Computable.const true) (Computable.const false)).of_eq
    fun a => by
    by_cases h : f a = g a <;> simp [h]

@[fun_prop] private theorem computable_and {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

@[fun_prop] private theorem computable_or {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a || g a :=
  Primrec.or.to_comp.comp hf hg

@[fun_prop] private theorem computable_not {f : α → Bool} (hf : Computable f) :
    Computable fun a => !f a :=
  Primrec.not.to_comp.comp hf

@[fun_prop] private theorem computable_list_all2 {f : α → List β} {h : α → β → Bool}
    (hf : Computable f) (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).all (h a) :=
  (ListComputable.foldr hf (h := fun a b r => h a b && r) (s := fun _ => true) (by fun_prop)
    (by fun_prop)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] private theorem computable_list_contains {f : α → List ℕ} {x : α → ℕ}
    (hf : Computable f) (hx : Computable x) : Computable fun a => (f a).contains (x a) :=
  (ListComputable.foldr hf (h := fun a b r => (x a == b) || r) (s := fun _ => false) (by fun_prop)
    (by fun_prop)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; simp [Bool.beq_eq_decide_eq]

@[fun_prop] private theorem computable_ite_nat_eq {i j : α → ℕ} {f g : α → β} (hi : Computable i)
    (hj : Computable j) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if i a = j a then f a else g a :=
  ListComputable.ite2 (ListComputable.computable_pred_eq hi hj) hf hg

@[fun_prop] private theorem computable_add3 {f g : α → SparsePoly} (hf : Computable f)
    (hg : Computable g) : Computable fun a => SparsePoly.add (f a) (g a) :=
  Computable.list_append.comp hf hg

@[fun_prop] private theorem computable_poly_neg {f : α → SparsePoly} (hf : Computable f) :
    Computable fun a => SparsePoly.neg2 (f a) := by
  unfold SparsePoly.neg2; fun_prop

@[fun_prop] private theorem computable_poly_listOp {f g : α → List ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => SparsePoly.addExponents (f a) (g a) := by
  unfold SparsePoly.addExponents; fun_prop

@[fun_prop] private theorem computable_mul4 {f g : α → SparsePoly} (hf : Computable f)
    (hg : Computable g) : Computable fun a => SparsePoly.mul (f a) (g a) := by
  unfold SparsePoly.mul; fun_prop

@[fun_prop] private theorem computable_const_of_computable_int {f : α → ℤ} (hf : Computable f) :
    Computable fun a => SparsePoly.const (f a) := by
  unfold SparsePoly.const; fun_prop

private theorem pow_eq_iterate_mul (p : SparsePoly) (k : ℕ) :
    SparsePoly.pow p k = (SparsePoly.mul p)^[k] (SparsePoly.const 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[fun_prop] private theorem computable_pow3 {f : α → SparsePoly} {k : α → ℕ} (hf : Computable f)
    (hk : Computable k) : Computable fun a => SparsePoly.pow (f a) (k a) :=
  (ListComputable.iterate (h := fun a => SparsePoly.mul (f a)) (by fun_prop) hk
    (computable_const_of_computable_int (Computable.const 1))).of_eq fun a => (pow_eq_iterate_mul _ _).symm

@[fun_prop] private theorem computable_poly_coord {f : α → ℕ} (hf : Computable f) :
    Computable fun a => SparsePoly.coord3 (f a) := by
  unfold SparsePoly.coord3; fun_prop

@[fun_prop] private theorem computable_poly_pderiv {i : α → ℕ} {f : α → SparsePoly} (hi : Computable i)
    (hf : Computable f) : Computable fun a => SparsePoly.pderiv2 (i a) (f a) := by
  unfold SparsePoly.pderiv2; fun_prop

@[fun_prop] private theorem computable_poly_trunc {n : α → ℕ} {f : α → SparsePoly} (hn : Computable n)
    (hf : Computable f) : Computable fun a => SparsePoly.trunc (n a) (f a) := by
  unfold SparsePoly.trunc; fun_prop

@[fun_prop] private theorem computable_poly_pairList {f : α → List (SparsePoly × SparsePoly)}
    (hf : Computable f) : Computable fun a => SparsePoly.sumProducts (f a) := by
  unfold SparsePoly.sumProducts; fun_prop

@[fun_prop] private theorem computable_base_supplement {f : α → List ℤ} (hf : Computable f) :
    Computable fun a => SparsePoly.linearForm8 (f a) := by
  unfold SparsePoly.linearForm8; fun_prop

@[fun_prop] private theorem computable_poly_specialize {n : α → ℕ} {l : α → List ℤ}
    {f : α → SparsePoly} (hn : Computable n) (hl : Computable l) (hf : Computable f) :
    Computable fun a => SparsePoly.substituteLinearForm (n a) (l a) (f a) := by
  unfold SparsePoly.substituteLinearForm; fun_prop

@[fun_prop] private theorem computable_specializedCoeff {n : α → ℕ} {f : α → SparsePoly} {e : α → List ℕ}
    (hn : Computable n) (hf : Computable f) (he : Computable e) :
    Computable fun a => SparsePoly.coeff6 (n a) (f a) (e a) := by
  unfold SparsePoly.coeff6; fun_prop

@[fun_prop] private theorem computable_poly_binaryOp {n : α → ℕ} {f g : α → SparsePoly} (hn : Computable n)
    (hf : Computable f) (hg : Computable g) :
    Computable fun a => SparsePoly.polyEqCheck (n a) (f a) (g a) := by
  unfold SparsePoly.polyEqCheck; fun_prop

@[fun_prop] private theorem computable_poly_filter {n : α → ℕ} {ok : α → ℕ → Bool}
    {f : α → SparsePoly} (hn : Computable n) (hOkComputable : Computable fun x : α × ℕ => ok x.1 x.2)
    (hf : Computable f) : Computable fun a => SparsePoly.usesOnlyAllowed (n a) (ok a) (f a) := by
  unfold SparsePoly.usesOnlyAllowed; fun_prop

@[fun_prop] private theorem computable_size {n : α → ℕ} {f : α → SparsePoly} (hn : Computable n)
    (hf : Computable f) : Computable fun a => SparsePoly.size (n a) (f a) := by
  unfold SparsePoly.size; fun_prop

theorem polynomial_ops_computable : sparsePolyOpsComputable :=
  ⟨computable_add3 Computable.fst Computable.snd, computable_poly_neg Computable.id,
    computable_mul4 Computable.fst Computable.snd, computable_pow3 Computable.fst Computable.snd,
    computable_const_of_computable_int Computable.id, computable_poly_coord Computable.id,
    computable_poly_pderiv Computable.fst Computable.snd, computable_poly_trunc Computable.fst Computable.snd,
    computable_poly_pairList Computable.id, by fun_prop, by fun_prop, by fun_prop,
    computable_size Computable.fst Computable.snd⟩

end ArithmeticCore.AbelianHeights2
