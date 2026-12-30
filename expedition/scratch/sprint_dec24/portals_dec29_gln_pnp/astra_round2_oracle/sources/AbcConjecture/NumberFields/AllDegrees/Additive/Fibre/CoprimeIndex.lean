import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality

open scoped ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations NumberField

private abbrev scalar {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem scalar_mul {R : Type} [CommRing R] (a b : R) : scalar (a * b) = scalar a * scalar b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem scalar_add {R : Type} [CommRing R] (a b : R) : scalar (a + b) = scalar a + scalar b := by
  ext i j
  simp

private theorem op_mono (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.O)
    {S S' : (A.pl ℓ).T.toPP.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_bar_le (A : Host) (ℓ : Nat.Primes) (c : A.O) (U : A.M.Sub Unit) :
    A.B.op ℓ (scalar c) (A.B.bar ℓ U) ≤ A.B.bar ℓ U := by
  refine (A.B.bar_op ℓ _ U).trans ((A.B.bar ℓ).mono ?_)
  have e : toField (scalar c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (PP.Sub.map_smul_le _ _ U).trans (PP.Sub.map_one U).le

private theorem bar_top_eq (A : Host) (ℓ : Nat.Primes) : A.B.bar ℓ (⊤ : A.M.Sub Unit) = (A.pl ℓ).T.o := by
  rw [A.B.bar_unit]
  exact (A.pl ℓ).bar_top

private theorem bar_le_o (A : Host) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.bar ℓ U ≤ (A.pl ℓ).T.o := by
  rw [← bar_top_eq A ℓ]
  exact (A.B.bar ℓ).mono le_top

private theorem op_o_le (A : Host) (ℓ : Nat.Primes) (c : A.O) :
    A.B.op ℓ (scalar c) (A.pl ℓ).T.o ≤ (A.pl ℓ).T.o := by
  rw [← bar_top_eq A ℓ]
  exact op_bar_le A ℓ c ⊤

private theorem op_nat_bar (A : Host) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (scalar (m : A.O)) (A.B.bar ℓ U) = A.B.bar ℓ U := by
  have e : scalar (m : A.O) = intCastMatrix₂ A.O ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.bar ℓ U ∈ (A.pl ℓ).T.C Unit := (A.B.bar_pure ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have hv : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.op_int, A.B.ell ℓ _ hC _ hm0, hv, Nat.cast_zero]
  exact Closed.uniformizerPow_zero hC

private theorem op_le_of_le_o (A : Host) (ℓ : Nat.Primes) (c : A.O) {S : (A.pl ℓ).T.toPP.Sub Unit}
    (h : S ≤ (A.pl ℓ).T.o) : A.B.op ℓ (scalar c) S ≤ A.B.op ℓ (scalar c) (A.pl ℓ).T.o :=
  op_mono A ℓ _ h

private theorem bar_le_sup (A : Host) (ℓ : Nat.Primes) (α β : A.O) (hαβ : CoprimeAt ℓ α β)
    (Y Z : (A.pl ℓ).T.toPP.Sub Unit) (hY : A.B.op ℓ (scalar α) (A.pl ℓ).T.o ≤ Y)
    (hZ : A.B.op ℓ (scalar β) (A.pl ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.bar ℓ U ≤ (A.B.bar ℓ U ⊓ Y) ⊔ (A.B.bar ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.O) (W : (A.pl ℓ).T.toPP.Sub Unit), A.B.op ℓ (scalar c) (A.pl ℓ).T.o ≤ W →
      A.B.op ℓ (scalar (d * c)) (A.B.bar ℓ U) ≤ A.B.bar ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (op_bar_le A ℓ _ U) ?_
    rw [mul_comm, scalar_mul, A.B.op_mul]
    exact (op_le_of_le_o A ℓ c ((op_bar_le A ℓ d U).trans (bar_le_o A ℓ U))).trans hW
  calc A.B.bar ℓ U = A.B.op ℓ (scalar (m : A.O)) (A.B.bar ℓ U) := (op_nat_bar A ℓ m hm U).symm
    _ = A.B.op ℓ (scalar (x * α) + scalar (y * β)) (A.B.bar ℓ U) := by rw [← scalar_add, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z hZ))

private theorem rel_add_rel (A : Host) (ℓ : Nat.Primes) (α β : A.O) (hαβ : CoprimeAt ℓ α β)
    (Y Z : (A.pl ℓ).T.toPP.Sub Unit) (hY : A.B.op ℓ (scalar α) (A.pl ℓ).T.o ≤ Y)
    (hZ : A.B.op ℓ (scalar β) (A.pl ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.pl ℓ).T.rel (A.B.bar ℓ U) Y + (A.pl ℓ).T.rel (A.B.bar ℓ U) Z =
      (A.pl ℓ).T.rel (A.B.bar ℓ U) (Y ⊓ Z) := by
  have modular := (A.pl ℓ).T.rel_modular (A := A.B.bar ℓ U) (B := A.B.bar ℓ U) (a := A.B.bar ℓ U ⊓ Y)
    (b := A.B.bar ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.pl ℓ).T.rel_inf, (A.pl ℓ).T.rel_inf, sup_idem, inf_idem,
    (A.pl ℓ).T.rel_of_le (bar_le_sup A ℓ α β hαβ Y Z hY hZ U), zero_add] at modular
  rw [modular, ← (A.pl ℓ).T.rel_inf (A.B.bar ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem coprimeAt_mul {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R} (hb : CoprimeAt ℓ a b)
    (hc : CoprimeAt ℓ a c) : CoprimeAt ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem coprimeAt_one {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : CoprimeAt ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem coprimeIndex : CoprimeIndex := by
  intro A ℓ k a Y X U hco hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.pl ℓ).T.rel (A.B.bar ℓ U) (Y v) =
      (A.pl ℓ).T.rel (A.B.bar ℓ U) (s.inf Y) ∧ A.B.op ℓ (scalar (∏ v ∈ s, a v)) (A.pl ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.pl ℓ).T.rel_of_le le_top], le_top⟩
    | insert v s hv ih =>
      have hcop : CoprimeAt ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => coprimeAt_mul ℓ) (coprimeAt_one ℓ _)
          fun w hw => hco (fun e => hv (e ▸ hw))
      rw [Finset.sum_insert hv, Finset.inf_insert, Finset.prod_insert hv, ih.1]
      refine ⟨rel_add_rel A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [scalar_mul, A.B.op_mul]
        exact (op_mono A ℓ _ (op_o_le A ℓ _)).trans (hY v).1
      · rw [mul_comm, scalar_mul, A.B.op_mul]
        exact (op_mono A ℓ _ (op_o_le A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.pl ℓ).T.rel_anti_right _ (Finset.le_inf fun v _ => (hY v).2)

end AbcNumberFields.DegreeFree.Layer.Bounded
