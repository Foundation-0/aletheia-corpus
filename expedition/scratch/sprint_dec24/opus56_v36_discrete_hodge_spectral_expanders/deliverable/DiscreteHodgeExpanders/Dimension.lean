import DiscreteHodgeExpanders.Projection

/-!
# Dimension of a rational solution space

`HasDim P k` says that the vectors satisfying `P` have a basis of `k` elements.
The number `k` is unique, and a triple of matrix identities certifies the
dimension of a kernel.
-/

namespace DiscreteHodgeExpanders

/-- Linear independence of a finite family. -/
def Indep {n k : Nat} (b : Fin k → Vec n) : Prop :=
  ∀ c : Fin k → Rat, comb c b = 0 → c = 0

/-- The set `P` is the span of `k` independent vectors, all of which lie in `P`. -/
def HasDim {n : Nat} (P : Vec n → Prop) (k : Nat) : Prop :=
  ∃ b : Fin k → Vec n, (∀ i, P (b i)) ∧ Indep b ∧ ∀ x, P x → ∃ c, x = comb c b

/-- Skip index `j` by sending it to the last index. -/
def skip {l : Nat} (j : Fin (l + 1)) (i : Fin l) : Fin (l + 1) :=
  if i.castSucc = j then Fin.last l else i.castSucc

theorem skip_ne {l : Nat} (j : Fin (l + 1)) (i : Fin l) : skip j i ≠ j := by
  unfold skip
  split
  · rename_i h; intro e; rw [← e] at h
    have := congrArg Fin.val h
    simp at this; omega
  · assumption

theorem skip_inj {l : Nat} (j : Fin (l + 1)) {i k : Fin l} (h : skip j i = skip j k) : i = k := by
  unfold skip at h
  apply Fin.ext
  by_cases h1 : i.castSucc = j <;> by_cases h2 : k.castSucc = j <;> simp only [h1, h2, ite_true, ite_false] at h
  · have a := congrArg Fin.val h1; have b := congrArg Fin.val h2; simp at a b; omega
  · have a := congrArg Fin.val h; simp at a; omega
  · have a := congrArg Fin.val h; simp at a; omega
  · have a := congrArg Fin.val h; simpa using a

/-- A homogeneous system with more unknowns than equations has a nonzero solution. -/
theorem exists_null_vector : ∀ {k l : Nat} (A : Mat k l), k < l → ∃ x : Vec l, x ≠ 0 ∧ mv A x = 0
  | 0, l, A, h => by
    refine ⟨one, fun e => ?_, funext (fun i => i.elim0)⟩
    have := congrFun e ⟨0, h⟩
    simp [one] at this
  | k + 1, 0, _, h => by omega
  | k + 1, l + 1, A, h => by
    by_cases hz : ∀ j, A 0 j = 0
    · obtain ⟨x, hx, hA⟩ := exists_null_vector (fun i : Fin k => A i.succ) (by omega)
      refine ⟨x, hx, funext (fun i => ?_)⟩
      refine Fin.cases ?_ (fun i => congrFun hA i) i
      show fsum (fun j => A 0 j * x j) = 0
      rw [fsum_congr (g := fun _ => 0), fsum_zero]
      intro j; rw [hz j]; grind
    · obtain ⟨j, hj⟩ := Classical.not_forall.mp hz
      obtain ⟨y, hy, hA⟩ := exists_null_vector
        (fun (i : Fin k) (t : Fin l) =>
          A i.succ (skip j t) - A 0 (skip j t) / A 0 j * A i.succ j) (by omega)
      let x : Vec (l + 1) :=
        fun s => fsum (fun t => y t * (delta (skip j t) s - A 0 (skip j t) / A 0 j * delta j s))
      have hrow : ∀ i, fsum (fun s => A i s * x s)
          = fsum (fun t => y t * (A i (skip j t) - A 0 (skip j t) / A 0 j * A i j)) := by
        intro i
        rw [fsum_congr (g := fun s => fsum (fun t => y t *
          (delta (skip j t) s * A i s - A 0 (skip j t) / A 0 j * (delta j s * A i s)))), fsum_swap]
        · refine fsum_congr (fun t => ?_)
          rw [fsum_mul_left, fsum_sub, fsum_mul_left, fsum_delta, fsum_delta]
        · intro s
          rw [← fsum_mul_left]; exact fsum_congr (fun t => by grind)
      refine ⟨x, fun e => hy (funext (fun t => ?_)), funext (fun i => ?_)⟩
      · have h1 : x (skip j t) = 0 := congrFun e (skip j t)
        have h2 : x (skip j t) = y t := by
          show fsum _ = _
          rw [← fsum_delta t y]
          refine fsum_congr (fun u => ?_)
          rw [delta_ne (Ne.symm (skip_ne j t))]
          by_cases hu : t = u
          · subst hu; rw [delta_self, delta_self]; grind
          · rw [delta_ne hu, delta_ne (fun e => hu (skip_inj j e).symm)]; grind
        exact h2.symm.trans h1
      · refine Fin.cases ?_ (fun i => ?_) i
        · show fsum _ = _
          rw [hrow, fsum_congr (g := fun _ => 0), fsum_zero]; · rfl
          intro t
          have := Rat.div_mul_cancel (a := A 0 (skip j t)) hj
          rw [this]; grind
        · show fsum _ = _
          rw [hrow]
          exact (fsum_congr (fun t => by grind)).trans (congrFun hA i)

/-- An independent family inside the span of `k` vectors has at most `k` elements. -/
theorem indep_le_span {n k l : Nat} (a : Fin k → Vec n) (b : Fin l → Vec n)
    (hb : Indep b) (h : ∀ i, ∃ c, b i = comb c a) : l ≤ k := by
  apply Nat.le_of_not_lt
  intro hlt
  have ⟨C, hC⟩ : ∃ C : Fin l → Fin k → Rat, ∀ i, b i = comb (C i) a :=
    ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩
  obtain ⟨x, hx, hz⟩ := exists_null_vector (fun (i : Fin k) (j : Fin l) => C j i) hlt
  apply hx
  apply hb
  funext t
  show fsum (fun i => x i * b i t) = 0
  rw [fsum_congr (g := fun i => fsum (fun j => a j t * (C i j * x i))), fsum_swap,
    fsum_congr (g := fun _ => 0), fsum_zero]
  · intro j
    have := congrFun hz j
    simp only [mv, vzero_apply] at this
    rw [fsum_mul_left, this]; grind
  · intro i
    rw [hC i]
    show x i * fsum _ = _
    rw [← fsum_mul_left]; exact fsum_congr (fun j => by grind)

/-- The dimension of a solution space is well defined. -/
theorem hasDim_unique {n k l : Nat} {P : Vec n → Prop} (h1 : HasDim P k) (h2 : HasDim P l) :
    k = l := by
  obtain ⟨a, ha, hai, has⟩ := h1
  obtain ⟨b, hb, hbi, hbs⟩ := h2
  exact Nat.le_antisymm (indep_le_span b a hai (fun i => hbs _ (ha i)))
    (indep_le_span a b hbi (fun i => has _ (hb i)))

/-- Only the zero vector satisfies `P` when the dimension is zero. -/
theorem hasDim_zero {n : Nat} {P : Vec n → Prop} (h : HasDim P 0) {x : Vec n} (hx : P x) :
    x = 0 := by
  obtain ⟨b, _, _, hs⟩ := h
  obtain ⟨c, hc⟩ := hs x hx
  rw [hc]; rfl

/-- Kernel certificate. The columns of `B` lie in the kernel of `M`, `C` is a left
inverse of `B`, and `B C + K M` is the identity. -/
def KernelCert {m n k : Nat} (M : Mat m n) (B : Mat n k) (C : Mat k n) (K : Mat n m) : Prop :=
  (∀ i j, mm M B i j = 0) ∧ (∀ i j, mm C B i j = delta i j) ∧
    ∀ i j, mm B C i j + mm K M i j = delta i j

instance {m n k : Nat} (M : Mat m n) (B : Mat n k) (C : Mat k n) (K : Mat n m) :
    Decidable (KernelCert M B C K) := by unfold KernelCert; infer_instance

/-- A kernel certificate determines the dimension of the kernel. -/
theorem KernelCert.hasDim {m n k : Nat} {M : Mat m n} {B : Mat n k} {C : Mat k n} {K : Mat n m}
    (h : KernelCert M B C K) : HasDim (fun x => mv M x = 0) k := by
  obtain ⟨h1, h2, h3⟩ := h
  have hB : ∀ c : Vec k, comb c (fun j i => B i j) = mv B c := fun c => (mv_eq_comb B c).symm
  refine ⟨fun j i => B i j, fun j => funext (fun i => h1 i j), fun c hc => ?_, fun x hx => ?_⟩
  · have e1 : mm C B = delta := funext (fun i => funext (h2 i))
    rw [hB] at hc
    have := mv_mm C B c
    rw [hc, mv_zero, e1, mv_delta] at this
    exact this
  · refine ⟨mv C x, ?_⟩
    rw [hB]
    have e2 : madd (mm B C) (mm K M) = delta := funext (fun i => funext (h3 i))
    have := mv_madd (mm B C) (mm K M) x
    have hx' : mv M x = 0 := hx
    rw [e2, mv_delta, mv_mm, mv_mm, hx', mv_zero] at this
    rw [this]; funext i; simp only [vadd_apply, vzero_apply]; grind

end DiscreteHodgeExpanders
