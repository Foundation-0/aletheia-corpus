import DiscreteHodgeExpanders.Core

/-!
# Orthogonal projection over the rationals

For a symmetric positive semidefinite form and a finite family of vectors,
every vector splits into a combination of the family and a residual that pairs
to zero with the family. The proof is a rational Gram-Schmidt induction, so no
square root or completeness argument enters.
-/

namespace DiscreteHodgeExpanders

/-- The linear combination `∑ i, c i * a i`. -/
def comb {n k : Nat} (c : Fin k → Rat) (a : Fin k → Vec n) : Vec n :=
  fun t => fsum (fun i => c i * a i t)

theorem ip_comb {n k : Nat} (c : Fin k → Rat) (a : Fin k → Vec n) (y : Vec n) :
    ip (comb c a) y = fsum (fun i => c i * ip (a i) y) := by
  simp only [ip, comb]
  rw [fsum_congr (g := fun t => fsum (fun i => c i * a i t * y t)), fsum_swap]
  · refine fsum_congr (fun i => ?_)
    rw [← fsum_mul_left]; exact fsum_congr (fun t => by grind)
  · intro t
    rw [Rat.mul_comm, ← fsum_mul_left]; exact fsum_congr (fun i => by grind)

theorem ip_comb_zero {n k : Nat} (c : Fin k → Rat) (a : Fin k → Vec n) (y : Vec n)
    (h : ∀ i, ip (a i) y = 0) : ip (comb c a) y = 0 := by
  rw [ip_comb, fsum_congr (g := fun _ => 0), fsum_zero]
  intro i; rw [h i]; grind

/-- Matrix action as a combination of columns. -/
theorem mv_eq_comb {m n : Nat} (A : Mat m n) (x : Vec n) :
    mv A x = comb x (fun j i => A i j) := by
  funext i; exact fsum_congr (fun j => by grind)

/-- Existence of the orthogonal projection onto a finite span. -/
theorem projection_exists {n : Nat} {S : Mat n n} (hs : Symm S) (hp : PSD S) :
    ∀ {k : Nat} (a : Fin k → Vec n) (w : Vec n),
      ∃ c : Fin k → Rat, ∀ i, ip (a i) (mv S (w - comb c a)) = 0
  | 0, _, _ => ⟨fun _ => 0, fun i => i.elim0⟩
  | k + 1, a, w => by
    obtain ⟨y, hy⟩ := projection_exists hs hp (fun i : Fin k => a i.succ) (a 0)
    obtain ⟨z, hz⟩ := projection_exists hs hp (fun i : Fin k => a i.succ) w
    generalize hr : a 0 - comb y (fun i : Fin k => a i.succ) = r at hy
    generalize hq : w - comb z (fun i : Fin k => a i.succ) = s at hz
    have key : ∃ c : Rat, ip r (mv S s) = c * ip r (mv S r) := by
      by_cases e : ip r (mv S r) = 0
      · exact ⟨0, by rw [bf_comm hs, psd_null hs hp e s]; grind⟩
      · exact ⟨ip r (mv S s) / ip r (mv S r), (Rat.div_mul_cancel e).symm⟩
    obtain ⟨c, hc⟩ := key
    refine ⟨fun i => Fin.cases c (fun j => z j - c * y j) i, ?_⟩
    have hres : w - comb (fun i => Fin.cases c (fun j => z j - c * y j) i) a = s - c * r := by
      rw [← hr, ← hq]
      funext t
      have h1 : fsum (fun i : Fin k => (z i - c * y i) * a i.succ t)
          = fsum (fun i : Fin k => z i * a i.succ t)
            - c * fsum (fun i : Fin k => y i * a i.succ t) := by
        rw [← fsum_mul_left, ← fsum_sub]; exact fsum_congr (fun i => by grind)
      simp only [vsub_apply, smul_apply, comb, fsum, Fin.cases_zero, Fin.cases_succ, h1]
      grind
    rw [hres]
    have htail : ∀ i : Fin k, ip (a i.succ) (mv S (s - c * r)) = 0 := by
      intro i
      have h1 := hy i
      have h2 := hz i
      simp only [mv_sub, mv_smul, ip_sub_right, ip_smul_right, h1, h2]; grind
    refine Fin.cases ?_ htail
    have hsplit : a 0 = r + comb y (fun i : Fin k => a i.succ) := by
      rw [← hr]; funext t; simp only [vadd_apply, vsub_apply]; grind
    rw [hsplit, ip_add_left, ip_comb_zero _ _ _ htail]
    simp only [mv_sub, mv_smul, ip_sub_right, ip_smul_right, hc]; grind

/-- Least squares over the rationals: the normal equations are always solvable. -/
theorem least_squares {m n : Nat} (A : Mat m n) (w : Vec m) :
    ∃ x : Vec n, mv (tr A) (w - mv A x) = 0 := by
  obtain ⟨c, hc⟩ := projection_exists symm_delta psd_delta (fun j i => A i j) w
  refine ⟨c, funext (fun j => ?_)⟩
  have h := hc j
  rw [mv_delta, ← mv_eq_comb] at h
  exact h

end DiscreteHodgeExpanders
