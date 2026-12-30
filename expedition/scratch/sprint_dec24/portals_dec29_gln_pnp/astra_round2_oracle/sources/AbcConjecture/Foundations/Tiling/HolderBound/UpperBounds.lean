module

public import AbcConjecture.Foundations.Tiling.HolderBound.Defs

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.HolderBound
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]

theorem restriction_label_extension {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    Res S fun z : W → Y × M => if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := Res.restriction_localSum (X := fun _ : W => Y) q (fun _ _ => 1) fun (t : M) x => if j x = t then S x else 0
  convert h using 2 with z z
  · simp
  · rfl

theorem unitOn_erase {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p) (z : W → M) :
    unitOn (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  have key : (∀ a ∈ univ.erase p, ∀ b ∈ univ.erase p, z a = z b) ↔ ∀ a, a ≠ p → z a = z u := by
    refine ⟨fun h a ha => h a (by simpa) u (by simpa), fun h a ha b hb => ?_⟩
    rw [h a (ne_of_mem_erase ha), h b (ne_of_mem_erase hb)]
  simp only [unitOn, key]

variable (F : PFun P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem val_kronecker_unitOn_le (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => place₂ q p y v) = Set.range (place₁ b y)) :
    F.val (at' (kr (two T u c) (unitOn (A := J) (univ.erase o))) (place₂ q p y)) ≤
      F.val (at' (two T u c) (place₂ q p y)) + F.g (place₁ b y) * Real.log (Fintype.card J) := by
  refine (F.mul_le ..).trans (le_of_eq ?_)
  rw [F.unitOn_eq, F.g_congr h]

theorem twist_le_of_q :
    F.val (at' (twist w T u c) (place₂ q p y)) ≤
      F.val (at' (two T u c) (place₂ q p y)) + F.g (place₁ q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.res ((restriction_label_extension _ (fun z => (z (some (some u))).2) none).trans ?_) _)
    (val_kronecker_unitOn_le F T u c y q p (some none) ?_)
  · refine Res.sub' (fun o a => o.elim ((a.1.1.1, (w a.2)⁻¹ • a.1.1.2), a.2) fun _ => a.1) fun z => ?_
    simp only [kr, twist, two, unitOn_erase (u := some (some u)) (p := some none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, Option.some.injEq, eq_inv_smul_iff]
    by_cases h : (z (some (some u))).1.2 = (z none).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

theorem twist_le_of_p (hG : Moves G T u c) :
    F.val (at' (twist w T u c) (place₂ q p y)) ≤
      F.val (at' (two T u c) (place₂ q p y)) + F.g (place₁ p y) * Real.log (Fintype.card J) := by
  choose r hT hc using hG
  refine le_trans (F.res ((restriction_label_extension _ (fun z => (z (some (some u))).2) (some none)).trans ?_) _)
    (val_kronecker_unitOn_le F T u c y q p none ?_)
  · refine Res.sub' (fun o a => o.elim a.1 fun o' => o'.elim ((a.1.1.1, w a.2 • a.1.1.2), a.2)
      fun v => ((r (w a.1.2) v a.1.1.1, a.1.1.2), a.1.2)) fun z => ?_
    simp only [kr, twist, two, unitOn_erase (u := some (some u)) (p := none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, hc]
    by_cases h : (z (some (some u))).1.2 = (z (some none)).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, hT, smul_left_cancel_iff, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

end AbcFoundations.Tiling.HolderBound
