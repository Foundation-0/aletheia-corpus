import RigidityCollapse.Conic
import RigidityCollapse.Suite.Counting
import RigidityCollapse.Suite.Prestress
import RigidityCollapse.Suite.Buckling
import RigidityCollapse.Suite.Falling
/-
Readable consequences of the theorems and certificates, and two examples that mark where the cusp statements stop.
-/
open Lean.Grind Std

namespace RigidityCollapse.Examples
open RigidityCollapse.Suite

/-- **One graph, two answers.** `K_{3,3}` has the count `m - s = 0` in both placements. Off every conic `m = s = 0`; on
the unit circle `m = s = 1`. -/
theorem k33_two_placements : k33General.ends = k33Circle.ends ∧
    (∀ m s, Flexes k33General.ends.graph k33General.pos.fn m → Stresses k33General.ends.graph k33General.pos.fn s →
      m = 0 ∧ s = 0) ∧
    ∀ m s, Flexes k33Circle.ends.graph k33Circle.pos.fn m → Stresses k33Circle.ends.graph k33Circle.pos.fn s →
      m = 1 ∧ s = 1 := by
  have a := k33General_claim.1 Rat _ emb_id
  have b := k33Circle_claim.1 Rat _ emb_id
  exact ⟨rfl, fun m s hm hs => ⟨flexes_unique hm a.1, stresses_unique hs a.2⟩,
    fun m s hm hs => ⟨flexes_unique hm b.1, stresses_unique hs b.2⟩⟩

/-- The six joints of `k33Circle`, sorted into the two sides of `K_{3,3}`. -/
def circle : (Fin 3 ⊕ Fin 3) × Fin 2 → Rat := fun x =>
  k33Circle.pos.fn (x.1.elim (fun i : Fin 3 => ⟨i.1, by omega⟩) fun j : Fin 3 => ⟨j.1 + 3, by omega⟩, x.2)

/-- **The circle is the reason.** The general theorem on `K_{3,3}` finds the flex without a certificate, because the six
joints satisfy `x² + y² = 1`. -/
theorem k33_flexible_on_circle : OnConic circle ∧ ¬ ∀ v, Motion (bip 3 3) circle v → Triv circle v := by
  have on : OnConic circle := by
    let c : Pair 3 → Rat := fun k => if k.1.1 = k.1.2 then (if k.1.1 = 2 then -1 else 1) else 0
    have zero : (every fun i => decide (app (monomials circle) c i = 0)) = true := by decide +kernel
    exact ⟨c, fun i => of_decide_eq_true (every_iff.1 zero i), ⟨(0, 0), by decide⟩, by decide +kernel⟩
  have T : Triangle circle := by
    intro u h
    have h0 : (sum fun i => u i * hat circle (.inl i) 0) = u 0 - u 2 := by
      simp only [sum_fin_succ, sum_fin_zero]
      rw [show hat circle (.inl 0) 0 = 1 by decide +kernel, show hat circle (.inl (Fin.succ 0)) 0 = 0 by decide +kernel,
        show hat circle (.inl (Fin.succ (Fin.succ 0))) 0 = -1 by decide +kernel]
      show u 0 * 1 + (u 1 * 0 + (u 2 * -1 + 0)) = _
      grind
    have h1 : (sum fun i => u i * hat circle (.inl i) 1) = u 1 := by
      simp only [sum_fin_succ, sum_fin_zero]
      rw [show hat circle (.inl 0) 1 = 0 by decide +kernel, show hat circle (.inl (Fin.succ 0)) 1 = 1 by decide +kernel,
        show hat circle (.inl (Fin.succ (Fin.succ 0))) 1 = 0 by decide +kernel]
      show u 0 * 0 + (u 1 * 1 + (u 2 * 0 + 0)) = _
      grind
    have h2 : (sum fun i => u i * hat circle (.inl i) 2) = u 0 + u 1 + u 2 := by
      simp only [sum_fin_succ, sum_fin_zero]
      show u 0 * 1 + (u 1 * 1 + (u 2 * 1 + 0)) = _
      grind
    have a := h 0; have b := h 1; have c := h 2
    rw [h0] at a; rw [h1] at b; rw [h2] at c
    intro i
    match i with
    | 0 => grind
    | 1 => grind
    | 2 => grind
  exact ⟨on, fun r => (k33_rigid_iff T (faithful_plane (i := .inl 0) (j := .inl 1) (.inl (by decide +kernel)))).1 r on⟩

/-- **One line, two signs.** Three joints in line have one flex. Tension stabilizes it, the reversed forces destabilize
it, and under tension no first-order motion except the trivial ones extends to second order. -/
theorem line_tension_compression :
    let p := tautChain.frame.pos.fn
    let G := tautChain.frame.ends.graph
    Flexes G p 1 ∧ Stabilizes G p tautChain.prestress.get ∧ Destabilizes G p (fun k => -tautChain.prestress.get k) ∧
      ∀ v a, SecondOrder G p v a → Triv p v := by
  have a := tautChain_claim.2.2 Rat _ emb_id
  exact ⟨a.1, a.2.1, destabilizes_neg_iff.2 a.2.1, a.2.2.1⟩

/-- **Four links.** With `k = L = 1` the straight column resists every shape at the load `0.585` and gives way to one at
the load `0.586`. -/
theorem four_links_bracket :
    (∀ x : Nat → Rat, Held 3 x → (∃ j, j ≤ 3 ∧ x j ≠ 0) → 0 < column 1 1 (117 / 200) 3 straight x) ∧
      ∃ x : Nat → Rat, Held 3 x ∧ column 1 1 (293 / 500) 3 straight x < 0 :=
  ⟨fourLinksBelow_claim Rat _ emb_id, _, ⟨by decide +kernel, by decide +kernel⟩,
    fourLinksAbove_claim Rat _ emb_id 1 (by decide)⟩

/-- **Order of the cuts decides.** The same frame, without any symmetry: both supports cut in one step leave it without
rotation, one support cut first leaves it turning. -/
theorem order_of_cuts : spin lopsidedBothAtOnce.mass.get (lopsidedBothAtOnce.motion 3) = 0 ∧
    spin lopsidedOneFirst.mass.get (lopsidedOneFirst.motion 3) = 52 / 3 :=
  ⟨(lopsidedBothAtOnce_claim.2.2.2 3).2.1, by decide +kernel⟩

/-- **One equilibrium does not mean monotone.** At `a = 3`, `b = 4` the discriminant is negative, so there is at most one
equilibrium, but `V'` is not increasing. -/
theorem single_but_not_monotone : disc (3 : Rat) 4 < 0 ∧ (∀ x y : Rat, cuspF 3 4 x = 0 → cuspF 3 4 y = 0 → x = y) ∧
    ¬ ∀ x y : Rat, x < y → cuspF 3 4 x < cuspF 3 4 y := by
  have d : disc (3 : Rat) 4 < 0 := by decide +kernel
  exact ⟨d, fun _ _ => unique_equilibrium (.inl d), fun h => absurd ((cuspF_mono_iff 3 4).1 h) (by decide +kernel)⟩

theorem even_of_cube {n k : Nat} (h : n * n * n = 2 * k) : ∃ c, n = 2 * c := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · exact ⟨n / 2, by omega⟩
  · have : n * n * n % 2 = 1 := by simp [Nat.mul_mod, e]
    omega

/-- **The rationals lack the root property.** `V'` for `a = 0`, `b = 2` changes sign between 1 and 2, but 2 has no
rational cube root. Statements that produce equilibria therefore ask for this property. -/
theorem rationals_lack_roots : ¬ CubicRoots Rat := by
  intro R
  obtain ⟨z, _, _, e⟩ := R 0 2 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cube : z * z * z = 2 := by unfold cuspF at e; grind
  have d := z.den_nz
  have ints : z.num * z.num * z.num = 2 * ((z.den * z.den * z.den : Nat) : Int) := by
    rw [← Rat.mkRat_self z, Rat.mkRat_mul_mkRat, Rat.mkRat_mul_mkRat, show (2 : Rat) = mkRat 2 1 by decide +kernel,
      Rat.mkRat_eq_iff (Nat.mul_ne_zero (Nat.mul_ne_zero d d) d) (by decide)] at cube
    omega
  have nats : z.num.natAbs * z.num.natAbs * z.num.natAbs = 2 * (z.den * z.den * z.den) := by
    have := congrArg Int.natAbs ints
    simpa [Int.natAbs_mul] using this
  obtain ⟨c, hc⟩ := even_of_cube nats
  obtain ⟨b, hb⟩ := even_of_cube (n := z.den) (k := 2 * (c * c * c)) (by rw [hc] at nats; grind)
  have g : 2 ∣ Nat.gcd z.num.natAbs z.den := Nat.dvd_gcd ⟨c, hc⟩ ⟨b, hb⟩
  rw [z.reduced] at g
  exact absurd g (by decide)

end RigidityCollapse.Examples
