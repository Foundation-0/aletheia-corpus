import RigidityCollapse.Definite
/-
Rigidity in a neighbourhood. A prestress certificate excludes every nearby placement with the same member
lengths, not only smooth motions. Distances are measured by sums of squares, so no square roots are needed.
-/
open Lean.Grind Std
set_option linter.unusedSectionVars false

namespace RigidityCollapse

section Bounds
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {κ ρ η : Type} [Enum κ] [Enum ρ] [Enum η]

/-- Squared size of a vector. -/
def size2 (v : κ → K) : K := dot v v

theorem size2_nonneg (v : κ → K) : 0 ≤ size2 v := sum_nonneg fun x => sq_nonneg (v x)

theorem eq_zero_of_size2 {v : κ → K} (h : size2 v = 0) (x : κ) : v x = 0 := by
  have := (sum_eq_zero_iff fun x => sq_nonneg (v x)).1 h x
  refine Classical.byContradiction fun n => ?_
  have := sq_pos n; grind

theorem sum_mul_sum (f : κ → K) (g : ρ → K) : (sum fun x => sum fun y => f x * g y) = sum f * sum g := by
  rw [← sum_mul]; exact sum_congr fun x => mul_sum _ _

theorem cauchy_schwarz (u v : κ → K) : dot u v * dot u v ≤ size2 u * size2 v := by
  have p : 0 ≤ sum fun x => sum fun y => (u x * v y - u y * v x) * (u x * v y - u y * v x) :=
    sum_nonneg fun x => sum_nonneg fun y => sq_nonneg _
  rw [sum_congr (g := fun x => (sum fun y => u x * u x * (v y * v y)) + ((sum fun y => v x * v x * (u y * u y))
      - 2 * sum fun y => u x * v x * (u y * v y))) fun x => by
    rw [← mul_sum, ← sum_sub, ← sum_add]; exact sum_congr fun y => by grind,
    sum_add, sum_sub, mul_sum, sum_mul_sum (fun x => u x * u x) (fun y => v y * v y),
    sum_mul_sum (fun x => v x * v x) (fun y => u y * u y), sum_mul_sum (fun x => u x * v x) (fun y => u y * v y)] at p
  unfold size2 dot; grind

/-- Every matrix is bounded. -/
theorem app_bound (A : ρ → κ → K) : ∃ C, 0 ≤ C ∧ ∀ v, size2 (app A v) ≤ C * size2 v := by
  refine ⟨sum fun r => size2 (A r), sum_nonneg fun r => size2_nonneg _, fun v => ?_⟩
  rw [← sum_mul]; exact sum_le fun r => cauchy_schwarz _ _

/-- An injective matrix is bounded below. -/
theorem app_bound_below {A : ρ → κ → K} (inj : ∀ v, Ker A v → ∀ x, v x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ v, size2 v ≤ C * size2 (app A v) := by
  obtain ⟨X, hX⟩ := exists_ginv A
  obtain ⟨C, C0, hC⟩ := app_bound X
  refine ⟨C, C0, fun v => ?_⟩
  have e : app X (app A v) = v := funext fun x => by
    have := inj (fun x => app X (app A v) x - v x) (fun r => by rw [app_sub, hX]; grind) x
    grind
  have := hC (app A v); rwa [e] at this

/-- `2 u · v ≤ θ |u|² + |v|² / θ`. -/
theorem young {θ : K} (h : 0 < θ) (u v : κ → K) : 2 * dot u v ≤ θ * size2 u + size2 v / θ := by
  have i := inv_pos h
  have p : 0 ≤ sum fun x => θ⁻¹ * ((θ * u x - v x) * (θ * u x - v x)) :=
    sum_nonneg fun x => mul_nonneg (Std.le_of_lt i) (sq_nonneg _)
  have t : θ * θ⁻¹ = 1 := by grind
  rw [sum_congr (g := fun x => θ * (u x * u x) + (θ⁻¹ * (v x * v x) - 2 * (u x * v x))) fun x => by grind,
    sum_add, sum_sub, mul_sum, mul_sum, mul_sum] at p
  unfold size2 dot; grind

theorem size2_add (u v : κ → K) : size2 (fun x => u x + v x) ≤ 2 * size2 u + 2 * size2 v := by
  unfold size2 dot
  rw [← mul_sum, ← mul_sum, ← sum_add]
  exact sum_le fun x => by have := sq_nonneg (u x - v x); grind

/-- **Coercivity from pivots.** -/
theorem LDL.coercive {n : Nat} {H L : Fin n → Fin n → K} {D : Fin n → K} (h : LDL H L D) (hD : ∀ k, 0 < D k) :
    ∃ C, 0 ≤ C ∧ ∀ c, size2 c ≤ C * quad H c := by
  obtain ⟨C, C0, hC⟩ := app_bound_below (A := tr L) fun v hv x => Classical.byContradiction fun n => by
    obtain ⟨k, hk⟩ := h.injective ⟨x, n⟩
    exact hk (hv k)
  have S0 : 0 ≤ sum fun k => (D k)⁻¹ := sum_nonneg fun k => Std.le_of_lt (inv_pos (hD k))
  refine ⟨C * sum fun k => (D k)⁻¹, mul_nonneg C0 S0, fun c => ?_⟩
  have key : size2 (app (tr L) c) ≤ (sum fun k => (D k)⁻¹) * quad H c := by
    rw [h.squares, ← mul_sum]
    refine sum_le fun k => ?_
    show app (tr L) c k * app (tr L) c k ≤ (sum fun k => (D k)⁻¹) * (D k * (app (tr L) c k * app (tr L) c k))
    have i := le_sum (f := fun k => (D k)⁻¹) (fun k => Std.le_of_lt (inv_pos (hD k))) k
    have d := hD k
    have m := mul_nonneg (mul_nonneg (show 0 ≤ (sum fun k => (D k)⁻¹) - (D k)⁻¹ by grind) (Std.le_of_lt d))
      (sq_nonneg (app (tr L) c k))
    have t : D k * (D k)⁻¹ = 1 := by grind
    generalize (sum fun k => (D k)⁻¹) = S at *
    generalize (D k)⁻¹ = I at *
    generalize app (tr L) c k = z at *
    clear hC C0 S0 h
    have : (S - I) * D k * (z * z) = S * (D k * (z * z)) - D k * I * (z * z) := by grind
    rw [this, t] at m
    grind
  refine Std.le_trans (hC c) (Std.le_trans (mul_le_mul_left C0 key) ?_)
  rw [show C * ((sum fun k => (D k)⁻¹) * quad H c) = C * (sum fun k => (D k)⁻¹) * quad H c by grind]
  exact Std.le_refl _

end Bounds

section Neighbourhood
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {V ε : Type} [Enum V] [DecidableEq V] [Enum ε] {d : Nat}

/-- The energy form is a dot product with a matrix. -/
theorem bilin_bound (G : Graph V ε) (w : ε → K) : ∃ C, 0 ≤ C ∧ ∀ u v : V × Fin d → K, ∃ z : V × Fin d → K,
    bilin G w u v = dot u z ∧ size2 z ≤ C * size2 v := by
  let M : V × Fin d → V × Fin d → K := fun x y => if y.2 = x.2 then stressMatrix G w x.1 y.1 else 0
  obtain ⟨C, C0, hC⟩ := app_bound M
  refine ⟨C, C0, fun u v => ⟨app M v, ?_, hC v⟩⟩
  have e : ∀ i c, app M v (i, c) = sum fun j => stressMatrix G w i j * v (j, c) := fun i c => by
    show sum (fun y : V × Fin d => (if y.2 = c then stressMatrix G w i y.1 else 0) * v y) = _
    rw [sum_prod]
    refine sum_congr fun j => ?_
    rw [← sum_ite_eq c fun a => stressMatrix G w i j * v (j, a)]
    exact sum_congr fun a => by split <;> grind
  rw [bilin_eq_matrix, sum_comm, dot, sum_prod]
  refine sum_congr fun i => sum_congr fun c => ?_
  rw [e, ← mul_sum]; exact sum_congr fun j => by grind

theorem len2_bound (G : Graph V ε) (u : V × Fin d → K) (e : ε) : 0 ≤ len2 G u e ∧ len2 G u e ≤ 4 * size2 u := by
  refine ⟨sum_nonneg fun c => sq_nonneg _, ?_⟩
  have one : ∀ i, (sum fun c => u (i, c) * u (i, c)) ≤ size2 u := fun i => by
    rw [size2, dot, sum_prod]
    exact le_sum (f := fun i => sum fun c => u (i, c) * u (i, c)) (fun i => sum_nonneg fun c => sq_nonneg _) i
  have a := one (G.a e); have b := one (G.b e)
  have : len2 G u e ≤ (2 * sum fun c => u (G.a e, c) * u (G.a e, c)) + 2 * sum fun c => u (G.b e, c) * u (G.b e, c) := by
    rw [← mul_sum, ← mul_sum, ← sum_add]
    refine sum_le fun c => ?_
    have := sq_nonneg (u (G.a e, c) + u (G.b e, c))
    unfold diff; grind
  grind

/-- **Rigidity in a neighbourhood.** Suppose a self-stress has positive pivots on a complete list of flexes, and the
pins `Pin` stop every trivial motion. Then some neighbourhood of `p` contains no other pinned placement with the same
member lengths. This holds although first-order flexes exist. -/
theorem local_rigid {G : Graph V ε} {p : V × Fin d → K} {w : ε → K} {n : Nat} {f : Fin n → V × Fin d → K}
    {L : Fin n → Fin n → K} {D : Fin n → K} (F : Faithful p) (B : Basis (Motion G p) (Sum.elim (triv p) f))
    (hw : Stress G p w) (cert : LDL (fun i j => bilin G w (f i) (f j)) L D) (hD : ∀ k, 0 < D k)
    {Pin : V × Fin d → Prop} (pins : ∀ v, Triv p v → (∀ x, Pin x → v x = 0) → ∀ x, v x = 0) :
    ∃ r, 0 < r ∧ ∀ q : V × Fin d → K, (∀ x, Pin x → q x = p x) → (∀ e, len2 G q e = len2 G p e) →
      size2 (fun x => q x - p x) < r → ∀ x, q x = p x := by
  have cl : ∀ x, Decidable (Pin x) := fun x => Classical.propDecidable _
  -- rows: the rigidity matrix together with the pins
  let A : ε ⊕ (V × Fin d) → V × Fin d → K := Sum.elim (rig G p) fun x => if Pin x then unit x else fun _ => 0
  have A1 : ∀ v e, app A v (.inl e) = app (rig G p) v e := fun v e => rfl
  have A2 : ∀ v x, app A v (.inr x) = if Pin x then v x else 0 := fun v x => by
    show dot (if Pin x then unit x else fun _ => 0) v = _
    split
    · exact unit_dot v x
    · rw [dot_comm, dot_zero]
  have kerA : ∀ v, Ker A v ↔ Motion G p v ∧ ∀ x, Pin x → v x = 0 := fun v => by
    constructor
    · intro h
      exact ⟨fun e => h (.inl e), fun x hx => by have := h (.inr x); rw [A2] at this; simpa [hx] using this⟩
    · rintro ⟨h1, h2⟩ (e | x)
      · exact h1 e
      · rw [A2]; split
        · rename_i hx; exact h2 x hx
        · rfl
  -- coercivity of the energy on pinned motions
  obtain ⟨b', B'⟩ := B.exists_dual (motion_subspace G p)
  obtain ⟨C1, C10, h1⟩ := cert.coercive hD
  obtain ⟨C2, C20, h2⟩ := app_bound_below (A := Sum.elim A fun i => b' (.inr i)) fun v hv x => by
    have k := (kerA v).1 fun r => hv (.inl r)
    refine pins v ?_ k.2 x
    have T := (triv_subspace p).lcomb (fun k => dot (b' (.inl k)) v) (triv_basis F).mem
    rwa [show (fun x => sum fun k => dot (b' (.inl k)) v * triv p k x) = v from funext fun x => by
      rw [B'.span v k.1 x, sum_sum, sum_eq_zero (f := fun i => dot (b' (.inr i)) v * _) fun i => by
        rw [show dot (b' (.inr i)) v = 0 from hv (.inr i)]; grind]
      simp only [Sum.elim]; grind] at T
  have coer : ∀ v, Ker A v → size2 v ≤ C2 * C1 * energy G w v := fun v hv => by
    have m := ((kerA v).1 hv).1
    have e : energy G w v = quad (fun i j => bilin G w (f i) (f j)) fun i => dot (b' (.inr i)) v := by
      have T := (triv_subspace p).lcomb (fun k => dot (b' (.inl k)) v) (triv_basis F).mem
      rw [← energy_comb]
      refine Eq.trans (congrArg _ (funext fun x => (B'.span v m x).trans ?_)) (energy_triv hw T)
      rw [sum_sum]; simp only [Sum.elim]; grind
    have s : size2 (app (Sum.elim A fun i => b' (.inr i)) v) = size2 fun i => dot (b' (.inr i)) v := by
      show sum (fun r => app (Sum.elim A fun i => b' (.inr i)) v r * app (Sum.elim A fun i => b' (.inr i)) v r) = _
      rw [sum_sum, sum_eq_zero fun r => by
        rw [show app (Sum.elim A fun i => b' (.inr i)) v (.inl r) = 0 from hv r]; grind]
      show 0 + size2 (fun i => dot (b' (.inr i)) v) = _
      grind
    have a := h2 v
    have b := mul_le_mul_left C20 (h1 fun i => dot (b' (.inr i)) v)
    rw [s] at a; rw [← e] at b; grind
  obtain ⟨X, hX⟩ := exists_ginv A
  obtain ⟨C3, C30, h3⟩ := app_bound X
  obtain ⟨C4, C40, h4⟩ := bilin_bound (d := d) G w
  -- constants
  let E : K := 2 * (C2 * C1) + 1
  have E0 : 0 < E := by have := mul_nonneg C20 C10; show 0 < 2 * (C2 * C1) + 1; grind
  let Q : K := (2 * E * (E * C4 + (1 + C4)) + 2) * C3 * (4 * nat (card ε)) + 1
  have Q0 : 0 < Q := by
    have a := mul_nonneg (show 0 ≤ E by grind) C40
    have b := mul_nonneg (show 0 ≤ E by grind) (show 0 ≤ E * C4 + (1 + C4) by grind)
    have c := mul_nonneg (mul_nonneg (show 0 ≤ 2 * E * (E * C4 + (1 + C4)) + 2 by grind) C30)
      (show 0 ≤ 4 * nat (card ε) by have := nat_nonneg (K := K) (card ε); grind)
    show 0 < _ + 1; grind
  refine ⟨Q⁻¹, inv_pos Q0, fun q hq len small => ?_⟩
  let u : V × Fin d → K := fun x => q x - p x
  have qu : q = fun x => p x + u x := funext fun x => by show q x = p x + (q x - p x); grind
  have hu : ∀ e, app (rig G p) u e = -(1 / 2) * len2 G u e := fun e => by
    have := len e
    rw [qu, len2_shift] at this; rw [rig_app]; grind
  -- the energy of the displacement is zero
  have e0 : energy G w u = 0 := by
    have a := energy_shift hw u
    rw [← qu] at a
    rw [← a, energy_eq_len2, sum_congr fun e => by rw [len e], ← energy_eq_len2]
    exact bilin_stress hw p
  -- split the displacement into a flex `v` and a part controlled by the stretch
  let g : V × Fin d → K := app X (app A u)
  let v : V × Fin d → K := fun x => u x - g x
  have hv : Ker A v := fun r => by show app A (fun x => u x - g x) r = 0; rw [app_sub]; have := hX u r; grind
  have uv : u = fun x => v x + g x := funext fun x => by show u x = u x - g x + g x; grind
  have sg : size2 g ≤ C3 * (4 * nat (card ε) * (size2 u * size2 u)) := by
    refine Std.le_trans (h3 _) (mul_le_mul_left C30 ?_)
    show sum (fun r => app A u r * app A u r) ≤ _
    rw [sum_sum, sum_eq_zero (f := fun x => app A u (.inr x) * _) fun x => by
      rw [A2]; split
      · rename_i hx; rw [show u x = 0 by show q x - p x = 0; rw [hq x hx]; grind]; grind
      · grind]
    have : (sum fun e => app A u (.inl e) * app A u (.inl e)) ≤ sum fun _ : ε => 4 * (size2 u * size2 u) :=
      sum_le fun e => by
        rw [A1, hu]
        obtain ⟨l0, l1⟩ := len2_bound G u e
        have := mul_nonneg (show 0 ≤ 4 * size2 u - len2 G u e by grind) (show 0 ≤ 4 * size2 u + len2 G u e by grind)
        grind
    rw [sum_const] at this; grind
  -- the flex part is controlled by the other part
  obtain ⟨z, z1, z2⟩ := h4 v g
  obtain ⟨y, y1, y2⟩ := h4 g g
  have ev : energy G w v = -(2 * dot v z) - dot g y := by
    rw [uv, energy_add, z1] at e0
    have : energy G w g = dot g y := y1
    grind
  have yo := young (θ := E⁻¹) (inv_pos E0) v fun x => -z x
  have yn : size2 (fun x => -z x) = size2 z := sum_congr fun x => by grind
  have dn : dot v (fun x => -z x) = -dot v z := by rw [dot, dot, ← sum_neg]; exact sum_congr fun x => by grind
  rw [yn, dn, show size2 z / E⁻¹ = E * size2 z by grind] at yo
  have yy := young (θ := (1 : K)) (by grind) g fun x => -y x
  rw [show size2 (fun x => -y x) = size2 y from sum_congr fun x => by grind,
    show dot g (fun x => -y x) = -dot g y by rw [dot, dot, ← sum_neg]; exact sum_congr fun x => by grind] at yy
  have c := coer v hv
  have sv0 := size2_nonneg v
  have sg0 := size2_nonneg g
  have su0 := size2_nonneg u
  have vg : size2 v ≤ E * (E * C4 + (1 + C4)) * size2 g := by
    have t : E * E⁻¹ = 1 := by grind
    have c' : 2 * size2 v ≤ (E - 1) * (E⁻¹ * size2 v + E * size2 z - dot g y) := by
      have cc := mul_nonneg C20 C10
      have := mul_le_mul_left cc (show energy G w v ≤ E⁻¹ * size2 v + E * size2 z - dot g y by grind)
      show _ ≤ (2 * (C2 * C1) + 1 - 1) * _
      grind
    have z2' := mul_le_mul_left (Std.le_of_lt E0) z2
    have dy : -(2 * dot g y) ≤ size2 g + C4 * size2 g := by grind
    have E1 : 0 ≤ E - 1 := by have := mul_nonneg C20 C10; show 0 ≤ 2 * (C2 * C1) + 1 - 1; grind
    have m1 := mul_le_mul_left E1 (show E * size2 z - dot g y ≤ (E * C4 + (1 + C4)) * size2 g by
      have := mul_nonneg C40 sg0; grind)
    have cc4 := mul_nonneg (show 0 ≤ E * C4 + (1 + C4) by have := mul_nonneg (Std.le_of_lt E0) C40; grind) sg0
    have : (E - 1) * (E⁻¹ * size2 v) ≤ size2 v := by
      have i := inv_pos E0
      have := mul_nonneg (Std.le_of_lt i) sv0
      have : (E - 1) * (E⁻¹ * size2 v) = size2 v - E⁻¹ * size2 v := by grind
      grind
    grind
  have total : size2 u ≤ (Q - 1) * (size2 u * size2 u) := by
    have a : size2 u ≤ 2 * size2 v + 2 * size2 g := by have := size2_add v g; rwa [← uv] at this
    have E2 : 0 ≤ 2 * E * (E * C4 + (1 + C4)) + 2 := by
      have a := mul_nonneg (show 0 ≤ E by grind) C40
      have b := mul_nonneg (show 0 ≤ E by grind) (show 0 ≤ E * C4 + (1 + C4) by grind); grind
    have b := mul_le_mul_left E2 sg
    show _ ≤ ((2 * E * (E * C4 + (1 + C4)) + 2) * C3 * (4 * nat (card ε)) + 1 - 1) * _
    generalize E * C4 + (1 + C4) = J at *
    grind
  -- so a small displacement is zero
  have zero : size2 u = 0 := by
    refine Classical.byContradiction fun ne => ?_
    have pos : 0 < size2 u := by grind
    have t : Q * Q⁻¹ = 1 := by grind
    have s : Q * size2 u < 1 := by have := mul_lt_mul_left Q0 (show size2 u < Q⁻¹ from small); grind
    have := mul_pos pos (show 0 < 1 - Q * size2 u by grind)
    have := mul_pos pos pos
    grind
  intro x
  have := eq_zero_of_size2 zero x
  show q x = p x
  have : q x - p x = 0 := this
  grind

end Neighbourhood
end RigidityCollapse
