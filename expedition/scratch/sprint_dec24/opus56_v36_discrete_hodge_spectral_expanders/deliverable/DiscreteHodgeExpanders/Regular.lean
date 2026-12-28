import DiscreteHodgeExpanders.Spectral

/-!
# Regular graphs: mixing, independent sets and cuts

Counts are natural numbers. `E(S, T)` counts ordered pairs `(u, v)` with `u ∈ S`,
`v ∈ T` and `u ~ v`, so an edge inside `S ∩ T` contributes two.
-/

namespace DiscreteHodgeExpanders

/-- Natural-number sum over `Fin n`. -/
def nsum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + nsum (fun i => f i.succ)

theorem nsum_cast : {n : Nat} → (f : Fin n → Nat) → (nsum f : Rat) = fsum (fun i => (f i : Rat))
  | 0, _ => rfl
  | n + 1, f => by simp only [nsum, fsum, Rat.natCast_add, nsum_cast (n := n)]

/-- Vertex sets as Boolean functions. -/
abbrev VSet (n : Nat) := Fin n → Bool

/-- Number of elements of a vertex set. -/
def card {n : Nat} (S : VSet n) : Nat := nsum (fun v => if S v then 1 else 0)

/-- Indicator vector. -/
def ind {n : Nat} (S : VSet n) : Vec n := fun v => if S v then 1 else 0

theorem card_cast {n : Nat} (S : VSet n) : (card S : Rat) = ip one (ind S) := by
  rw [ip_one]; unfold card; rw [nsum_cast]
  exact fsum_congr (fun v => by unfold ind; cases S v <;> rfl)

theorem ip_ind_self {n : Nat} (S : VSet n) : ip (ind S) (ind S) = (card S : Rat) := by
  rw [card_cast]
  exact fsum_congr (fun v => by unfold ind one; cases S v <;> simp)

theorem card_le {n : Nat} (S : VSet n) : (card S : Rat) ≤ (n : Rat) := by
  rw [card_cast, ← ip_one_one]
  exact fsum_le (fun v => by unfold ind one; cases S v <;> decide +kernel)

theorem card_nonneg {n : Nat} (S : VSet n) : (0 : Rat) ≤ (card S : Rat) := by
  rw [← ip_ind_self]; exact ip_self_nonneg _

/-- Simple undirected graph on `Fin n`. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

namespace Graph
variable {n : Nat} (G : Graph n)

/-- Adjacency matrix. -/
def A : Mat n n := fun u v => if G.adj u v then 1 else 0

/-- Combinatorial Laplacian. -/
def L : Mat n n := lapM G.A

/-- Every vertex has exactly `d` neighbours. -/
def Regular (d : Nat) : Prop := ∀ u, card (G.adj u) = d

instance (d : Nat) : Decidable (G.Regular d) := by unfold Regular; infer_instance

/-- Ordered adjacent pairs between two vertex sets. -/
def count (S T : VSet n) : Nat :=
  nsum (fun u => nsum (fun v => if S u && (T v && G.adj u v) then 1 else 0))

/-- Size of the edge boundary of `S`. -/
def boundary (S : VSet n) : Nat := G.count S (fun v => !S v)

/-- No two members of `S` are adjacent. -/
def Independent (S : VSet n) : Prop := ∀ u v, S u = true → S v = true → G.adj u v = false

theorem symm_A : Symm G.A := fun u v => by unfold A; rw [G.symm u v]

theorem A_nonneg (u v : Fin n) : 0 ≤ G.A u v := by
  unfold A; cases G.adj u v <;> decide +kernel

theorem deg_eq {d : Nat} (h : G.Regular d) (u : Fin n) : deg G.A u = (d : Rat) := by
  rw [← h u, card_cast, ip_one]; rfl

/-- The constant vector is an eigenvector of a regular graph with eigenvalue `d`. -/
theorem A_one {d : Nat} (h : G.Regular d) : mv G.A one = (d : Rat) * one := by
  funext u
  have := G.deg_eq h u
  show fsum (fun v => G.A u v * one v) = (d : Rat) * 1
  rw [← this, Rat.mul_one]
  exact fsum_congr (fun v => by unfold one; grind)

theorem preserves_A {d : Nat} (h : G.Regular d) : Preserves G.A :=
  preserves_of_rowsum G.symm_A (G.A_one h)

/-- On a regular graph `L = d I - A`. -/
theorem L_apply {d : Nat} (h : G.Regular d) (x : Vec n) : mv G.L x = (d : Rat) * x - mv G.A x := by
  funext u
  unfold L; rw [lap_apply]
  have e : fsum (fun v => G.A u v * (x u - x v)) = fsum (fun v => x u * G.A u v - G.A u v * x v) :=
    fsum_congr (fun v => by grind)
  rw [e, fsum_sub, fsum_mul_left]
  have := G.deg_eq h u
  unfold deg at this
  rw [this]
  show _ = (d : Rat) * x u - fsum (fun v => G.A u v * x v)
  grind

theorem L_form {d : Nat} (h : G.Regular d) (x : Vec n) :
    ip x (mv G.L x) = (d : Rat) * ip x x - ip x (mv G.A x) := by
  rw [G.L_apply h, ip_sub_right, ip_smul_right]

theorem count_cast (S T : VSet n) : (G.count S T : Rat) = ip (ind S) (mv G.A (ind T)) := by
  unfold count; rw [nsum_cast]
  refine fsum_congr (fun u => ?_)
  rw [nsum_cast]
  unfold mv
  rw [← fsum_mul_left]
  refine fsum_congr (fun v => ?_)
  unfold ind A
  cases S u <;> cases T v <;> cases G.adj u v <;> decide +kernel

/-- Projection of an indicator vector orthogonal to the constants. -/
def ctr (S : VSet n) : Vec n := ind S - ((card S : Rat) / (n : Rat)) * one

theorem ctr_mean0 (hn : 0 < n) (S : VSet n) : Mean0 (ctr S) := by
  unfold Mean0 ctr
  have h : (n : Rat) ≠ 0 := by simpa using Nat.ne_of_gt hn
  rw [ip_sub_right, ip_smul_right, ip_one_one, ← card_cast, Rat.div_mul_cancel h]; grind

theorem ctr_norm (hn : 0 < n) (S : VSet n) :
    ip (ctr S) (ctr S) = (card S : Rat) * (1 - (card S : Rat) / (n : Rat)) := by
  have h0 : ip one (ctr S) = 0 := ctr_mean0 hn S
  have e : ip (ctr S) (ctr S) = ip (ind S) (ctr S) - (card S : Rat) / (n : Rat) * ip one (ctr S) := by
    conv => lhs; unfold ctr
    rw [ip_sub_left, ip_smul_left]; rfl
  rw [e, h0]
  unfold ctr
  rw [ip_sub_right, ip_smul_right, ip_ind_self, ip_comm, ← card_cast]; grind

theorem ctr_form (hn : 0 < n) {d : Nat} (h : G.Regular d) (S T : VSet n) :
    ip (ctr S) (mv G.A (ctr T))
      = (G.count S T : Rat) - (d : Rat) * (card S : Rat) * (card T : Rat) / (n : Rat) := by
  have h0 : ip one (mv G.A (ctr T)) = 0 := G.preserves_A h _ (ctr_mean0 hn T)
  have e : ip (ctr S) (mv G.A (ctr T))
      = ip (ind S) (mv G.A (ctr T)) - (card S : Rat) / (n : Rat) * ip one (mv G.A (ctr T)) := by
    conv => lhs; arg 1; unfold ctr
    rw [ip_sub_left, ip_smul_left]
  rw [e, h0]
  unfold ctr
  rw [mv_sub, mv_smul, G.A_one h, ip_sub_right, ip_smul_right, ip_smul_right, ip_comm (ind S) one,
    ← card_cast, ← count_cast]
  simp only [Rat.div_def]; grind

/-- Expander mixing lemma in squared form, with both complement factors. The parameter
`q` is the squared spectral bound. -/
theorem expander_mixing (hn : 0 < n) {d : Nat} (h : G.Regular d) {q : Rat}
    (hq : NormBound G.A q) (S T : VSet n) :
    ((G.count S T : Rat) - (d : Rat) * (card S : Rat) * (card T : Rat) / (n : Rat))
      * ((G.count S T : Rat) - (d : Rat) * (card S : Rat) * (card T : Rat) / (n : Rat))
      ≤ q * ((card S : Rat) * (1 - (card S : Rat) / (n : Rat)))
          * ((card T : Rat) * (1 - (card T : Rat) / (n : Rat))) := by
  rw [← G.ctr_form hn h, ← ctr_norm hn S, ← ctr_norm hn T]
  have h1 := cauchy_schwarz (ctr S) (mv G.A (ctr T))
  have h2 := mul_le_left (ip_self_nonneg (ctr S)) (hq _ (ctr_mean0 hn T))
  grind

/-- Division by a positive natural number, as used for densities. -/
theorem density_bounds (hn : 0 < n) (S : VSet n) :
    0 ≤ (card S : Rat) / (n : Rat) ∧ (card S : Rat) / (n : Rat) ≤ 1 := by
  have hp : (0 : Rat) < (n : Rat) := cast_pos hn
  have h1 := card_le S
  have h2 := card_nonneg S
  have h3 : (card S : Rat) / (n : Rat) * (n : Rat) = (card S : Rat) := Rat.div_mul_cancel (by grind)
  generalize (card S : Rat) / (n : Rat) = r at *
  exact ⟨nonneg_of_mul hp (by grind), le_of_mul hp (by grind)⟩

/-- The usual weaker form of the mixing lemma. It needs `0 ≤ q`. -/
theorem expander_mixing_weak (hn : 0 < n) {d : Nat} (h : G.Regular d) {q : Rat} (h0 : 0 ≤ q)
    (hq : NormBound G.A q) (S T : VSet n) :
    ((G.count S T : Rat) - (d : Rat) * (card S : Rat) * (card T : Rat) / (n : Rat))
      * ((G.count S T : Rat) - (d : Rat) * (card S : Rat) * (card T : Rat) / (n : Rat))
      ≤ q * ((card S : Rat) * (card T : Rat)) := by
  have h1 := G.expander_mixing hn h hq S T
  have ⟨s0, _⟩ := density_bounds hn S
  have ⟨t0, _⟩ := density_bounds hn T
  have cs := card_nonneg S
  have ct := card_nonneg T
  have a1 : 0 ≤ (card S : Rat) * (1 - (card S : Rat) / (n : Rat)) := by
    rw [← ctr_norm hn]; exact ip_self_nonneg _
  have a2 := Rat.mul_nonneg cs s0
  have a3 := Rat.mul_nonneg ct t0
  generalize (card S : Rat) / (n : Rat) = s at *
  generalize (card T : Rat) / (n : Rat) = t at *
  have h2 := mul_le_left a1 (b := (card T : Rat) * (1 - t)) (c := (card T : Rat)) (by grind)
  have h3 := mul_le_left ct (b := (card S : Rat) * (1 - s)) (c := (card S : Rat)) (by grind)
  have h4 := mul_le_left h0 (b := (card S : Rat) * (1 - s) * ((card T : Rat) * (1 - t)))
    (c := (card S : Rat) * (card T : Rat)) (by grind)
  grind

theorem count_independent {S : VSet n} (h : G.Independent S) : (G.count S S : Rat) = 0 := by
  unfold count
  rw [nsum_cast, ← fsum_zero (n := n)]
  refine fsum_congr (fun u => ?_)
  rw [nsum_cast, ← fsum_zero (n := n)]
  refine fsum_congr (fun v => ?_)
  cases hu : S u <;> cases hv : S v <;> simp
  exact h u v hu hv

/-- Hoffman bound for independent sets, cleared of denominators. -/
theorem hoffman_mul (hn : 0 < n) {d : Nat} (h : G.Regular d) {μ : Rat} (hμ : 0 < μ)
    (hl : FormLower G.A (-μ)) {S : VSet n} (hS : G.Independent S) :
    (card S : Rat) * ((d : Rat) + μ) ≤ (n : Rat) * μ := by
  have hp : (0 : Rat) < (n : Rat) := cast_pos hn
  have h1 := hl _ (ctr_mean0 hn S)
  have e0 : (d : Rat) * (card S : Rat) * (card S : Rat) / (n : Rat)
      = (card S : Rat) * ((d : Rat) * ((card S : Rat) / (n : Rat))) := by
    simp only [Rat.div_def]; grind
  rw [G.ctr_form hn h, ctr_norm hn, G.count_independent hS, e0] at h1
  have h3 : (card S : Rat) / (n : Rat) * (n : Rat) = (card S : Rat) := Rat.div_mul_cancel (by grind)
  have h4 := card_nonneg S
  generalize (card S : Rat) / (n : Rat) = r at *
  by_cases e : (card S : Rat) = 0
  · rw [e]; have := Rat.mul_pos hp hμ; grind
  · have h5 : (card S : Rat) * (r * ((d : Rat) + μ)) ≤ (card S : Rat) * μ := by grind
    have h6 := le_of_mul (by grind) h5
    have h7 := mul_le_left (a := (n : Rat)) (by grind) h6
    grind

/-- Hoffman bound `|S| ≤ n μ / (d + μ)`. -/
theorem hoffman (hn : 0 < n) {d : Nat} (h : G.Regular d) {μ : Rat} (hμ : 0 < μ)
    (hl : FormLower G.A (-μ)) {S : VSet n} (hS : G.Independent S) :
    (card S : Rat) ≤ (n : Rat) * μ / ((d : Rat) + μ) := by
  have h1 := G.hoffman_mul hn h hμ hl hS
  have hd : (0 : Rat) ≤ (d : Rat) := Rat.natCast_nonneg
  have h2 : (n : Rat) * μ / ((d : Rat) + μ) * ((d : Rat) + μ) = (n : Rat) * μ :=
    Rat.div_mul_cancel (by grind)
  exact le_of_mul (a := (d : Rat) + μ) (by grind) (by grind)

/-- The boundary of `S` is the Dirichlet energy of its indicator. -/
theorem boundary_cast (S : VSet n) : (G.boundary S : Rat) = ip (ind S) (mv G.L (ind S)) := by
  unfold boundary; rw [count_cast]
  refine fsum_congr (fun u => ?_)
  unfold L; rw [lap_apply]
  unfold mv
  rw [← fsum_mul_left, ← fsum_mul_left]
  refine fsum_congr (fun v => ?_)
  unfold ind
  cases S u <;> cases hv : S v <;> simp [hv] <;> grind

theorem ctr_energy (S : VSet n) : ip (ctr S) (mv G.L (ctr S)) = (G.boundary S : Rat) := by
  have h2 : mv G.L (ctr S) = mv G.L (ind S) := by
    unfold ctr L; rw [mv_sub, lap_const]; funext i; simp only [vsub_apply, vzero_apply]; grind
  rw [h2]
  have h3 : ip one (mv G.L (ind S)) = 0 := by rw [ip_one]; exact conservation G.symm_A _
  unfold ctr
  rw [ip_sub_left, ip_smul_left, h3, boundary_cast]; grind

/-- Cut bound for every graph, regular or not: `λ |S| (1 - |S|/n) ≤ |∂S|`. -/
theorem cut_bound (hn : 0 < n) {a : Rat} (ha : FormLower G.L a) (S : VSet n) :
    a * ((card S : Rat) * (1 - (card S : Rat) / (n : Rat))) ≤ (G.boundary S : Rat) := by
  rw [← ctr_norm hn, ← ctr_energy]; exact ha _ (ctr_mean0 hn S)

/-- Easy half of the Cheeger inequality: `λ₂ / (2 d) ≤ |∂S| / (d |S|)`. -/
theorem cheeger_easy (hn : 0 < n) {d : Nat} (hd : 0 < d) {a : Rat} (h0 : 0 ≤ a)
    (ha : FormLower G.L a) {S : VSet n} (hS : 0 < card S) (hh : 2 * card S ≤ n) :
    a / (2 * (d : Rat)) ≤ (G.boundary S : Rat) / ((d : Rat) * (card S : Rat)) := by
  have h1 := G.cut_bound hn ha S
  have pn : (0 : Rat) < (n : Rat) := cast_pos hn
  have pd : (0 : Rat) < (d : Rat) := cast_pos hd
  have ps : (0 : Rat) < (card S : Rat) := cast_pos hS
  have hh2 : 2 * (card S : Rat) ≤ (n : Rat) := by
    have : ((2 * card S : Nat) : Rat) ≤ (n : Rat) := cast_le hh
    rwa [Rat.natCast_mul] at this
  have h3 : (card S : Rat) / (n : Rat) * (n : Rat) = (card S : Rat) := Rat.div_mul_cancel (by grind)
  have pds := Rat.mul_pos pd ps
  have e1 : a / (2 * (d : Rat)) * (2 * (d : Rat)) = a := Rat.div_mul_cancel (by grind)
  have e2 : (G.boundary S : Rat) / ((d : Rat) * (card S : Rat)) * ((d : Rat) * (card S : Rat))
      = (G.boundary S : Rat) := Rat.div_mul_cancel (by grind)
  generalize (card S : Rat) / (n : Rat) = r at *
  generalize a / (2 * (d : Rat)) = x at *
  generalize (G.boundary S : Rat) / ((d : Rat) * (card S : Rat)) = y at *
  have hr : 2 * r ≤ 1 := le_of_mul pn (by grind)
  have h4 := mul_le_left (Rat.mul_nonneg h0 (b := (card S : Rat)) (by grind)) hr
  have h5 : (d : Rat) * (card S : Rat) * x = a * (card S : Rat) / 2 := by rw [← e1]; grind
  exact le_of_mul pds (by rw [h5]; grind)

/-- A cut gives an upper bound for every valid gap `a`. -/
theorem gap_le_cut (hn : 0 < n) {a : Rat} (ha : FormLower G.L a) {S : VSet n}
    (h : 0 < (card S : Rat) * (1 - (card S : Rat) / (n : Rat))) :
    a ≤ (G.boundary S : Rat) / ((card S : Rat) * (1 - (card S : Rat) / (n : Rat))) := by
  have h1 := G.cut_bound hn ha S
  have e : (G.boundary S : Rat) / ((card S : Rat) * (1 - (card S : Rat) / (n : Rat)))
      * ((card S : Rat) * (1 - (card S : Rat) / (n : Rat))) = (G.boundary S : Rat) :=
    Rat.div_mul_cancel (by grind)
  exact le_of_mul h (by grind)

/-- Form bounds transfer between `A` and `L` on a regular graph. -/
theorem gap_of_upper {d : Nat} (h : G.Regular d) {b : Rat} (hb : FormUpper G.A b) :
    FormLower G.L ((d : Rat) - b) := fun x hx => by
  have := hb x hx; rw [G.L_form h]; grind

theorem lap_upper_of_lower {d : Nat} (h : G.Regular d) {a : Rat} (ha : FormLower G.A a) :
    FormUpper G.L ((d : Rat) - a) := fun x hx => by
  have := ha x hx; rw [G.L_form h]; grind

theorem upper_of_gap {d : Nat} (h : G.Regular d) {a : Rat} (ha : FormLower G.L a) :
    FormUpper G.A ((d : Rat) - a) := fun x hx => by
  have := ha x hx; rw [G.L_form h] at this; grind

theorem lower_of_lap_upper {d : Nat} (h : G.Regular d) {b : Rat} (hb : FormUpper G.L b) :
    FormLower G.A ((d : Rat) - b) := fun x hx => by
  have := hb x hx; rw [G.L_form h] at this; grind

/-- Unconditional bound `L ≤ 2 d` on a regular graph. -/
theorem lap_upper_two_deg {d : Nat} (h : G.Regular d) : FormUpper G.L (2 * (d : Rat)) :=
  fun x _ => energy_le G.symm_A G.A_nonneg (fun u => by rw [G.deg_eq h u]; exact Rat.le_refl) x

/-! ## Eigenvectors and exact constants -/

/-- An eigenvector orthogonal to the constants bounds every valid norm parameter. -/
theorem eigen_le_normBound {S : Mat n n} {q μ : Rat} (hq : NormBound S q) {v : Vec n}
    (hv : v ≠ 0) (hm : Mean0 v) (h : mv S v = μ * v) : μ * μ ≤ q := by
  have h1 := hq v hm
  rw [h, ip_smul_left, ip_smul_right] at h1
  exact le_of_mul (ip_self_pos hv) (by grind)

/-- An eigenvector orthogonal to the constants bounds every valid lower form constant. -/
theorem lower_le_eigen {S : Mat n n} {a μ : Rat} (ha : FormLower S a) {v : Vec n}
    (hv : v ≠ 0) (hm : Mean0 v) (h : mv S v = μ * v) : a ≤ μ := by
  have h1 := ha v hm
  rw [h, ip_smul_right] at h1
  exact le_of_mul (ip_self_pos hv) (by grind)

/-- Any test vector orthogonal to the constants bounds the gap by its Rayleigh quotient. -/
theorem lower_le_rayleigh {S : Mat n n} {a : Rat} (ha : FormLower S a) {v : Vec n}
    (hv : v ≠ 0) (hm : Mean0 v) : a ≤ ip v (mv S v) / ip v v := by
  have h1 := ha v hm
  have hp := ip_self_pos hv
  have e : ip v (mv S v) / ip v v * ip v v = ip v (mv S v) := Rat.div_mul_cancel (by grind)
  exact le_of_mul hp (by grind)

theorem le_of_sq_le {a t : Rat} (ht : 0 ≤ t) (h : a * a ≤ t * t) : a ≤ t := by
  rcases Rat.le_total (a := a) (b := t) with h1 | h1
  · exact h1
  · by_cases e : a = t
    · grind
    · have h2 := Rat.mul_pos (a := a - t) (b := a + t) (by grind) (by grind)
      grind

/-- A squared norm bound `q ≤ t²` gives two-sided form bounds `±t`. -/
theorem forms_of_normBound {S : Mat n n} {q t : Rat} (hq : NormBound S q) (ht : 0 ≤ t)
    (h : q ≤ t * t) : FormUpper S t ∧ FormLower S (-t) := by
  have key : ∀ x, Mean0 x →
      ip x (mv S x) * ip x (mv S x) ≤ (t * ip x x) * (t * ip x x) := fun x hx => by
    have hx0 := ip_self_nonneg x
    have h1 := cauchy_schwarz x (mv S x)
    have h2 := mul_le_left hx0 (hq x hx)
    have h3 := mul_le_left (Rat.mul_nonneg hx0 hx0) h
    grind
  constructor
  · intro x hx
    exact le_of_sq_le (Rat.mul_nonneg ht (ip_self_nonneg x)) (key x hx)
  · intro x hx
    have := le_of_sq_le (a := -ip x (mv S x)) (Rat.mul_nonneg ht (ip_self_nonneg x))
      (by have := key x hx; grind)
    grind

end Graph
end DiscreteHodgeExpanders
