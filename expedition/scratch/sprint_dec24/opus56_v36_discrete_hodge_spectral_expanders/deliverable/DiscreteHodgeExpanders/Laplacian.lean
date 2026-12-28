import DiscreteHodgeExpanders.Simplicial

/-!
# Weighted graph Laplacians

A network on `Fin n` is a symmetric matrix `W` of nonnegative conductances.
-/

namespace DiscreteHodgeExpanders

/-- Weighted degree. -/
def deg {n : Nat} (W : Mat n n) : Vec n := fun u => fsum (W u)

/-- Graph Laplacian of a weight matrix. -/
def lapM {n : Nat} (W : Mat n n) : Mat n n := fun u v => delta u v * deg W u - W u v

/-- Dirichlet energy. Each unordered edge contributes `W u v * (f u - f v)²` once. -/
def energy {n : Nat} (W : Mat n n) (f : Vec n) : Rat := ip f (mv (lapM W) f)

theorem lap_apply {n : Nat} (W : Mat n n) (f : Vec n) (u : Fin n) :
    mv (lapM W) f u = fsum (fun v => W u v * (f u - f v)) := by
  have h1 : mv (lapM W) f u = fsum (fun v => deg W u * (delta u v * f v) - W u v * f v) :=
    fsum_congr (fun v => by unfold lapM; grind)
  have h2 : fsum (fun v => W u v * (f u - f v)) = fsum (fun v => f u * W u v - W u v * f v) :=
    fsum_congr (fun v => by grind)
  rw [h1, h2, fsum_sub, fsum_mul_left, fsum_delta, fsum_sub, fsum_mul_left]
  unfold deg; grind

theorem symm_lapM {n : Nat} {W : Mat n n} (hs : Symm W) : Symm (lapM W) := fun u v => by
  unfold lapM
  by_cases h : u = v
  · subst h; rfl
  · rw [delta_ne h, delta_ne (Ne.symm h), hs u v]; grind

theorem lap_const {n : Nat} (W : Mat n n) (c : Rat) : mv (lapM W) (c * one) = 0 := by
  funext u; rw [lap_apply, fsum_congr (g := fun _ => 0), fsum_zero]; · rfl
  intro v; simp only [smul_apply, one]; grind

theorem lap_one {n : Nat} (W : Mat n n) : mv (lapM W) one = 0 := by
  funext u; rw [lap_apply, fsum_congr (g := fun _ => 0), fsum_zero]; · rfl
  intro v; simp only [one]; grind

/-- Conservation: the Laplacian of any potential has zero total. -/
theorem conservation {n : Nat} {W : Mat n n} (hs : Symm W) (f : Vec n) :
    fsum (mv (lapM W) f) = 0 := by
  rw [← ip_one, bf_comm (symm_lapM hs), lap_one, ip_zero_right]

/-- Bilinear energy identity. -/
theorem dirichlet_bilinear {n : Nat} {W : Mat n n} (hs : Symm W) (f g : Vec n) :
    2 * ip f (mv (lapM W) g)
      = fsum (fun u => fsum (fun v => W u v * ((f u - f v) * (g u - g v)))) := by
  have h1 : ip f (mv (lapM W) g) = fsum (fun u => fsum (fun v => W u v * (f u * (g u - g v)))) :=
    fsum_congr (fun u => by
      rw [lap_apply, ← fsum_mul_left]; exact fsum_congr (fun v => by grind))
  have h2 : ip f (mv (lapM W) g) = fsum (fun u => fsum (fun v => W u v * (f v * (g v - g u)))) := by
    rw [h1, fsum_swap]
    exact fsum_congr (fun u => fsum_congr (fun v => by rw [hs v u]))
  have h3 : 2 * ip f (mv (lapM W) g) = ip f (mv (lapM W) g) + ip f (mv (lapM W) g) := by grind
  rw [h3]
  conv => lhs; rw [h1]; arg 2; rw [← h1, h2]
  rw [← fsum_add]
  refine fsum_congr (fun u => ?_)
  rw [← fsum_add]; exact fsum_congr (fun v => by grind)

theorem energy_eq {n : Nat} {W : Mat n n} (hs : Symm W) (f : Vec n) :
    2 * energy W f
      = fsum (fun u => fsum (fun v => W u v * ((f u - f v) * (f u - f v)))) :=
  dirichlet_bilinear hs f f

theorem energy_nonneg {n : Nat} {W : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v) (f : Vec n) :
    0 ≤ energy W f := by
  have h := energy_eq hs f
  have := fsum_nonneg (f := fun u => fsum (fun v => W u v * ((f u - f v) * (f u - f v))))
    (fun u => fsum_nonneg (fun v => Rat.mul_nonneg (hw u v) (sq_nonneg _)))
  grind

theorem psd_lapM {n : Nat} {W : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v) : PSD (lapM W) :=
  energy_nonneg hs hw

/-- The Laplacian is bounded by twice the largest degree. -/
theorem energy_le {n : Nat} {W : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v) {D : Rat}
    (hD : ∀ u, deg W u ≤ D) (f : Vec n) : energy W f ≤ 2 * D * ip f f := by
  have h := energy_eq hs f
  have h1 : fsum (fun u => fsum (fun v => W u v * ((f u - f v) * (f u - f v))))
      ≤ fsum (fun u => fsum (fun v => 2 * (W u v * (f u * f u)) + 2 * (W u v * (f v * f v)))) := by
    refine fsum_le (fun u => fsum_le (fun v => ?_))
    have := Rat.mul_nonneg (hw u v) (sq_nonneg (f u + f v))
    grind
  have h2 : fsum (fun u => fsum (fun v => W u v * (f u * f u)))
      ≤ D * ip f f := by
    unfold ip; rw [← fsum_mul_left]
    refine fsum_le (fun u => ?_)
    rw [fsum_congr (g := fun v => f u * f u * W u v) (fun v => by grind), fsum_mul_left]
    have := mul_le_left (sq_nonneg (f u)) (hD u)
    unfold deg at this; grind
  have h3 : fsum (fun u => fsum (fun v => W u v * (f v * f v)))
      = fsum (fun u => fsum (fun v => W u v * (f u * f u))) := by
    rw [fsum_swap]
    exact fsum_congr (fun u => fsum_congr (fun v => by rw [hs v u]))
  have h4 : fsum (fun u => fsum (fun v => 2 * (W u v * (f u * f u)) + 2 * (W u v * (f v * f v))))
      = 4 * fsum (fun u => fsum (fun v => W u v * (f u * f u))) := by
    rw [fsum_congr (fun u => fsum_add _ _), fsum_add,
      fsum_congr (fun u => fsum_mul_left _ _), fsum_mul_left,
      fsum_congr (f := fun u => fsum (fun v => 2 * (W u v * (f v * f v))))
        (fun u => fsum_mul_left _ _), fsum_mul_left, h3]
    grind
  grind

/-! ## The Hodge Laplacian in degree 0 is the graph Laplacian -/

/-- Adjacency matrix of the 1-skeleton. -/
def Complex2.adj {n m p : Nat} (K : Complex2 n m p) : Mat n n := fun u v =>
  fsum (fun e => delta (K.src e) u * delta (K.tgt e) v + delta (K.src e) v * delta (K.tgt e) u)

theorem Complex2.symm_adj {n m p : Nat} (K : Complex2 n m p) : Symm K.adj :=
  fun u v => fsum_congr (fun e => by grind)

theorem delta_mul_eval {n : Nat} (a u : Fin n) (f : Vec n) : delta a u * f u = delta a u * f a := by
  by_cases h : a = u
  · rw [h]
  · rw [delta_ne h]; grind

/-- `d₀ᵀ d₀` equals the combinatorial Laplacian of the 1-skeleton. -/
theorem Complex2.L0_eq_lap {n m p : Nat} (K : Complex2 n m p) (f : Vec n) :
    mv K.cochain.L0 f = mv (lapM K.adj) f := by
  funext u
  rw [Cochain.L0_apply, Complex2.gradT_apply, ← fsum_sub, lap_apply]
  have hr : fsum (fun v => K.adj u v * (f u - f v))
      = fsum (fun e => delta (K.src e) u * (f u - f (K.tgt e))
          + delta (K.tgt e) u * (f u - f (K.src e))) := by
    have e1 : ∀ v, K.adj u v * (f u - f v) = fsum (fun e =>
        delta (K.src e) u * (delta (K.tgt e) v * (f u - f v))
          + delta (K.tgt e) u * (delta (K.src e) v * (f u - f v))) := by
      intro v
      rw [Rat.mul_comm]; unfold Complex2.adj; rw [← fsum_mul_left]
      exact fsum_congr (fun e => by grind)
    rw [fsum_congr e1, fsum_swap]
    refine fsum_congr (fun e => ?_)
    rw [fsum_add, fsum_mul_left, fsum_mul_left, fsum_delta (K.tgt e) (fun v => f u - f v),
      fsum_delta (K.src e) (fun v => f u - f v)]
  rw [hr]
  refine fsum_congr (fun e => ?_)
  have h0 : K.cochain.grad f e = f (K.tgt e) - f (K.src e) := K.d0_apply f e
  have h1 := delta_mul_eval (K.src e) u f
  have h2 := delta_mul_eval (K.tgt e) u f
  rw [h0]; grind

end DiscreteHodgeExpanders
