/-
  Brouwer's Laplacian conjecture, eigenvalue-free (Ky Fan frame) form, zero imports.

  K is any linearly ordered commutative ring (e.g. the real numbers).
  A k-frame on n vertices is X : vertex -> coordinate -> K whose k columns are orthonormal.
  energy = sum over edges uv of |X_u - X_v|^2 = sum_i x_i^T L x_i.
  By Ky Fan's maximum principle (classical, NOT formalized here) S_k(G) is the maximum of
  `energy` over real k-frames, so "for all frames, energy <= m + k(k+1)/2" is Brouwer at (G,k).
-/
set_option linter.unusedSectionVars false
namespace Brouwer
/-- Laplacian of K_3 join 3K_1 (vertices 0,1,2 dominating). -/
def Lex : List (List Int) :=
  [[5,-1,-1,-1,-1,-1],[-1,5,-1,-1,-1,-1],[-1,-1,5,-1,-1,-1],[-1,-1,-1,3,0,0],[-1,-1,-1,0,3,0],[-1,-1,-1,0,0,3]]
def ldot (x y : List Int) : Int := (List.zipWith (fun a b => a*b) x y).foldr (fun a b => a+b) 0
/-- Eigenvectors with eigenvalues 6,6,6,3,3,0. -/
def Eex : List (Int × List Int) :=
  [(6,[1,-1,0,0,0,0]),(6,[1,1,-2,0,0,0]),(6,[1,1,1,-1,-1,-1]),(3,[0,0,0,1,-1,0]),(3,[0,0,0,1,1,-2]),(0,[1,1,1,1,1,1])]
/-- Equality case at k = 3: a full orthogonal eigenbasis with S_3 = 18 = 12 + 6, m = 12. -/
theorem extremizer_K3_join_3K1 :
    Eex.map (fun p => Lex.map (fun r => ldot r p.2)) = Eex.map (fun p => p.2.map (fun t => p.1 * t))
    ∧ Eex.map (fun p => Eex.map (fun q => ldot p.2 q.2)) =
      [[2,0,0,0,0,0],[0,6,0,0,0,0],[0,0,6,0,0,0],[0,0,0,2,0,0],[0,0,0,0,6,0],[0,0,0,0,0,6]]
    ∧ (Eex.map (fun p => p.1)).take 3 = [6,6,6] ∧ (6+6+6 : Int) = 12 + 6 := ⟨rfl, rfl, rfl, rfl⟩
end Brouwer

open Lean.Grind
namespace Brouwer
section
variable {K : Type} [CommRing K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- Finite sum over 0..n-1. -/
def S (n : Nat) (f : Nat → K) : K := match n with
  | 0 => 0
  | n+1 => S n f + f n

theorem S_congr (n) (f g : Nat → K) (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]
theorem S_add (n) (f g : Nat → K) : S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih => simp only [S]; grind
theorem S_mul (n) (c : K) (f : Nat → K) : S n (fun i => c * f i) = c * S n f := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih => simp only [S]; grind
theorem S_zero (n) : S n (fun _ => (0:K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S]; grind
theorem S_le (n) (f g : Nat → K) (h : ∀ i, i < n → f i ≤ g i) : S n f ≤ S n g := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih =>
    have := ih (fun i hi => h i (by omega)); have := h n (by omega)
    simp only [S]; grind
theorem S_nonneg (n) (f : Nat → K) (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ S n f := by
  have := S_le n (fun _ => 0) f h
  rw [S_zero] at this; exact this
theorem S_comm (n m) (f : Nat → Nat → K) :
    S n (fun i => S m (fun j => f i j)) = S m (fun j => S n (fun i => f i j)) := by
  induction n with
  | zero => simp only [S]; rw [S_zero]
  | succ n ih => simp only [S]; rw [ih, ← S_add]
theorem S_split (a b) (f : Nat → K) : S (a+b) f = S a f + S b (fun i => f (a+i)) := by
  induction b with
  | zero => simp only [S, Nat.add_zero]; grind
  | succ b ih => rw [← Nat.add_assoc]; simp only [S]; rw [ih]; grind
theorem S_term (n) (f : Nat → K) (h : ∀ i, i < n → 0 ≤ f i) (a) (ha : a < n) : f a ≤ S n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h0 := S_nonneg n f (fun i hi => h i (by omega)); have h1 := h n (by omega)
    simp only [S]
    by_cases e : a = n
    · subst e; grind
    · have := ih (fun i hi => h i (by omega)) (by omega); grind
theorem S_two (n) (f : Nat → K) (h : ∀ i, i < n → 0 ≤ f i) (a b) (hab : b < a) (ha : a < n) :
    f a + f b ≤ S n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h1 := h n (by omega)
    simp only [S]
    by_cases e : a = n
    · subst e; have := S_term a f (fun i hi => h i (by omega)) b hab; grind
    · have := ih (fun i hi => h i (by omega)) (by omega); grind

theorem sq_nonneg' (a : K) : 0 ≤ a*a := by
  have := OrderedRing.mul_nonneg (R:=K) (a:=a) (b:=a)
  have := OrderedRing.mul_nonneg (R:=K) (a:=-a) (b:=-a)
  grind
theorem canc (q x : K) (hq : 0 < q) (h : 0 ≤ q*x) : 0 ≤ x := by
  have := OrderedRing.mul_pos (R:=K) (a:=q) (b:=-x)
  grind
theorem mnn (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b := OrderedRing.mul_nonneg ha hb

/-- Inner product of coordinate vectors of length k. -/
def dot (k : Nat) (x y : Nat → K) : K := S k (fun i => x i * y i)
/-- |x - y|^2 -/
def dist2 (k : Nat) (x y : Nat → K) : K := dot k (fun i => x i - y i) (fun i => x i - y i)

theorem dot_nonneg (k : Nat) (x : Nat → K) : 0 ≤ dot k x x := S_nonneg _ _ (fun _ _ => sq_nonneg' _)
theorem dot_comm (k : Nat) (x y : Nat → K) : dot k x y = dot k y x :=
  S_congr _ _ _ (fun i _ => by grind)
theorem dot_sub (k : Nat) (x y z : Nat → K) : dot k (fun i => x i - y i) z = dot k x z - dot k y z := by
  have h := S_mul k (-1) (fun i => y i * z i)
  have h2 := S_add k (fun i => x i * z i) (fun i => -1 * (y i * z i))
  have h3 : dot k (fun i => x i - y i) z = S k (fun i => x i * z i + -1 * (y i * z i)) :=
    S_congr _ _ _ (fun i _ => by grind)
  rw [h3, h2, h]; simp only [dot]; grind
theorem dist2_eq (k : Nat) (x y : Nat → K) : dist2 k x y = dot k x x + dot k y y - 2 * dot k x y := by
  unfold dist2
  rw [dot_sub, dot_comm k x, dot_comm k y, dot_sub, dot_sub, dot_comm k y x]; grind

def delta (i j : Nat) : K := if i = j then 1 else 0
theorem S_delta (k : Nat) (f : Nat → K) (i) (hi : i < k) : S k (fun j => f j * delta i j) = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [S]
    by_cases e : i = k
    · subst e
      have : S i (fun j => f j * delta i j) = S i (fun _ => (0:K)) :=
        S_congr _ _ _ (fun j hj => by have : i ≠ j := by omega
                                      simp only [delta, this, ite_false]; grind)
      rw [this, S_zero]; simp only [delta, ite_true]; grind
    · rw [ih (by omega)]; simp only [delta, e, ite_false]; grind

/-- The k columns of X are orthonormal in K^n. -/
def Frame (n k : Nat) (X : Nat → Nat → K) : Prop :=
  ∀ i j, i < k → j < k → S n (fun v => X v i * X v j) = delta i j

/-- k as an element of K. -/
def card (k : Nat) : K := S k (fun _ => 1)

/-- Trace identity: total row mass is k. -/
theorem frame_trace {n k : Nat} {X : Nat → Nat → K} (h : Frame n k X) :
    S n (fun v => dot k (X v) (X v)) = card k := by
  unfold dot; rw [S_comm]
  exact S_congr _ _ _ (fun i hi => by rw [h i i hi hi]; simp [delta])

/-- Parseval: sum_v (y . X_v)^2 = |y|^2. -/
theorem frame_parseval {n k : Nat} {X : Nat → Nat → K} (h : Frame n k X) (y : Nat → K) :
    S n (fun v => dot k y (X v) * dot k y (X v)) = dot k y y := by
  have e1 : ∀ v, dot k y (X v) * dot k y (X v)
      = S k (fun i => y i * (dot k y (X v) * X v i)) := by
    intro v
    conv => lhs; arg 2; unfold dot
    rw [← S_mul]
    exact S_congr _ _ _ (fun i _ => by grind)
  have e2 : ∀ i, i < k → S n (fun v => dot k y (X v) * X v i) = y i := by
    intro i hi
    have e3 : ∀ v, dot k y (X v) * X v i = S k (fun j => y j * (X v i * X v j)) := by
      intro v
      have : dot k y (X v) * X v i = X v i * dot k y (X v) := by grind
      rw [this]; unfold dot; rw [← S_mul]
      exact S_congr _ _ _ (fun i _ => by grind)
    rw [S_congr _ _ _ (fun v _ => e3 v), S_comm, ← S_delta k y i hi]
    refine S_congr _ _ _ (fun j hj => ?_)
    rw [S_mul, h i j hi hj]
  rw [S_congr _ _ _ (fun v _ => e1 v), S_comm]
  refine S_congr _ _ _ (fun i hi => ?_)
  rw [S_mul, e2 i hi]

/-- Bessel condition: Y is (the restriction to b rows of) a frame, i.e. 0 <= P_BB <= I. -/
def Sub (b k : Nat) (Y : Nat → Nat → K) : Prop :=
  ∀ y : Nat → K, S b (fun u => dot k y (Y u) * dot k y (Y u)) ≤ dot k y y

theorem row_le_one {n k : Nat} {X : Nat → Nat → K} (h : Sub n k X) (a) (ha : a < n) :
    dot k (X a) (X a) ≤ 1 := by
  have h1 := h (X a)
  have h2 := S_term n (fun u => dot k (X a) (X u) * dot k (X a) (X u)) (fun _ _ => sq_nonneg' _) a ha
  have h3 := dot_nonneg k (X a)
  try simp only at h2
  generalize dot k (X a) (X a) = p at *
  have := OrderedRing.mul_pos (R:=K) (a:=p) (b:=p-1)
  grind

/-- Every pair of rows is at squared distance at most 2. -/
theorem dist2_le_two {n k : Nat} {X : Nat → Nat → K} (h : Sub n k X) (a c) (hc : c < a) (ha : a < n) :
    dist2 k (X a) (X c) ≤ 2 := by
  have h1 := h (fun i => X a i - X c i)
  have h2 := S_two n (fun u => dot k (fun i => X a i - X c i) (X u) * dot k (fun i => X a i - X c i) (X u))
    (fun _ _ => sq_nonneg' _) a c hc ha
  have h3 := dot_nonneg k (fun i => X a i - X c i)
  have h4 : dist2 k (X a) (X c) = dot k (fun i => X a i - X c i) (X a) - dot k (fun i => X a i - X c i) (X c) := by
    unfold dist2; rw [dot_comm, dot_sub, dot_comm k (X a), dot_comm k (X c)]
  have h5 : dist2 k (X a) (X c) = dot k (fun i => X a i - X c i) (fun i => X a i - X c i) := rfl
  try simp only at h2
  rw [← h5] at h1 h3
  generalize dist2 k (X a) (X c) = N at *
  generalize dot k (fun i => X a i - X c i) (X a) = r at *
  generalize dot k (fun i => X a i - X c i) (X c) = t at *
  have h6 := sq_nonneg' (r + t)
  have h7 : N*N = (r-t)*(r-t) := by rw [h4]
  have := OrderedRing.mul_pos (R:=K) (a:=N) (b:=N-2)
  grind

/-- 0/1 edge indicator. -/
def ind (b : Bool) : K := if b then 1 else 0
theorem ind_cases (b : Bool) : (ind b : K) = 0 ∨ (ind b : K) = 1 := by cases b <;> simp [ind]
theorem ind_nonneg (b : Bool) : (0:K) ≤ ind b := by
  have := sq_nonneg' (ind b : K)
  rcases ind_cases (K:=K) b with h | h <;> rw [h] at * <;> grind

/-- Dirichlet energy sum_{uv in E} |X_u - X_v|^2 = sum_i x_i^T L x_i. -/
def energy (n k : Nat) (adj : Nat → Nat → Bool) (X : Nat → Nat → K) : K :=
  S n (fun v => S v (fun u => ind (adj v u) * dist2 k (X v) (X u)))
/-- Number of edges, in K. -/
def edges (n : Nat) (adj : Nat → Nat → Bool) : K := S n (fun v => S v (fun u => ind (adj v u)))

theorem energy_le_two {n k : Nat} {X : Nat → Nat → K} (adj) (h : ∀ a c, c < a → a < n → dist2 k (X a) (X c) ≤ 2) :
    energy n k adj X ≤ 2 * edges n adj := by
  unfold energy edges; rw [← S_mul]
  refine S_le _ _ _ (fun v hv => ?_)
  rw [← S_mul]
  refine S_le _ _ _ (fun u hu => ?_)
  have := h v u hu hv
  rcases ind_cases (K:=K) (adj v u) with e | e <;> rw [e] <;> grind

/-- THEOREM (small size). Brouwer holds at k whenever m <= k(k+1)/2. -/
theorem brouwer_few_edges {n k : Nat} {X : Nat → Nat → K} (adj) (h : Frame n k X)
    (hm : 2 * (edges n adj : K) ≤ card k * (card k + 1)) :
    2 * energy n k adj X ≤ 2 * edges n adj + card k * (card k + 1) := by
  have h0 : Sub n k X := fun y => by rw [frame_parseval h]; grind
  have := energy_le_two adj (fun a c h1 h2 => dist2_le_two h0 a c h1 h2)
  grind

/-- One hub star: d q is split as (d - lam) q + lam q, first part absorbs the cross terms. -/
theorem hub_star (b : Nat) (z : Nat → Bool) (w r : Nat → K) (p lam eps : K)
    (hw : ∀ u, u < b → 0 ≤ w u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 ≤ lam) (he : 0 ≤ eps)
    (hr : S b (fun u => r u * r u) ≤ p * (1 - p))
    (hc : 0 < S b (fun u => ind (z u)) - lam)
    (hce : lam ≤ (S b (fun u => ind (z u)) - lam) * eps) :
    S b (fun u => ind (z u) * (w u + p - 2 * r u))
      ≤ S b (fun u => ind (z u)) + S b w + (1 + eps) - lam * (1 - p) := by
  have e1 : S b (fun u => ind (z u) * (w u + p - 2 * r u))
      ≤ S b (fun u => w u + (p * ind (z u) + (-2) * (ind (z u) * r u))) := by
    refine S_le _ _ _ (fun u hu => ?_)
    have := hw u hu
    rcases ind_cases (K:=K) (z u) with e | e <;> rw [e] <;> grind
  rw [S_add, S_add, S_mul, S_mul] at e1
  have key : ∀ s t : K, 0 ≤ s*s * S b (fun u => ind (z u)) + (2*s*t) * S b (fun u => ind (z u) * r u)
      + t*t*(p*(1-p)) := by
    intro s t
    have k1 : 0 ≤ S b (fun u => s*s*ind (z u) + ((2*s*t)*(ind (z u) * r u) + t*t*(r u * r u))) := by
      refine S_nonneg _ _ (fun u _ => ?_)
      have a1 := sq_nonneg' (s + t * r u)
      have a2 := sq_nonneg' (t * r u)
      rcases ind_cases (K:=K) (z u) with e | e <;> rw [e] <;> grind
    rw [S_add, S_add, S_mul, S_mul, S_mul] at k1
    have := mnn (t*t) (p*(1-p) - S b (fun u => r u * r u)) (sq_nonneg' t) (by grind)
    grind
  generalize S b (fun u => (ind (z u) : K)) = d at *
  generalize S b (fun u => ind (z u) * r u) = R at *
  generalize S b w = W at *
  suffices hh : 0 ≤ (d - lam) * (1-p) + 2*R + (1+eps)*p by
    have := mnn eps (1-p) he (by grind)
    grind
  have hd : 0 < d := by grind
  by_cases hq : 0 < 1 - p
  · have k1 := key ((d-lam)*(1-p)) d
    have k2 : 0 ≤ d * ((1-p) * ((d-lam)*((d-lam)*(1-p)) + 2*(d-lam)*R + d*p)) := by grind
    have k3 := canc _ _ hq (canc _ _ hd k2)
    have k4 := mnn ((d-lam)*eps - lam) p (by grind) hp0
    exact canc (d-lam) _ hc (by grind)
  · have hp : p = 1 := by grind
    subst hp
    have k1 := key (-R) d
    have k2 : 0 ≤ d * (-(R*R)) := by grind
    have k3 := canc _ _ hd k2
    have k4 : R = 0 := by
      have a1 := OrderedRing.mul_pos (R:=K) (a:=R) (b:=R)
      have a2 := OrderedRing.mul_pos (R:=K) (a:=-R) (b:=-R)
      grind
    grind

theorem S_const (n : Nat) (c : K) : S n (fun _ => c) = card n * c := by
  have := S_mul n c (fun _ => (1:K))
  have h2 : S n (fun _ => c) = S n (fun _ => c * 1) := S_congr _ _ _ (fun _ _ => by grind)
  rw [h2, this]; unfold card; grind
theorem card_nonneg (n : Nat) : (0:K) ≤ card n := S_nonneg _ _ (fun _ _ => by have := sq_nonneg' (1:K); grind)

/-- Fractional Ky Fan certificate for a graph on b vertices: energy <= Lam * trace + R0 on every
Bessel system.  (Over the reals the best R0 is tr (L - Lam)_+, and S_j <= j Lam + R0,
with equality when mu_{j+1} <= Lam <= mu_j.) -/
def Cert (b k : Nat) (adj : Nat → Nat → Bool) (Lam R0 : K) : Prop :=
  ∀ Y : Nat → Nat → K, Sub b k Y → energy b k adj Y ≤ Lam * S b (fun u => dot k (Y u) (Y u)) + R0

/-- The graph induced on vertices h, h+1, ... -/
def tail (h : Nat) (adj : Nat → Nat → Bool) : Nat → Nat → Bool := fun v u => adj (h+v) (h+u)
/-- Edges between hubs {0..h-1} and the rest {h..h+b-1}. -/
def cross (h b : Nat) (adj : Nat → Nat → Bool) : K := S h (fun a => S b (fun u => ind (adj (h+u) a)))

theorem edges_split (h b : Nat) (adj) :
    (edges (h+b) adj : K) = edges h adj + cross h b adj + edges b (tail h adj) := by
  unfold edges cross tail; rw [S_split]
  have : S b (fun i => S (h+i) (fun u => ind (adj (h+i) u)))
     = S b (fun i => S h (fun a => (ind (adj (h+i) a) : K)) + S i (fun u => ind (adj (h+i) (h+u)))) :=
    S_congr _ _ _ (fun i _ => S_split _ _ _)
  rw [this, S_add, S_comm b h]; grind

/-- MASTER HUB-PEELING THEOREM.  A = {0..h-1} hubs, B the other b vertices, any graph, any k.
If each hub has d_a neighbours in B with lam <= (d_a - lam) eps, lam = h + Lam, then
energy <= m + e(A) - e(B) + (h + Lam)(k - h) + R0 + h(1 + eps). -/
theorem hub_peeling {h b k : Nat} {X : Nat → Nat → K} (adj) (Lam R0 eps : K)
    (hX : Frame (h+b) k X) (hL : 0 ≤ Lam) (he : 0 ≤ eps) (hB : Cert b k (tail h adj) Lam R0)
    (hd : ∀ a, a < h → 0 < S b (fun u => ind (adj (h+u) a)) - (card h + Lam) ∧
      card h + Lam ≤ (S b (fun u => ind (adj (h+u) a)) - (card h + Lam)) * eps) :
    energy (h+b) k adj X ≤ edges (h+b) adj + edges h adj - edges b (tail h adj)
      + (card h + Lam) * (card k - card h) + R0 + card h * (1 + eps) := by
  have hS : Sub (h+b) k X := fun y => by rw [frame_parseval hX]; grind
  have hSB : Sub b k (fun u => X (h+u)) := by
    intro y
    have h1 := hS y
    rw [S_split] at h1
    have h2 := S_nonneg h (fun u => dot k y (X u) * dot k y (X u)) (fun _ _ => sq_nonneg' _)
    grind
  have tr := frame_trace hX
  rw [S_split] at tr
  have cB := hB _ hSB
  have cA : energy h k adj X ≤ 2 * edges h adj :=
    energy_le_two adj (fun a c h1 h2 => dist2_le_two hS a c h1 (by omega))
  have sp : energy (h+b) k adj X = energy h k adj X
      + S h (fun a => S b (fun u => ind (adj (h+u) a) * dist2 k (X (h+u)) (X a)))
      + energy b k (tail h adj) (fun u => X (h+u)) := by
    unfold energy tail; rw [S_split]
    have : S b (fun i => S (h+i) (fun u => ind (adj (h+i) u) * dist2 k (X (h+i)) (X u)))
      = S b (fun i => S h (fun u => ind (adj (h+i) u) * dist2 k (X (h+i)) (X u))
          + S i (fun u => ind (adj (h+i) (h+u)) * dist2 k (X (h+i)) (X (h+u)))) :=
      S_congr _ _ _ (fun i _ => S_split _ _ _)
    rw [this, S_add, S_comm b h]; grind
  have cC : S h (fun a => S b (fun u => ind (adj (h+u) a) * dist2 k (X (h+u)) (X a)))
      ≤ S h (fun a => S b (fun u => ind (adj (h+u) a)) + ((S b (fun u => dot k (X (h+u)) (X (h+u)))
          + (1 + eps) - (card h + Lam)) + (card h + Lam) * dot k (X a) (X a))) := by
    refine S_le _ _ _ (fun a ha => ?_)
    have hp0 := dot_nonneg k (X a)
    have hp1 := row_le_one hS a (by omega)
    have hr : S b (fun u => dot k (X a) (X (h+u)) * dot k (X a) (X (h+u)))
        ≤ dot k (X a) (X a) * (1 - dot k (X a) (X a)) := by
      have h1 := hS (X a)
      rw [S_split] at h1
      have h2 := S_term h (fun u => dot k (X a) (X u) * dot k (X a) (X u)) (fun _ _ => sq_nonneg' _) a ha
      grind
    have hs := hub_star b (fun u => adj (h+u) a) (fun u => dot k (X (h+u)) (X (h+u)))
      (fun u => dot k (X a) (X (h+u))) (dot k (X a) (X a)) (card h + Lam) eps
      (fun _ _ => dot_nonneg _ _) hp0 hp1 (by have := card_nonneg (K:=K) h; grind) he hr (hd a ha).1 (hd a ha).2
    have e : S b (fun u => ind (adj (h+u) a) * dist2 k (X (h+u)) (X a))
        = S b (fun u => ind (adj (h+u) a) * (dot k (X (h+u)) (X (h+u)) + dot k (X a) (X a)
            - 2 * dot k (X a) (X (h+u)))) :=
      S_congr _ _ _ (fun u _ => by rw [dist2_eq, dot_comm k (X (h+u)) (X a)])
    rw [e]; grind
  rw [S_add, S_add, S_mul, S_const] at cC
  rw [sp, edges_split]
  unfold cross
  generalize S h (fun a => dot k (X a) (X a)) = T at *
  generalize S b (fun u => dot k (X (h+u)) (X (h+u))) = W at *
  have hW : W = card k - T := by grind
  subst hW
  grind

/-- Number of non-adjacent pairs among 0..h-1. -/
def nonedges (h : Nat) (adj : Nat → Nat → Bool) : K := S h (fun v => S v (fun u => 1 - ind (adj v u)))
theorem pairs (h : Nat) (adj) : 2 * (edges h adj + nonedges h adj) = (card h * (card h - 1) : K) := by
  unfold edges nonedges; rw [← S_add]
  have : S h (fun v => S v (fun u => (ind (adj v u) : K)) + S v (fun u => 1 - ind (adj v u))) = S h (fun v => card v) := by
    refine S_congr _ _ _ (fun v _ => ?_)
    rw [← S_add]; exact S_congr _ _ _ (fun u _ => by grind)
  rw [this]; clear this
  induction h with
  | zero => simp only [S, card]; grind
  | succ h ih =>
    have e : (card (h+1) : K) = card h + 1 := rfl
    simp only [S]; rw [e]; grind

/-- HUB RECURSION.  If G[B] satisfies the Brouwer bound at level k-h with slack
(k-h)Lam + R0 + h eps <= e(B) + (k-h)(k-h+1)/2 + nonedges(A), then G satisfies Brouwer at level k. -/
theorem hub_recursion {h b k : Nat} {X : Nat → Nat → K} (adj) (Lam R0 eps : K)
    (hX : Frame (h+b) k X) (hL : 0 ≤ Lam) (he : 0 ≤ eps) (hB : Cert b k (tail h adj) Lam R0)
    (hd : ∀ a, a < h → 0 < S b (fun u => ind (adj (h+u) a)) - (card h + Lam) ∧
      card h + Lam ≤ (S b (fun u => ind (adj (h+u) a)) - (card h + Lam)) * eps)
    (slack : 2 * ((card k - card h) * Lam + R0 + card h * eps) ≤ 2 * edges b (tail h adj)
      + (card k - card h) * (card k - card h + 1) + 2 * nonedges h adj) :
    2 * energy (h+b) k adj X ≤ 2 * edges (h+b) adj + card k * (card k + 1) := by
  have h1 := hub_peeling adj Lam R0 eps hX hL he hB hd
  have h2 := pairs (K:=K) h adj
  grind

/-- k = 3, one hub v = 0: Brouwer at k = 3 for G from strict k = 2 information on G - v. -/
theorem brouwer_three_one_hub {b : Nat} {X : Nat → Nat → K} (adj) (Lam R0 eps : K)
    (hX : Frame (1+b) 3 X) (hL : 0 ≤ Lam) (he : 0 ≤ eps) (hB : Cert b 3 (tail 1 adj) Lam R0)
    (hd0 : 0 < S b (fun u => ind (adj (1+u) 0)) - (1 + Lam))
    (hd : 1 + Lam ≤ (S b (fun u => ind (adj (1+u) 0)) - (1 + Lam)) * eps)
    (slack : 2 * Lam + R0 + eps ≤ edges b (tail 1 adj) + 3) :
    energy (1+b) 3 adj X ≤ edges (1+b) adj + 6 := by
  have c1 : (card 1 : K) = 1 := by simp only [card, S]; grind
  have c3 : (card 3 : K) = 3 := by simp only [card, S]; grind
  have h1 := hub_peeling adj Lam R0 eps hX hL he hB (fun a ha => by
    have : a = 0 := by omega
    subst this; rw [c1]; exact ⟨hd0, hd⟩)
  have h2 : (edges 1 adj : K) = 0 := by simp only [edges, S]; grind
  rw [c1, c3, h2] at h1
  grind

theorem triangle_swap (n : Nat) (F : Nat → Nat → K) :
    S n (fun v => S v (fun u => F v u + F u v)) + S n (fun v => F v v) = S n (fun v => S n (fun u => F v u)) := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih =>
    simp only [S]; rw [S_add n (fun u => F n u), S_add n (fun v => S n (fun u => F v u))]; grind

/-- Max degree certificate: Lam = 2 Delta, R0 = 0. -/
theorem cert_maxdeg (b k : Nat) (adj) (D : K) (sym : ∀ u v, adj u v = adj v u)
    (hD : ∀ v, v < b → S b (fun u => ind (adj v u)) ≤ D) : Cert b k adj (2*D) 0 := by
  intro Y _
  have h1 : energy b k adj Y ≤ S b (fun v => S v (fun u =>
      ind (adj v u) * (2 * dot k (Y v) (Y v)) + ind (adj u v) * (2 * dot k (Y u) (Y u)))) := by
    refine S_le _ _ _ (fun v _ => S_le _ _ _ (fun u _ => ?_))
    rw [sym u v, dist2_eq]
    have h2 := S_nonneg k (fun i => (Y v i + Y u i) * (Y v i + Y u i)) (fun _ _ => sq_nonneg' _)
    have h3 : S k (fun i => (Y v i + Y u i) * (Y v i + Y u i))
      = dot k (Y v) (Y v) + (dot k (Y u) (Y u) + 2 * dot k (Y v) (Y u)) := by
      unfold dot; rw [← S_mul, ← S_add, ← S_add]; exact S_congr _ _ _ (fun i _ => by grind)
    rw [h3] at h2
    rcases ind_cases (K:=K) (adj v u) with e | e <;> rw [e] <;> grind
  have h2 := triangle_swap b (fun v u => ind (adj v u) * (2 * dot k (Y v) (Y v)))
  have h3 := S_nonneg b (fun v => ind (adj v v) * (2 * dot k (Y v) (Y v))) (fun v _ =>
    mnn _ _ (ind_nonneg _) (by have := dot_nonneg k (Y v); grind))
  have h4 : S b (fun v => S b (fun u => ind (adj v u) * (2 * dot k (Y v) (Y v))))
      ≤ S b (fun v => (2*D) * dot k (Y v) (Y v)) := by
    refine S_le _ _ _ (fun v hv => ?_)
    have e : S b (fun u => ind (adj v u) * (2 * dot k (Y v) (Y v))) = (2 * dot k (Y v) (Y v)) * S b (fun u => ind (adj v u)) := by
      rw [← S_mul]; exact S_congr _ _ _ (fun i _ => by grind)
    rw [e]
    have := mnn (dot k (Y v) (Y v)) (D - S b (fun u => ind (adj v u))) (dot_nonneg _ _) (by have := hD v hv; grind)
    grind
  rw [S_mul] at h4
  try simp only at h2
  grind

/-- Edge removal: a matching of size at least 2k (here: any edge set F with energy <= |F|)
can be deleted, so it never occurs in an edge-minimal counterexample. -/
theorem removable {n k : Nat} {X : Nat → Nat → K} (adj F H : Nat → Nat → Bool)
    (hs : ∀ u v, (ind (adj u v) : K) = ind (F u v) + ind (H u v))
    (c : K) (hF : energy n k F X ≤ edges n F) (hH : energy n k H X ≤ edges n H + c) :
    energy n k adj X ≤ edges n adj + c := by
  have e1 : energy n k adj X = energy n k F X + energy n k H X := by
    unfold energy; rw [← S_add]; refine S_congr _ _ _ (fun v _ => ?_)
    rw [← S_add]; exact S_congr _ _ _ (fun u _ => by rw [hs]; grind)
  have e2 : (edges n adj : K) = edges n F + edges n H := by
    unfold edges; rw [← S_add]; refine S_congr _ _ _ (fun v _ => ?_)
    rw [← S_add]; exact S_congr _ _ _ (fun u _ => by rw [hs])
  rw [e1, e2]; grind

/-- A matching F (max degree 1) with at least 2k edges satisfies energy <= |F|. -/
theorem matching_energy {n k : Nat} {X : Nat → Nat → K} (F) (hX : Frame n k X) (sym : ∀ u v, F u v = F v u)
    (h1 : ∀ v, v < n → S n (fun u => (ind (F v u) : K)) ≤ 1) (h2 : 2 * card k ≤ (edges n F : K)) :
    energy n k F X ≤ edges n F := by
  have hS : Sub n k X := fun y => by rw [frame_parseval hX]; grind
  have := cert_maxdeg n k F 1 sym h1 X hS
  rw [frame_trace hX] at this; grind

/-- Complement duality in frame form: energy(G) + energy(G^c) = n k - |sum_v X_v|^2. -/
theorem all_pairs (n k : Nat) (X : Nat → Nat → K) :
    S n (fun v => S v (fun u => dist2 k (X v) (X u)))
      = card n * S n (fun v => dot k (X v) (X v)) - S n (fun v => S n (fun u => dot k (X v) (X u))) := by
  have h := triangle_swap n (fun v u => dot k (X v) (X v) - dot k (X v) (X u))
  have e : S n (fun v => S v (fun u => dist2 k (X v) (X u))) = S n (fun v => S v (fun u =>
      (dot k (X v) (X v) - dot k (X v) (X u)) + (dot k (X u) (X u) - dot k (X u) (X v)))) :=
    S_congr _ _ _ (fun v _ => S_congr _ _ _ (fun u _ => by rw [dist2_eq, dot_comm k (X u) (X v)]; grind))
  have e2 : S n (fun v => dot k (X v) (X v) - dot k (X v) (X v)) = 0 := by
    rw [← S_zero n]; exact S_congr _ _ _ (fun _ _ => by grind)
  have e3 : S n (fun v => S n (fun u => dot k (X v) (X v) - dot k (X v) (X u)))
      = S n (fun v => card n * dot k (X v) (X v) + (-1) * S n (fun u => dot k (X v) (X u))) :=
    S_congr _ _ _ (fun v _ => by
      rw [← S_mul, ← S_const, ← S_add]; exact S_congr _ _ _ (fun _ _ => by grind))
  rw [S_add, S_mul, S_mul] at e3
  try simp only at h
  rw [e]; grind
theorem complement_duality {n k : Nat} {X : Nat → Nat → K} (adj) (hX : Frame n k X) :
    energy n k adj X + energy n k (fun u v => !adj u v) X
      = card n * card k - S n (fun v => S n (fun u => dot k (X v) (X u))) := by
  rw [← frame_trace hX, ← all_pairs]
  unfold energy; rw [← S_add]; refine S_congr _ _ _ (fun v _ => ?_)
  rw [← S_add]; refine S_congr _ _ _ (fun u _ => ?_)
  have i : (ind (adj v u) : K) + ind (!adj v u) = 1 := by cases adj v u <;> simp only [ind, Bool.not_true, Bool.not_false] <;> grind
  grind

/-- Cauchy-Schwarz: (sum_{i<k} f)^2 <= k sum f^2. -/
theorem cauchy (k : Nat) (f : Nat → K) : S k f * S k f ≤ card k * S k (fun i => f i * f i) := by
  have h := triangle_swap k (fun v u => f v * f v - f v * f u)
  have h0 : 0 ≤ S k (fun v => S v (fun u => (f v * f v - f v * f u) + (f u * f u - f u * f v))) :=
    S_nonneg _ _ (fun v _ => S_nonneg _ _ (fun u _ => by have := sq_nonneg' (f v - f u); grind))
  have e2 : S k (fun v => f v * f v - f v * f v) = 0 := by
    rw [← S_zero k]; exact S_congr _ _ _ (fun _ _ => by grind)
  have e3 : S k (fun v => S k (fun u => f v * f v - f v * f u))
      = S k (fun v => card k * (f v * f v) + (- S k f) * f v) :=
    S_congr _ _ _ (fun v _ => by
      have a : S k (fun u => f v * f v - f v * f u) = S k (fun u => f v * f v + (-(f v)) * f u) :=
        S_congr _ _ _ (fun _ _ => by grind)
      rw [a, S_add, S_const, S_mul]; grind)
  rw [S_add, S_mul, S_mul] at e3
  try simp only at h
  grind

/-- Exact Zagreb inequality: spectrum mu_0..mu_{k+r-1} (r = n-1-k), trace T = 2m, second moment
M = M_1 + 2m:  r S_k^2 + k (T - S_k)^2 <= k r M. -/
theorem zagreb_quadratic (k r : Nat) (mu : Nat → K) (T M : K) (hT : S (k+r) mu = T)
    (hM : S (k+r) (fun i => mu i * mu i) = M) :
    card r * (S k mu * S k mu) + card k * ((T - S k mu) * (T - S k mu)) ≤ card k * card r * M := by
  rw [S_split] at hT hM
  have h1 := cauchy k mu
  have h2 := cauchy r (fun i => mu (k+i))
  have h3 := mnn _ _ (card_nonneg (K:=K) r) (by grind : 0 ≤ card k * S k (fun i => mu i * mu i) - S k mu * S k mu)
  have h4 := mnn _ _ (card_nonneg (K:=K) k) (by grind : 0 ≤ card r * S r (fun i => mu (k+i) * mu (k+i)) - S r (fun i => mu (k+i)) * S r (fun i => mu (k+i)))
  have h5 : T - S k mu = S r (fun i => mu (k+i)) := by grind
  rw [h5, ← hM]; grind
/-- Zagreb sufficient condition: if k T <= (k+r) B and k r M <= r B^2 + k (T-B)^2 then S_k <= B.
Brouwer is the case B = m + k(k+1)/2, T = 2m, M = M_1 + 2m. -/
theorem zagreb_criterion (k r : Nat) (mu : Nat → K) (T M B : K) (hT : S (k+r) mu = T)
    (hM : S (k+r) (fun i => mu i * mu i) = M) (hB : card k * T ≤ (card k + card r) * B)
    (hZ : card k * card r * M ≤ card r * (B*B) + card k * ((T-B)*(T-B))) (hpos : 0 < (card k + card r : K)) :
    S k mu ≤ B := by
  have h := zagreb_quadratic k r mu T M hT hM
  generalize S k mu = s at *
  -- (s - B) * ((k+r)(s+B) - 2kT) <= 0
  by_cases hs : s ≤ B
  · exact hs
  · have a1 : 0 < s - B := by grind
    have a2 := OrderedRing.mul_pos (R:=K) hpos a1
    have a3 := OrderedRing.mul_pos (R:=K) a1 (b := (card k + card r)*(s - B) + 2*((card k + card r)*B - card k*T)) (by grind)
    grind
end

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem inv_facts (h : Nat) (hh : 0 < h) : ∃ e : K, 0 ≤ e ∧ card h * e = 1 := by
  have c : (0:K) < card h := by
    cases h with
    | zero => omega
    | succ h => have := card_nonneg (K:=K) h; have e : (card (h+1) : K) = card h + 1 := rfl
                have := sq_nonneg' (1:K); have : (0:K) ≠ 1 := Field.zero_ne_one; grind
  refine ⟨(card h)⁻¹, ?_, Field.mul_inv_cancel (by grind)⟩
  have := Field.mul_inv_cancel (a := (card h : K)) (by grind)
  exact canc (card h) _ c (by have := sq_nonneg' (1:K); grind)

/-- THEOREM (k hubs, arbitrary bounded-degree remainder; all n, all k >= 1).
Let A be k vertices, D a degree bound for G - A, each a in A having at least
(k+1)(k+2D) neighbours outside A.  Unless G is the split graph with A a clique and G - A
edgeless (nonedges(A) + e(G-A) = 0), Brouwer's bound holds at k. -/
theorem brouwer_k_hubs {b k : Nat} {X : Nat → Nat → K} (adj) (D : K) (hk : 0 < k)
    (hX : Frame (k+b) k X) (sym : ∀ u v, adj u v = adj v u) (hD0 : 0 ≤ D)
    (hD : ∀ v, v < b → S b (fun u => ind (tail k adj v u)) ≤ D)
    (hdeg : ∀ a, a < k → (card k + 1) * (card k + 2*D) ≤ S b (fun u => ind (adj (k+u) a)))
    (hne : (1:K) ≤ nonedges k adj + edges b (tail k adj)) :
    2 * energy (k+b) k adj X ≤ 2 * edges (k+b) adj + card k * (card k + 1) := by
  obtain ⟨e, he, hee⟩ := inv_facts (K:=K) k hk
  have cp : (0:K) < card k := by
    have := card_nonneg (K:=K) k; have : (0:K) ≠ 1 := Field.zero_ne_one
    by_cases z : card k = (0:K)
    · rw [z] at hee; grind
    · grind
  refine hub_recursion adj (2*D) 0 e hX (by grind) he
    (cert_maxdeg b k _ D (fun u v => sym _ _) hD) (fun a ha => ?_) (by grind)
  have h1 := hdeg a ha
  have h2 := OrderedRing.mul_pos (R:=K) cp (b := card k + 2*D) (by grind)
  refine ⟨by grind, ?_⟩
  have h3 := mnn _ e (by grind : (0:K) ≤ S b (fun u => ind (adj (k+u) a)) - (card k + 2*D) - card k * (card k + 2*D)) he
  have h4 : card k * (card k + 2*D) * e = card k + 2*D := by grind
  grind

/-- THEOREM (high-degree vertex cover; all n, all k).  If the h >= 1 vertices of A cover all edges
and each has at least h^2 + h neighbours outside A, then Brouwer holds at every k with
(k-h)(k-h+1)/2 + nonedges(A) >= 1, i.e. always except A a clique and k = h or k = h-1. -/
theorem brouwer_high_degree_cover {h b k : Nat} {X : Nat → Nat → K} (adj) (hh : 0 < h)
    (hX : Frame (h+b) k X) (hcov : ∀ u v, tail h adj u v = false)
    (hdeg : ∀ a, a < h → card h * card h + card h ≤ S b (fun u => (ind (adj (h+u) a) : K)))
    (hne : 2 ≤ (card k - card h) * (card k - card h + 1) + 2 * (nonedges h adj : K)) :
    2 * energy (h+b) k adj X ≤ 2 * edges (h+b) adj + card k * (card k + 1) := by
  obtain ⟨e, he, hee⟩ := inv_facts (K:=K) h hh
  have cp : (0:K) < card h := by
    have := card_nonneg (K:=K) h; have : (0:K) ≠ 1 := Field.zero_ne_one
    by_cases z : card h = (0:K)
    · rw [z] at hee; grind
    · grind
  have e0 : (edges b (tail h adj) : K) = 0 := by
    unfold edges; rw [← S_zero b]; refine S_congr _ _ _ (fun v _ => ?_)
    rw [← S_zero v]; exact S_congr _ _ _ (fun u _ => by rw [hcov]; simp [ind])
  have cert : Cert b k (tail h adj) (0:K) 0 := by
    intro Y _
    have : energy b k (tail h adj) Y = 0 := by
      unfold energy; rw [← S_zero b]; refine S_congr _ _ _ (fun v _ => ?_)
      rw [← S_zero v]; exact S_congr _ _ _ (fun u _ => by rw [hcov]; simp [ind]; grind)
    rw [this]; grind
  refine hub_recursion adj 0 0 e hX (by grind) he cert (fun a ha => ?_) (by rw [e0]; grind)
  have h1 := hdeg a ha
  have h2 := OrderedRing.mul_pos (R:=K) cp cp
  refine ⟨by grind, ?_⟩
  have h3 := mnn _ e (by grind : (0:K) ≤ S b (fun u => ind (adj (h+u) a)) - (card h + 0) - card h * card h) he
  have h4 : card h * card h * e = card h := by grind
  grind
end

/-- Instantiation check: the rationals satisfy every typeclass used. -/
example {b k : Nat} {X : Nat → Nat → Rat} (adj) (D : Rat) (hk : 0 < k) (hX : Frame (k+b) k X)
    (sym : ∀ u v, adj u v = adj v u) (hD0 : 0 ≤ D)
    (hD : ∀ v, v < b → S b (fun u => ind (tail k adj v u)) ≤ D)
    (hdeg : ∀ a, a < k → ((card k : Rat) + 1) * (card k + 2*D) ≤ S b (fun u => ind (adj (k+u) a)))
    (hne : (1:Rat) ≤ nonedges k adj + edges b (tail k adj)) :
    2 * energy (k+b) k adj X ≤ 2 * edges (k+b) adj + card k * (card k + 1) :=
  brouwer_k_hubs adj D hk hX sym hD0 hD hdeg hne

end Brouwer

/-- info: 'Brouwer.frame_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.frame_trace

/-- info: 'Brouwer.frame_parseval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.frame_parseval

/-- info: 'Brouwer.row_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.row_le_one

/-- info: 'Brouwer.dist2_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.dist2_le_two

/-- info: 'Brouwer.brouwer_few_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.brouwer_few_edges

/-- info: 'Brouwer.hub_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.hub_star

/-- info: 'Brouwer.hub_peeling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.hub_peeling

/-- info: 'Brouwer.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.pairs

/-- info: 'Brouwer.hub_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.hub_recursion

/-- info: 'Brouwer.brouwer_three_one_hub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.brouwer_three_one_hub

/-- info: 'Brouwer.cert_maxdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.cert_maxdeg

/-- info: 'Brouwer.removable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.removable

/-- info: 'Brouwer.matching_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.matching_energy

/-- info: 'Brouwer.complement_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.complement_duality

/-- info: 'Brouwer.cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.cauchy

/-- info: 'Brouwer.zagreb_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.zagreb_quadratic

/-- info: 'Brouwer.zagreb_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.zagreb_criterion

/-- info: 'Brouwer.brouwer_k_hubs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.brouwer_k_hubs

/-- info: 'Brouwer.brouwer_high_degree_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Brouwer.brouwer_high_degree_cover

/-- info: 'Brouwer.extremizer_K3_join_3K1' does not depend on any axioms -/
#guard_msgs in #print axioms Brouwer.extremizer_K3_join_3K1
