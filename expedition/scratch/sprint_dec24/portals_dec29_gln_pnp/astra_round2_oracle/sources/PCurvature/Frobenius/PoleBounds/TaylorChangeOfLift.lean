import PCurvature.Frobenius.PoleBounds.LocalExpansions

noncomputable section
namespace PCurvatureTheory.Frob.Local
open Polynomial Matrix Finset
open scoped PowerSeries LaurentSeries Nat
variable {O A ι κ : Type} [CommRing O] [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b p : ℕ}

section
variable (δ : Diff O A) (M : Matrix ι ι A) (σ : A →+* A) (γ : ℕ → A) (N : ℕ)

def tay (W : Matrix ι ι A) : Matrix ι ι A := ∑ j ∈ range N, γ j • σ.mapMatrix ((nabla δ.d 0 M)^[j] W)

theorem tay_add (V W : Matrix ι ι A) : tay δ M σ γ N (V + W) = tay δ M σ γ N V + tay δ M σ γ N W := by
  simp only [tay, iterate_map_add, map_add, smul_add, sum_add_distrib]

theorem tay_const {V : Matrix ι ι A} (h : V.map δ.d = 0) (W) : tay δ M σ γ N (V * W) = σ.mapMatrix V * tay δ M σ γ N W := by
  have : Function.Commute (nabla δ.d 0 M) (V * ·) := fun W => by simp [δ.nabla_mul, nabla_apply _ 0 0, h]
  simp only [tay, fun j => this.iterate_left j W, map_mul, Finset.mul_sum, Matrix.mul_smul]

variable {γ} {h : A}

theorem tay_X (hγ : ∀ j : ℕ, (j + 1) * γ (j + 1) = h * γ j) (W) : tay δ M σ γ N (δ.φ X • W) =
    (σ (δ.φ X) + h) • tay δ M σ γ N W - (N * γ N) • σ.mapMatrix ((nabla δ.d 0 M)^[N - 1] W) := by
  have (j : ℕ) : (nabla δ.d 0 M)^[j] (δ.φ X • W) = δ.φ X • (nabla δ.d 0 M)^[j] W + j • (nabla δ.d 0 M)^[j - 1] W := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_add, map_nsmul, δ.nabla_smul, δ.d_φ, derivative_X, map_one]
      cases j <;> simp only [Nat.add_sub_cancel, Function.iterate_succ_apply'] <;> module
  have s (V : Matrix ι ι A) : σ.mapMatrix (δ.φ X • V) = σ (δ.φ X) • σ.mapMatrix V := by ext; simp
  unfold tay
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, sum_range_succ, ih, this, map_add, map_nsmul, s, Nat.cast_succ, hγ, Nat.add_sub_cancel]; module

theorem tay_mul (hγ : ∀ j : ℕ, (j + 1) * γ (j + 1) = h * γ j) {F : O[X] →+* A} (hC : ∀ c, σ (δ.φ (C c)) = F (C c))
    (hX : σ (δ.φ X) + h = F X) (P : Matrix ι ι O[X]) (W) : Divides (γ N) (tay δ M σ γ N (P.map δ.φ * W) - P.map F * tay δ M σ γ N W) := by
  let Q (P : Matrix ι ι O[X]) := Divides (γ N) (tay δ M σ γ N (δ.φ.mapMatrix P * W) - F.mapMatrix P * tay δ M σ γ N W)
  have add (P P') (x : Q P) (y : Q P') : Q (P + P') := (x.add y).of_eq (by simp only [map_add, add_mul, tay_add]; abel)
  refine Matrix.induction_on' (P := Q) P (by simp [Q, tay, Divides]) add fun i k P => ?_
  induction P using Polynomial.induction_on with
  | C c =>
    dsimp only [Q]
    rw [tay_const _ _ _ _ _ (by simp [δ.d_φ])]
    simp [Divides, hC]
  | add _ _ x y => rw [single_add]; exact add _ _ x y
  | monomial n c x =>
    have s (f : O[X] →+* A) : f.mapMatrix (single i k (C c * X ^ (n + 1))) = f X • f.mapMatrix (single i k (C c * X ^ n)) := by
      simp [pow_succ', mul_left_comm]
    refine ((x.smul (F X)).add (divides_smul (dvd_mul_left _ (-N : A)) (σ.mapMatrix ((nabla δ.d 0 M)^[N - 1] (δ.φ.mapMatrix (single i k (C c * X ^ n)) * W))))).of_eq ?_
    rw [s, s, Matrix.smul_mul, Matrix.smul_mul, tay_X _ _ _ _ hγ, hX]; module

theorem d_tay {ψ : A} (hσ : ∀ f, δ.d (σ f) = ψ * σ (δ.d f)) (h0 : δ.d (γ 0) = 0) (hγ : ∀ j, δ.d (γ (j + 1)) = δ.d h * γ j) (W) :
    nabla δ.d 0 (ψ • M.map σ) (tay δ M σ γ N W) =
      (ψ + δ.d h) • tay δ M σ γ N (nabla δ.d 0 M W) - δ.d (γ N) • σ.mapMatrix ((nabla δ.d 0 M)^[N] W) := by
  have (V : Matrix ι ι A) : nabla δ.d 0 (ψ • M.map σ) (σ.mapMatrix V) = ψ • σ.mapMatrix (nabla δ.d 0 M V) := by
    simp only [nabla_apply, zero_mul, sub_zero, map_add, map_mul, smul_add, Matrix.mul_smul]
    congr 1; ext; exact hσ _
  unfold tay
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, map_add, ih, δ.nabla_smul, this, hγ, ← Function.iterate_succ_apply, Function.iterate_succ_apply']; module

theorem divides_nabla_tay [IsDomain A] [CharZero A] {S : Sys O ι} (hM : δ.φ S.q • M = S.A.map δ.φ) (hγ : ∀ j, j ! * γ j = h ^ j)
    {F : O[X] →+* A} (hC : ∀ c, σ (δ.φ (C c)) = F (C c)) (hX : σ (δ.φ X) + h = F X) {ψ : A} (hσ : ∀ f, δ.d (σ f) = ψ * σ (δ.d f))
    {c : ℕ} (hN : (c : A) ∣ γ N) (hq : IsCoprime (c : A) (F S.q)) {L g : Matrix ι ι A}
    (hg : Divides (c : A) (F S.q • nabla δ.d L 0 g + δ.d (F X) • (g * S.A.map F))) :
    Divides (c : A) (nabla δ.d L (ψ • M.map σ) (g * tay δ M σ γ N 1)) := by
  have dn (n : ℕ) (f) : δ.d (n * f) = n * δ.d f := by simp only [← nsmul_eq_mul, map_nsmul]
  have ne (j : ℕ) : (j ! : A) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  have d1 : δ.d 1 = 0 := by simpa using δ.d_φ 1
  have step (j : ℕ) : (j + 1) * γ (j + 1) = h * γ j := mul_left_cancel₀ (ne j) (by
    have := hγ (j + 1); push_cast [Nat.factorial_succ] at this; linear_combination this - h * hγ j)
  have dpow (j : ℕ) : δ.d (h ^ (j + 1)) = (j + 1) * h ^ j * δ.d h := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, δ.d_mul, ih]; push_cast; ring
  have dγ (j) : δ.d (γ (j + 1)) = δ.d h * γ j := mul_left_cancel₀ (ne (j + 1)) (by
    rw [← dn, hγ, dpow, ← hγ]; push_cast [Nat.factorial_succ]; ring)
  have x (P W) : Divides (c : A) _ := fun i k => hN.trans (tay_mul δ M σ N step hC hX P W i k)
  have y : (c : A) ∣ δ.d (γ N) := by obtain ⟨y, e⟩ := hN; rw [e, dn]; exact dvd_mul_right _ _
  have one : nabla δ.d 0 M 1 = M := by ext; simp [nabla_apply, Matrix.one_apply, apply_ite δ.d, d1]
  have sc (f : O[X] →+* A) : (S.q • 1 : Matrix ι ι O[X]).map f = f S.q • 1 := by ext; simp [Matrix.one_apply, apply_ite f]
  have dF : ψ + δ.d h = δ.d (F X) := by simp [← hX, hσ, δ.d_φ]
  suffices Divides (c : A) (F S.q • nabla δ.d L (ψ • M.map σ) (g * tay δ M σ γ N 1)) from fun i k => hq.dvd_of_dvd_mul_left (this i k)
  refine ((hg.mul_right (tay δ M σ γ N 1)).add (((((x S.A 1).smul (δ.d (F X))).add ((x (S.q • 1) M).smul (-δ.d (F X)))).add
    ((divides_smul y (σ.mapMatrix ((nabla δ.d 0 M)^[N] 1))).smul (-F S.q))).mul_left g)).of_eq ?_
  rw [δ.nabla_mul, d_tay δ M σ N hσ (by rwa [show γ 0 = 1 by simpa using hγ 0]) dγ, one, dF]
  simp only [sc, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hM, mul_add, mul_sub, add_mul, mul_assoc]
  module

end

variable (T T' : Framed O ι κ m b) (a : Option κ)

variable (p) in
def pull : Matrix ι ι O⸨X⸩ :=
  ((p : O⸨X⸩) * (.single (-sgn a) (sgn a : O) * stretch p (theta (germ T' a X)))) • (mat T' a).map (stretch p)

theorem entryOrders_iterate_nabla (j : ℕ) : IdelesOfOrders (-((2 * b + 1) * j)) ((nabla (dx a) 0 (mat T a))^[j] 1) := by
  induction j with
  | zero => intro i k; by_cases e : i = k <;> simp [e, Ord.one, Ord.zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', nabla_apply, zero_mul, sub_zero]
    have := b.cast_nonneg (α := ℚ)
    exact fun i k => .add ((order_localDerivative (ih i k) a).mono (by push_cast; linarith))
      ((ih.mul (entryOrders_fraction T a 1 T.degree_A) i k).mono (by push_cast; linarith))

variable {T T'}

theorem exists_step (hp : p.Prime) (hT : Matched p T T') : ∃ u : O⸨X⸩, Ord 0 u ∧ stretch p (germ T' a X) + p * u = germ T a (X ^ p) := by
  obtain _ | a := a
  · exact ⟨0, .zero, by simp [germ, loc_none_X, hp.ne_zero]⟩
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp (X - C (T.pt a)) (C (T.pt a))
  obtain ⟨y, hy⟩ := hT.pt a
  obtain ⟨u, e⟩ : ∃ u : O[X], X ^ p = C (T'.pt a) + (X - C (T.pt a)) ^ p + (p : O[X]) * u := ⟨(X - C (T.pt a)) * C (T.pt a) * r - C y, by
    rw [sub_add_cancel] at e; rw [e, sub_eq_iff_eq_add.1 hy]; simp; ring⟩
  refine ⟨germ T (some a) u, .loc_some _ _, ?_⟩
  rw [e]; simp [germ, loc_some_X, hp.ne_zero]

theorem exists_change (h : Adic O p) (hp : 2 < p) (hT : Matched p T T') :
    ∃ w : ℕ → Matrix ι ι O⸨X⸩, w 0 = 1 ∧ (∀ j : ℕ, IdelesOfOrders (-((2 * b + 1) * p * j)) (w j)) ∧ ∀ l g,
      Divides ((p : O⸨X⸩) ^ l) (germ T a (expand O p T'.q) • nabla (dx a) (mat T a) 0 g +
        dx a (germ T a (expand O p X)) • (g * T'.A.map fun P => germ T a (expand O p P))) →
      Divides ((p : O⸨X⸩) ^ l) (nabla (dx a) (mat T a) (pull p T' a) (g * ∑ j ∈ range (2 * l + 1), p ^ (j - j / 2) • w j)) := by
  have := h.domain; have := h.charZero
  have : CharZero O⸨X⸩ := charZero_of_injective_ringHom HahnSeries.C_injective
  obtain ⟨u, ou, hu⟩ := exists_step a h.prime hT
  have p0 := h.prime.ne_zero
  choose c hc using fun j => (h.factorial_dvd j).trans (pow_dvd_pow _ (Nat.div_le_div_left (show 2 ≤ p - 1 by omega) two_pos))
  refine ⟨fun j => (.single 0 (c j) * u ^ j) • (stretch p).mapMatrix ((nabla (dx a) 0 (mat T' a))^[j] 1),
    by simp [show c 0 = 1 by simpa using (hc 0).symm],
    fun j i k => (((Ord.single _ _).mul (ou.pow j)).mul ((entryOrders_iterate_nabla T' a j i k).stretch p0)).mono (by push_cast; linarith), fun l g hg => ?_⟩
  rw [← Nat.cast_pow] at hg ⊢
  simp only [← smul_assoc]
  refine divides_nabla_tay (diff T' a) (mat T' a) (stretch p) (2 * l + 1) (h := p * u) (smul_mat T' a) (fun j => ?_)
    (F := (germ T a).comp (expand O p).toRingHom) (by simp [diff, p0]) (by simpa [diff] using hu) (fun f => ?_) ?_ ?_ hg
  · have := congr(HahnSeries.C (Γ := ℤ) $(hc j))
    rw [map_mul, map_pow, map_natCast, map_natCast, HahnSeries.C_apply] at this
    rw [mul_pow, ← pow_sub_mul_pow (p : O⸨X⸩) (j.div_le_self 2), this, nsmul_eq_mul]; push_cast; ring
  · change dx a _ = _ * stretch p (dx a f)
    rw [localDerivative_apply a (stretch p f), theta_stretch p0, ← theta_germ_mul_localDerivative T' a f, map_mul]; ring
  · rw [nsmul_eq_mul]; exact (Nat.cast_dvd_cast (pow_dvd_pow _ (by omega))).mul_right _
  · obtain ⟨y, e⟩ := hT.q
    obtain ⟨v, hv⟩ := ((isUnit_germ T a).pow p).exists_left_inv
    rw [Nat.cast_pow]
    refine IsCoprime.pow_left ⟨-v * germ T a y, v, ?_⟩
    simp [sub_eq_iff_eq_add.1 e]; linear_combination hv

end PCurvatureTheory.Frob.Local
