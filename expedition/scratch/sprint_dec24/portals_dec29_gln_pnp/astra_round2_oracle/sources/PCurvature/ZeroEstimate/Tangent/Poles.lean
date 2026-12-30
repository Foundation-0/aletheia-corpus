import PCurvature.ZeroEstimate.Exponents.LocalExponents
import PCurvature.ZeroEstimate.Tangent.FormalChart
import PCurvature.ZeroEstimate.Tangent.LocalLemma
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section

namespace PCurvatureTheory.Zero.Tangent

open Polynomial Filter IsLocalRing
open HahnSeries (single)
open Expo (large large_mem)
open scoped LaurentSeries PowerSeries

variable {F κ R A ι τ : Type} [Field F] [NumberField F] [Field κ] [CommRing R] [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype τ]
  {S : Sys F ι} {B : τ → Matrix ι ι F[X]} {p k : ℕ}

structure Red (S : Sys F ι) (B : τ → Matrix ι ι F[X]) {O : ValuationSubring F} (π : O →+* κ) (p k : ℕ) (q : O[X])
    (G : ℕ → Matrix ι ι O[X]) (G' : ℕ → Matrix ι ι κ[X]) : Prop where
  q_eq : q.map O.subtype = S.q
  G_eq : ∀ i ≤ p, ∀ a b, higher S.q S.A i a b = i.factorial • (G i a b).map O.subtype
  high : ∀ i ≤ p, ∀ (a b N) (w : ℕ → O),
    ∑ n ∈ Finset.range N, .C (w n : F) * (higher (family S B).q (family S B).A i a b).coeff n ∈ MvPolynomial.idealOfVars τ F ^ k →
    ∑ n ∈ Finset.range N, π (w n) * (G' i a b).coeff n = 0

theorem Red.zero {O : ValuationSubring F} {π : O →+* κ} {q G G'} (h : Red S B π p k q G G') : G 0 = 1 :=
  Matrix.ext fun a b => map_injective O.subtype Subtype.val_injective <| by
    by_cases e : a = b <;> simpa [higher, Matrix.one_apply, e] using (h.G_eq 0 p.zero_le a b).symm

theorem coeff_mul_loc (φ : R →+* A) (y : R⸨X⸩) (s : R) (e j : ℤ) {P : A[X]} {N : ℕ} (hP : P.natDegree < N) :
    (lmap φ y * loc (φ s) e P).coeff j = ∑ n ∈ Finset.range N, φ ((y * loc s e (X ^ n)).coeff j) * P.coeff n := by
  conv_lhs => rw [P.as_sum_range' N hP, map_sum, Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← coeff_lmap, map_mul, lmap_loc, ← C_mul_X_pow_eq_monomial, map_mul, mul_left_comm, loc_C, HahnSeries.coeff_single_zero_mul, mul_comm,
    Polynomial.map_pow, map_X]

theorem large_approx (M : Matrix ι ι F⸨X⸩) (n : ℤ) :
    ∀ᶠ O : ValuationSubring F in large F, ∃ M₀ : Matrix ι ι O⸨X⸩, Ord n (M₀.map (lmap O.subtype) - M) := by
  classical
  have (a b : ι) := (Finset.Ico (M a b).order n).eventually_all.2 fun j _ => large_mem ((M a b).coeff j)
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (this a)] with O h
  refine ⟨.of fun a b => ⟨fun j => if h : (M a b).coeff j ∈ O then ⟨_, h⟩ else 0,
    (M a b).isPWO_support.mono fun j h h0 => h (Subtype.ext (by simp [h0]))⟩, fun a b j hj => ?_⟩
  have : (M a b).coeff j ∈ O := (lt_or_ge j (M a b).order).elim (fun h => by simp [van_order _ j h]) fun h' => h a b j (by simp [*])
  simp [this]

theorem large_unit {y : F⸨X⸩} (hy : y ≠ 0) : ∀ᶠ O : ValuationSubring F in large F, ∀ z : O⸨X⸩, lmap O.subtype z = y → IsUnit z := by
  filter_upwards [large_mem (y.coeff y.order)⁻¹] with O h z hz
  have hc (j) : (z.coeff j : F) = y.coeff j := by simp [← hz]
  have h0 : y.coeff y.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hy
  have : Van y.order z := fun j hj => Subtype.ext ((hc j).trans (van_order y j hj))
  rw [HahnSeries.isUnit_iff, HahnSeries.leadingCoeff_eq, (this.order_eq fun h => h0 (by rw [← hc, h]; rfl)).2]
  exact .of_mul_eq_one ⟨_, h⟩ (Subtype.ext (by simp [hc, h0]))

theorem large_bounded {s : F} {e : ℤ} (he : e ≠ 0) (h : Solved S s e) (B : τ → Matrix ι ι F[X]) (k : ℕ) :
    ∃ C, ∀ᶠ O : ValuationSubring F in large F, ∀ (hs : s ∈ O) {κ : Type} [Field κ] {p : ℕ} [CharP κ p] {π : O →+* κ} {q G G'}, p.Prime →
      Red S B π p k q G G' → Bounded p (q.map π) (fun i => (G i).map (map π)) G' (π ⟨s, hs⟩) e C := by
  obtain ⟨H, H0, hH⟩ := h
  obtain ⟨J, hJ, hJ'⟩ : ∃ J, H * J = 1 ∧ J * H = 1 := ⟨_, H.mul_nonsing_inv H0.isUnit, H.nonsing_inv_mul H0.isUnit⟩
  have q0 := (order_loc s he S.q_ne_zero).1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * loc s e S.q = single e 1 := ⟨_, div_mul_cancel₀ _ q0⟩
  replace hH : ρ • S.A.map (loc s e) * H = H.map (theta e) := Matrix.ext fun a b => mul_left_cancel₀ q0 <| by
    rw [Matrix.map_apply, hH, ← hρ, Matrix.smul_mul, mul_comm ρ, mul_assoc]; rfl
  let φ : F →+* MvPolynomial τ F := MvPolynomial.C
  obtain ⟨C, hC⟩ := nearly_logarithmic (s := φ s) (q := (family S B).q) (A := (family S B).A) (ρ := lmap φ ρ) (H := H.map (lmap φ))
    (J := J.map (lmap φ)) (I := MvPolynomial.idealOfVars τ F) he
    (by rw [show (family S B).q = S.q.map φ from rfl, ← lmap_loc, ← map_mul, hρ]; simp) (by rw [← Matrix.map_mul, hJ]; simp) (fun a b n => by
      have h1 (y : F⸨X⸩) : lmap MvPolynomial.constantCoeff (lmap φ y) = y := by ext; simp [φ]
      have h2 (y : F⸨X⸩) : lmap MvPolynomial.constantCoeff (theta e (lmap φ y)) = theta e y := by ext; simp [φ, coeff_theta]
      have h3 (a b) : ((family S B).A a b).map MvPolynomial.constantCoeff = S.A a b := by ext; simp [family, Matrix.sum_apply]
      rw [← pow_one (MvPolynomial.idealOfVars τ F), MvPolynomial.mem_pow_idealOfVars_iff']
      intro x hx
      obtain rfl : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hx
      have := congr_fun₂ hH a b
      rw [← MvPolynomial.constantCoeff_eq, ← coeff_lmap]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sub, map_sum, map_mul, h1, h2,
        lmap_loc, h3] at this ⊢
      simp only [φ, MvPolynomial.constantCoeff_C, this, sub_self, HahnSeries.coeff_zero]) k
  obtain ⟨c, oH, oJ⟩ : ∃ c : ℕ, Ord (-c) H ∧ Ord (-c) J := by
    obtain ⟨c₁, h₁⟩ := exists_ord H
    obtain ⟨c₂, h₂⟩ := exists_ord J
    exact ⟨c₁ + c₂, h₁.mono, h₂.mono⟩
  have near {M M' : Matrix ι ι F⸨X⸩} (h : Ord (-c) M) (h' : Ord (5 * c + 1) (M' - M)) : Ord (-c) M' := by simpa using h.add h'.mono
  have close {M M' N N' : Matrix ι ι F⸨X⸩} (hM : Ord (-c) M) (hM' : Ord (5 * c + 1) (M' - M)) (hN : Ord (-c) N)
      (hN' : Ord (5 * c + 1) (N' - N)) : Ord (4 * c + 1) (M' * N' - M * N) := by
    convert ((hM'.mul hN).mono (b := 4 * c + 1)).add ((near hM hM').mul hN').mono using 1
    noncomm_ring
  refine ⟨C + 4 * c, ?_⟩
  filter_upwards [large_approx H (5 * c + 1), large_approx J (5 * c + 1), large_unit q0, large_mem (e : F)⁻¹]
  rintro O ⟨H₀, aH⟩ ⟨J₀, aJ⟩ unit inv hs κ _ p _ π q G G' hp red
  have inj : Function.Injective O.subtype := Subtype.val_injective
  have hq : lmap O.subtype (loc ⟨s, hs⟩ e q) = loc s e S.q := by rw [lmap_loc, red.q_eq]; rfl
  obtain ⟨ρ₀, hρ₀⟩ := exists_eq_mul_left_of_dvd ((unit _ hq).dvd (a := single e 1))
  obtain rfl : lmap O.subtype ρ₀ = ρ := mul_right_cancel₀ q0 (by rw [hρ, ← hq, ← map_mul, ← hρ₀]; simp)
  obtain ⟨l, l0, hl⟩ := exists_root (R := O) he (.of_mul_eq_one ⟨_, inv⟩ (Subtype.ext (by simp [he])))
  have hu {A : Type} [CommRing A] (π : O →+* A) (n : ℤ) : (Units.map (PowerSeries.map π).toMonoidHom l ^ n).val = (l ^ n).val.map π := by
    rw [← map_zpow]; rfl
  have hmap {A : Type} [CommRing A] (π : O →+* A) (i : ℕ) :
      (ρ₀ ^ i • (G i).map (loc ⟨s, hs⟩ e) - H₀.map (twist (.id O) fun n => PowerSeries.coeff i (l ^ n).val) * J₀).map (lmap π) =
      lmap π ρ₀ ^ i • ((G i).map (map π)).map (loc (π ⟨s, hs⟩) e) -
        (H₀.map (lmap π)).map (twist (.id A) fun n => PowerSeries.coeff i (Units.map (PowerSeries.map π).toMonoidHom l ^ n).val) *
          J₀.map (lmap π) := by
    simp only [hu]
    rw [map_sub', map_smul', Matrix.map_mul, map_pow]
    congr 2
    · exact Matrix.ext fun a b => lmap_loc ..
    · ext; simp
  have one {M : Matrix ι ι O⸨X⸩} (h : Ord (4 * c + 1) (M.map (lmap O.subtype) - 1)) : Ord (4 * c + 1) (M.map (lmap π) - 1) := by
    have : Ord (4 * c + 1) (M - 1) := .of_lmap inj (by simpa [map_sub'])
    simpa [map_sub'] using this.lmap π
  refine Inverse.bounded (H := H₀.map (lmap π)) (J := J₀.map (lmap π)) (ρ := lmap π ρ₀)
    ⟨((near oH aH).of_lmap inj).lmap π, ((near oJ aJ).of_lmap inj).lmap π, ?_, ?_⟩ hp he (by rw [← lmap_loc, ← map_mul, ← hρ₀]; simp)
    (Units.map (PowerSeries.map π).toMonoidHom l) (by rw [hu, hl]; simp) (fun i hi => ?_) fun i hi a b j hj => ?_
  · rw [← Matrix.map_mul]; exact one (by simpa [hJ] using close oH aH oJ aJ)
  · rw [← Matrix.map_mul]; exact one (by simpa [hJ'] using close oJ aJ oH aH)
  · rw [← hmap]
    refine (Ord.of_lmap inj ?_).lmap π
    have h := congr_arg (· * J) (higher_solution he hρ hH (l := Units.map (PowerSeries.map O.subtype).toMonoidHom l)
      (congr_arg O.subtype l0) (by rw [hu, hl]; simp) i)
    rw [hmap]
    generalize (fun n : ℤ => PowerSeries.coeff i (Units.map (PowerSeries.map O.subtype).toMonoidHom l ^ n).val) = w at h ⊢
    have : lmap O.subtype ρ₀ ^ i • ((G i).map (map O.subtype)).map (loc (O.subtype ⟨s, hs⟩) e) = H.map (twist (.id F) w) * J := by
      simp only [mul_assoc, hJ, mul_one, Matrix.smul_mul] at h
      refine Matrix.ext fun a b => mul_left_cancel₀ ((_root_.map_ne_zero HahnSeries.C).2 (Nat.cast_ne_zero.2 i.factorial_ne_zero)) ?_
      simpa only [Matrix.smul_apply, Matrix.map_apply, red.G_eq i hi, nsmul_eq_mul (α := F[X]), nsmul_eq_mul (α := F⸨X⸩), smul_eq_mul, map_mul, map_natCast,
        mul_left_comm (_ ^ i), ValuationSubring.subtype_apply] using congr_fun₂ h a b
    rw [this, ← neg_sub, ← zero_sub]
    exact Ord.zero.sub <| close (oH.twist _ _) (by simpa only [Matrix.map_sub _ (map_sub _)] using aH.twist (.id F) w) oJ aJ
  · obtain ⟨N, h1, h2⟩ : ∃ N, (G' i a b).natDegree < N ∧ (higher (family S B).q (family S B).A i a b).natDegree < N :=
      ((eventually_gt_atTop _).and (eventually_gt_atTop _)).exists
    rw [← map_pow]
    refine (coeff_mul_loc π _ _ e j h1).trans (red.high i hi a b N _ ?_)
    have := coeff_mul_loc (φ.comp O.subtype) (ρ₀ ^ i) ⟨s, hs⟩ e j h2
    rw [map_pow, show lmap (φ.comp O.subtype) ρ₀ = lmap φ (lmap O.subtype ρ₀) from HahnSeries.ext (funext fun _ => by simp)] at this
    exact this ▸ hC i a b j hj

theorem Exact.map {q g : R[X]} {G G' : ℕ → Matrix ι ι R[X]} {f : Matrix ι ι R[X]} (h : Exact p q G G' f g) (φ : R →+* A) :
    Exact p (q.map φ) (fun i => (G i).map (map φ)) (fun i => (G' i).map (map φ)) (f.map (map φ)) (g.map φ) := fun a b => by
  have h1 (k : R[X]) : (shift q k).map (mapRingHom φ) = shift (q.map φ) (k.map φ) := Polynomial.ext fun i => by
    simp only [coeff_map, coeff_shift, map_mul, map_pow]
    congr 1; ext; simp [hasseDeriv_coeff]
  have h2 (G : ℕ → Matrix ι ι R[X]) (a b) : (transport p G a b).map (mapRingHom φ) = transport p (fun i => (G i).map (Polynomial.map φ)) a b := by
    simp [transport, Polynomial.map_sum]
  simpa [defect, Matrix.mul_apply, Polynomial.map_sum, h1, h2] using Polynomial.map_dvd (mapRingHom φ) (h a b)

theorem large_roots (h : S.q.Splits) : ∀ᶠ O : ValuationSubring F in large F, ∀ {κ : Type} [Field κ] (π : O →+* κ) (q : O[X]),
    q.map O.subtype = S.q → ∀ x, (q.map π).eval x = 0 → ∃ s : O, s.1 ∈ S.q.roots ∧ π s = x := by
  classical
  filter_upwards [large_mem S.q.leadingCoeff⁻¹, S.q.roots.toFinset.eventually_all.2 fun s _ => large_mem s] with O h1 h2 κ _ π q hq x hx
  obtain ⟨r, hr⟩ : ∃ r : Multiset O, r.map Subtype.val = S.q.roots := CanLift.prf S.q.roots (by simpa using h2)
  have : (r.map (X - C ·)).prod = C ⟨_, h1⟩ * q := map_injective O.subtype Subtype.val_injective <| by
    rw [Polynomial.map_mul, hq.trans h.eq_prod_roots, ← hr, ← mul_assoc, map_C, ← C_mul]
    simp [Polynomial.map_multiset_prod, S.q_ne_zero]
  obtain ⟨s, h, e⟩ : ∃ s ∈ r, x - π s = 0 := by
    simpa [hx, Polynomial.map_multiset_prod, eval_multiset_prod, -Subtype.exists] using congr_arg (fun P => (P.map π).eval x) this
  exact ⟨s, hr ▸ Multiset.mem_map_of_mem _ h, (sub_eq_zero.1 e).symm⟩

theorem large_frame (tame : S.Tame) (B : τ → Matrix ι ι F[X]) (k D : ℕ) :
    ∃ n m : ℕ, ∀ᶠ O : ValuationSubring F in large F, ∀ {p q G G' f g}, p.Prime → CharP (ResidueField O) p → Red S B (residue O) p k q G G' →
      g ≠ 0 → g.natDegree ≤ D * p → (∀ a b, natDegree ((f : Matrix ι ι _) a b) ≤ D * p) →
      Exact p (q.map (residue O)) (fun i => (G i).map (map (residue O))) G' f g → ∃ h : Matrix ι ι _, (∀ a b, natDegree (h a b) ≤ m) ∧
        Exact p (q.map (residue O)) (fun i => (G i).map (map (residue O))) G' h (q.map (residue O) ^ n) := by
  classical
  choose e he sol using solved_finite tame
  obtain ⟨e', he', sol'⟩ := solved_infinity tame
  choose C hC using fun s => large_bounded (he s).ne' (sol s) B k
  obtain ⟨C', hC'⟩ := large_bounded he'.ne sol' B k
  have small (a c : ℕ) : ∀ᶠ O : ValuationSubring F in large F, ∀ p, CharP (ResidueField O) p → a * (D * p) + c < p ^ 2 :=
    ((eventually_gt_atTop (a * D + c)).comap _).mono fun O h p _ => by rw [ringChar.eq _ p] at h; nlinarith
  obtain ⟨n, hn⟩ : ∃ n, ∀ s ∈ S.q.roots.toFinset, C s ≤ n := ⟨_, fun s => Finset.le_sup⟩
  refine ⟨n, n * S.q.natDegree + C', ?_⟩
  filter_upwards [S.q.roots.toFinset.eventually_all.2 fun s _ => (hC s).and (small (e s).natAbs (C s)), hC', small e'.natAbs C',
    large_roots tame.1] with O h1 h2 h3 h4 p q G G' f g hp char red g0 hg hf ex
  let φ := algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))
  have red' : Red S B (φ.comp (residue O)) p k q G fun i => (G' i).map (map φ) :=
    ⟨red.q_eq, red.G_eq, fun i hi a b N w h => by simpa using congr_arg φ (red.high i hi a b N w h)⟩
  have ex' := ex.map φ
  simp only [Polynomial.map_map, Matrix.map_map, Function.comp_def] at ex'
  have dvd (a b) : g ∣ q.map (residue O) ^ n * f a b := by
    rw [← map_dvd_map' φ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_map]
    by_cases h0 : q.map (φ.comp (residue O)) ^ n * (f a b).map φ = 0
    · simp [h0]
    refine (IsAlgClosed.splits _).dvd_of_roots_le_roots (map_ne_zero g0) (Multiset.le_iff_count.2 fun x => ?_)
    rw [count_roots, count_roots, rootMultiplicity_mul h0]
    have use {e C} (he : 0 < e) (h : Bounded p (q.map (φ.comp (residue O))) (fun i => (G i).map (map (φ.comp (residue O))))
        (fun i => (G' i).map (map φ)) x e C) (hD : e.natAbs * (D * p) + C < p ^ 2) :
        (g.map φ).rootMultiplicity x ≤ C + ((f a b).map φ).rootMultiplicity x := by
      have := h _ _ (D * p) (map_ne_zero g0) (by simpa) (by simpa) hD ex' a b (right_ne_zero_of_mul h0)
      simp only [mult, he, ite_true, Matrix.map_apply] at this
      zify; by_contra! h; nlinarith
    by_cases hx : (q.map (φ.comp (residue O))).eval x = 0
    · obtain ⟨s, hs, rfl⟩ := h4 _ q red.q_eq x hx
      obtain ⟨h5, h6⟩ := h1 s (by simpa using hs)
      refine (use (he s) (h5 s.2 hp red') (h6 p char)).trans (Nat.add_le_add_right ((hn s (by simpa using hs)).trans ?_) _)
      exact (le_rootMultiplicity_iff (left_ne_zero_of_mul h0)).2 (pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 hx) n)
    · exact (use one_pos (bounded_ordinary hp hx (by simp [red.zero]))
        (lt_of_le_of_lt (by gcongr <;> omega) (h3 p char))).trans (by omega)
  choose h hh using dvd
  by_cases q0 : q.map (residue O) ^ n = 0
  · exact ⟨0, by simp, by simp [q0, Exact, defect]⟩
  refine ⟨.of h, fun a b => ?_, ?_⟩
  · by_cases h0 : h a b = 0
    · simp [h0]
    have f0 : f a b ≠ 0 := right_ne_zero_of_mul (hh a b ▸ mul_ne_zero g0 h0)
    have h5 := h2 (zero_mem O) hp red f g _ g0 hg hf (h3 p char) ex a b f0
    simp only [mult, he'.not_gt, ite_false] at h5
    have h5 : (f a b).natDegree ≤ g.natDegree + C' := by zify; by_contra! h; nlinarith
    have h6 := congr_arg natDegree (hh a b)
    rw [natDegree_mul q0 f0, natDegree_mul g0 h0] at h6
    have : (q.map (residue O) ^ n).natDegree ≤ n * S.q.natDegree := natDegree_pow_le_of_le n <| by
      rw [← red.q_eq, natDegree_map_eq_of_injective (f := O.subtype) Subtype.val_injective]; exact natDegree_map_le
    rw [Matrix.of_apply]; omega
  · rwa [← exact_smul g0, mul_comm, show g • Matrix.of h = q.map (residue O) ^ n • f from Matrix.ext fun a b => (hh a b).symm, exact_smul q0]

end PCurvatureTheory.Zero.Tangent
