import PCurvature.Basic.Denominators.DividedDerivatives
import PCurvature.ZeroEstimate.Tangent.Poles

noncomputable section

namespace PCurvatureTheory.Zero.Tangent

open Polynomial IsLocalRing
open scoped PowerSeries

variable {F κ R Λ ι τ : Type} [Field F] [NumberField F] [Field κ] [CommRing R] [CommRing Λ] [Fintype ι] [DecidableEq ι] [Fintype τ]

theorem exists_lift (v : Λ →+* R) {P : R[X]} (h : ∀ n, ∃ x, v x = P.coeff n) : ∃ Q : Λ[X], Q.map v = P :=
  (lifts_iff_coeff_lifts P).2 h

theorem dvd_hasse [Algebra ℚ R] (S : Sys R ι) {v : Λ →+* R} (hv : Function.Injective v) {q : Λ[X]} (hq : q.map v = S.q)
    {G Y : Matrix ι ι Λ[X]} {i n : ℕ} (hG : ∀ a b, higher S.q S.A i a b = i.factorial • (G a b).map v)
    (hY : ∀ a b, ∀ j < n + i, v ((Y a b).coeff j) = PowerSeries.coeff j (S.fund a b)) (a b : ι) :
    X ^ n ∣ q ^ i * hasseDeriv i (Y a b) - (G * Y) a b := by
  let ψ : Λ[X] →+* R⟦X⟧ := coeToPowerSeries.ringHom.comp (mapRingHom v)
  have hψ (P : Λ[X]) (j) : PowerSeries.coeff j (ψ P) = v (P.coeff j) := by simp [ψ]
  have h1 (c) : PowerSeries.X ^ n ∣ ψ (Y c b) - S.fund c b := PowerSeries.X_pow_dvd_iff.2 fun j hj => by simp [hψ, hY c b j (by omega)]
  have h2 : PowerSeries.X ^ n ∣ ψ (hasseDeriv i (Y a b)) - Den.hasse i (S.fund a b) := PowerSeries.X_pow_dvd_iff.2 fun j hj => by
    simp [hψ, hasseDeriv_coeff, Den.hasse, hY a b (j + i) (by omega)]
  have h3 : ψ q ^ i * Den.hasse i (S.fund a b) = ∑ c, ψ (G a c) * S.fund c b := by
    have := congr_fun₂ (S.solves_fund.higher i) a b
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, Den.iterate_eq_hasse, hG, smul_eq_mul,
      ← coeToPowerSeries.ringHom_apply, map_nsmul, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum] at this
    rw [← hq] at this
    have _ := IsAddTorsionFree.of_module_rat R⟦X⟧
    exact nsmul_right_injective i.factorial_ne_zero this
  have : PowerSeries.X ^ n ∣ ψ (q ^ i * hasseDeriv i (Y a b) - (G * Y) a b) := by
    convert (h2.mul_left (ψ q ^ i)).sub (Finset.univ.dvd_sum fun c _ => (h1 c).mul_left (ψ (G a c))) using 1
    simp [mul_sub, h3, Matrix.mul_apply]
  exact X_pow_dvd_iff.2 fun j hj => hv (by rw [← hψ, PowerSeries.X_pow_dvd_iff.1 this j hj, map_zero])

theorem exists_termwise (φ : Λ →+* κ) (t : Λ →+ κ) (ht : ∀ x y, t (x * y) = φ x * t y + t x * φ y) :
    ∃ T : Λ[X] →+ κ[X], (∀ P n, (T P).coeff n = t (P.coeff n)) ∧ ∀ P Q, T (P * Q) = P.map φ * T Q + T P * Q.map φ := by
  have (P : Λ[X]) : ∃ Q : κ[X], ∀ n, Q.coeff n = t (P.coeff n) :=
    ⟨∑ n ∈ P.support, monomial n (t (P.coeff n)), fun n => by simp +contextual [coeff_monomial]⟩
  choose T hT using this
  exact ⟨.mk' T fun P Q => by ext; simp [hT], hT, fun P Q => by ext; simp [hT, coeff_mul, ht, Finset.sum_add_distrib]⟩

variable {S : Sys F ι} {B : τ → Matrix ι ι F[X]} {O : ValuationSubring F} {p k : ℕ}

theorem family_point : (family S B).map MvPolynomial.constantCoeff = S := by
  obtain ⟨q, A, h⟩ := S
  simp only [Sys.map, family, Sys.mk.injEq]
  constructor <;> ext <;> simp [Matrix.sum_apply]

theorem exists_red (ord : IsOrder S B O p) (hp : p.Prime) (u : O →+* Λ) (v : Λ →+* MvPolynomial τ F) (hv : Function.Injective v)
    (range : ∀ x, x ∈ order S B O p ↔ ∃ y, v y = x) (hu : ∀ c, v (u c) = .C (c : F)) (t : Λ →+ ResidueField O) (const : ∀ c, t (u c) = 0)
    (mul : ∀ x y, t (x * y) = red O (v x).constantCoeff * t y + t x * red O (v y).constantCoeff)
    (high : ∀ x, v x ∈ MvPolynomial.idealOfVars τ F ^ k → t x = 0) :
    ∃ (q G G' : _) (B₀ : τ → Matrix ι ι O[X]) (c : τ → ResidueField O), Red S B (residue O) p k q G G' ∧
      (fun j => (B₀ j).map (map O.subtype)) = B ∧ G' 0 = 0 ∧ G' 1 = ∑ j, c j • (B₀ j).map (map (residue O)) ∧
      (c = 0 → G' p = 0 → ∀ x, t x = 0) ∧
      ∀ D W, 2 * D + (family S B).deg + 2 ≤ W → W ≤ p → ∀ t' : MvPolynomial τ F → ResidueField O, (∀ x, t' (v x) = t x) →
        (∀ (f : Matrix ι ι _) g, natDegree g ≤ D * p → (∀ a b, natDegree (f a b) ≤ D * p) →
          Exact p (q.map (residue O)) (fun i => (G i).map (map (residue O))) G' f g → g = 0) →
        Moves (S.fund.map (termwise (red O))) ((family S B).fund.map (termwise t')) (D * p) (W * p) := by
  have inj : Function.Injective O.subtype := Subtype.val_injective
  obtain ⟨o, ho⟩ : ∃ o : Λ →+* O, ∀ x, (v x).constantCoeff = o x :=
    ⟨(MvPolynomial.constantCoeff.comp v).codRestrict O fun x => ord.point _ ((range _).2 ⟨x, rfl⟩), fun _ => rfl⟩
  have hred (x : O) : red O x = residue O x := by simp [red]
  have ou (c) : o (u c) = c := Subtype.ext (by simp [← ho, hu])
  simp only [ho, hred] at mul
  have lin (c x) : t (u c * x) = residue O c * t x := by rw [mul, const, ou, zero_mul, add_zero]
  obtain ⟨T, hT, Tmul⟩ := exists_termwise ((residue O).comp o) t mul
  have Tu (P : O[X]) : T (P.map u) = 0 := by ext; simp [hT, const]
  have mapu (P : O[X]) : (P.map u).map ((residue O).comp o) = P.map (residue O) := by ext; simp [ou]
  obtain ⟨q, hq⟩ := exists_lift O.subtype fun n => ⟨⟨_, ord.q n⟩, rfl⟩
  choose A hA using fun a b => exists_lift O.subtype fun n => ⟨⟨_, ord.A a b n⟩, rfl⟩
  choose B₀ hB using fun j a b => exists_lift O.subtype fun n => ⟨⟨_, ord.forms j a b n⟩, rfl⟩
  choose ε hε using fun j => (range (.X j)).1 (Algebra.subset_adjoin (.inl ⟨j, rfl⟩))
  have (i) (hi : i ≤ p) : ∃ Γ : Matrix ι ι Λ[X], ∀ a b, higher (family S B).q (family S B).A i a b = i.factorial • (Γ a b).map v := by
    choose Γ h using fun a b => exists_lift v (P := (i.factorial : F)⁻¹ • higher (family S B).q (family S B).A i a b)
      fun n => (range _).1 (ord.higher i (by nlinarith [hp.two_le]) a b n)
    exact ⟨Γ, fun a b => by rw [h, ← Nat.cast_smul_eq_nsmul F, smul_inv_smul₀ (Nat.cast_ne_zero.2 i.factorial_ne_zero)]⟩
  choose! Γ hΓ using this
  have coeffΓ (i hi a b n) := congr_arg (coeff · n) (hΓ i hi a b)
  simp only [coeff_smul, coeff_map] at coeffΓ
  refine ⟨q, fun i => (Γ i).map (map o), fun i => (Γ i).map T, fun j => .of (B₀ j), fun j => t (ε j), ⟨hq, fun i hi a b => ?_, fun i hi a b N w h => ?_⟩,
    funext fun j => Matrix.ext (hB j), Matrix.ext fun a b => ?_, Matrix.ext fun a b => ?_, fun h1 h2 x => ?_, ?_⟩
  · conv_lhs => rw [← family_point (S := S) (B := B)]
    ext n
    simp only [Sys.map, higher_map, Matrix.map_apply, coeff_map, coeff_smul, coeffΓ i hi, map_nsmul, ho]; rfl
  · simp only [Matrix.map_apply, hT, ← lin, ← map_sum]
    refine high _ ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := F).2 i.factorial_ne_zero)).1 ?_)
    simpa only [coeffΓ i hi, mul_smul_comm, map_sum, map_mul, hu, Nat.cast_smul_eq_nsmul, Finset.smul_sum] using h
  · have : Γ 0 a b = ((1 : Matrix ι ι O[X]) a b).map u := map_injective v hv <| by
      by_cases h : a = b <;> simpa [higher, Matrix.one_apply, h] using (hΓ 0 p.zero_le a b).symm
    simp [this, Tu]
  · have : Γ 1 a b = (A a b).map u + ∑ j, C (ε j) * (B₀ j a b).map u := Polynomial.ext fun n => hv <| by
      have := coeffΓ 1 hp.one_le a b n
      rw [Nat.factorial_one, one_smul] at this
      simp [← this, higher, family, Matrix.sum_apply, Matrix.one_apply, apply_ite derivative, hε, hu, ← hA, ← hB]
    ext n
    simp [this, hT, mul, const, ou, Matrix.sum_apply]
  · suffices ∀ x ∈ order S B O p, ∃ y, v y = x ∧ t y = 0 by
      obtain ⟨y, h, h'⟩ := this _ ((range _).2 ⟨x, rfl⟩)
      rwa [← hv h]
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ | ⟨a, b, n, rfl⟩ := hx
      · exact ⟨_, hε j, congr_fun h1 j⟩
      refine ⟨(p - 1).factorial • (Γ p a b).coeff n, ?_, ?_⟩
      · rw [coeffΓ p le_rfl, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hp.ne_zero), Nat.cast_smul_eq_nsmul, map_nsmul, smul_smul,
          Nat.mul_factorial_pred hp.ne_zero]
      · rw [map_nsmul, ← hT, show T (Γ p a b) = 0 from congr_fun₂ h2 a b]; simp
    | algebraMap c => exact ⟨u c, hu c, const c⟩
    | add _ _ _ _ hx hy | mul _ _ _ _ hx hy =>
      obtain ⟨⟨x, rfl, tx⟩, y, rfl, ty⟩ := And.intro hx hy
      first | exact ⟨_, map_add v x y, by simp [tx, ty]⟩ | exact ⟨_, map_mul v x y, by simp [mul, tx, ty]⟩
  intro D W hW hWp t' ht' H g f c hg hf h
  obtain ⟨W, rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix ι ι Λ[X], ∀ a b, ∀ j < W * p + p, v ((Y a b).coeff j) = PowerSeries.coeff j ((family S B).fund a b) := by
    choose! y hy using fun a b j (hj : j < W * p + p) => (range _).1 (ord.fund j (by nlinarith) a b)
    exact ⟨.of fun a b => (PowerSeries.mk (y a b)).trunc (W * p + p), fun a b j hj => by simp [PowerSeries.coeff_trunc, hj, hy]⟩
  have hY' (a b j) (hj : j < W * p + p) : PowerSeries.coeff j (S.fund a b) = o ((Y a b).coeff j) := by
    conv_lhs => rw [← family_point (S := S) (B := B), Sys.fund_map]
    simp [← ho, hY a b j hj]
  have hq' : (q.map u).map v = (family S B).q := Polynomial.ext fun n => by simp [family, Sys.map, hu, ← hq]
  have sol (i) (hi : i ≤ p) := dvd_hasse (n := W * p) (family S B) hv hq' (hΓ i hi) fun a b j hj => hY a b j (by omega)
  have deg (i) (hi : i ≤ p) (a b) (n) (hn : i * (family S B).deg < n) : (Γ i a b).coeff n = 0 := hv <| by
    have := coeffΓ i hi a b n
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_higher_le (Sys.natDegree_q_lt _).le (fun _ _ => (Sys.natDegree_A_lt ..).le) ..).trans_lt hn)] at this
    simpa [i.factorial_ne_zero] using this
  have := hp.pos
  refine H f g hg hf (exact_of_congr (n := W * p) (Z := Y.map (map ((residue O).comp o))) (Z' := Y.map T) (c := c)
    (deg_defect (d := (family S B).deg) ?_ (fun i hi a b => natDegree_le_iff_coeff_eq_zero.2 fun n hn => by simp [deg i hi a b n hn])
      (fun i hi a b => natDegree_le_iff_coeff_eq_zero.2 fun n hn => by simp [hT, deg i hi a b n hn]) hf hg) (by nlinarith)
    (Matrix.ext fun a b => ?_) (fun i hi a b => ?_) (fun i hi a b => ?_) fun a b => ?_)
  · rw [← mapu]
    exact natDegree_map_le.trans (by rw [← natDegree_map_eq_of_injective hv, hq']; exact (Sys.natDegree_q_lt _).le)
  · have : o ((Y a b).coeff 0) = (1 : Matrix ι ι O) a b := Subtype.ext <| by
      rw [← hY' a b 0 (by omega)]; by_cases h : a = b <;> simp [S.constantCoeff_fund_apply, Matrix.one_apply, h]
    simp [this, Matrix.one_apply]
  · convert Polynomial.map_dvd ((residue O).comp o) (sol i hi a b) using 1
    · simp
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, mapu, Matrix.mul_apply, Polynomial.map_sum, Matrix.map_apply]
    simp only [Polynomial.map_map]
    congr 2; ext; simp [hasseDeriv_coeff]
  · have : X ^ (W * p) ∣ T (q.map u ^ i * hasseDeriv i (Y a b) - (Γ i * Y) a b) :=
      X_pow_dvd_iff.2 fun j hj => by rw [hT, X_pow_dvd_iff.1 (sol i hi a b) j hj, map_zero]
    have e : T (hasseDeriv i (Y a b)) = hasseDeriv i (T (Y a b)) := by ext; simp only [hT, hasseDeriv_coeff, ← nsmul_eq_mul, map_nsmul]
    rw [map_sub, ← Polynomial.map_pow, Tmul, Tu, mapu, e] at this
    simpa [Matrix.mul_apply, Tmul, Finset.sum_add_distrib, Polynomial.map_map, add_comm] using this
  · obtain ⟨L, _, π, hπ⟩ := exists_quotient (Ideal.span {(PowerSeries.X : (ResidueField O)⟦X⟧) ^ (W * p + p)})
    simp only [Ideal.mem_span_singleton] at hπ
    have h1 (a b) : π (termwise (red O) (S.fund a b)) = π (coeToPowerSeries.ringHom ((Y a b).map ((residue O).comp o))) := by
      rw [← sub_eq_zero, ← map_sub, hπ, PowerSeries.X_pow_dvd_iff]
      exact fun j hj => by simp [termwise, hY' a b j hj, hred]
    have h2 (a b) : π (termwise t' ((family S B).fund a b)) = π (coeToPowerSeries.ringHom (T (Y a b))) := by
      rw [← sub_eq_zero, ← map_sub, hπ, PowerSeries.X_pow_dvd_iff]
      exact fun j hj => by simp [termwise, ← hY a b j hj, ht', hT]
    refine X_pow_dvd_iff.2 fun j hj => ?_
    rw [← coeff_coe, ← coeToPowerSeries.ringHom_apply]
    refine PowerSeries.X_pow_dvd_iff.1 ((hπ _).1 ?_) j hj
    have := (hπ _).2 (add_one_mul W p ▸ h a b)
    rw [map_sub] at this
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, map_sub, map_mul, map_sum]
    simpa [Matrix.mul_apply, h1, h2] using this

end PCurvatureTheory.Zero.Tangent
