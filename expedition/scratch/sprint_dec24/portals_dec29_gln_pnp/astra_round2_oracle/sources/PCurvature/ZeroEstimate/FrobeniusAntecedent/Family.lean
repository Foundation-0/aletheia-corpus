import PCurvature.ZeroEstimate.FrobeniusAntecedent.JetCount
import PCurvature.ZeroEstimate.FrobeniusAntecedent.Frame
import PCurvature.ZeroEstimate.FrobeniusAntecedent.Relations
import PCurvature.ZeroEstimate.FrobeniusAntecedent.Reduction
import PCurvature.ZeroEstimate.Tangent.Main

noncomputable section
namespace PCurvatureTheory.Zero.Antecedent
open Polynomial Module IsLocalRing
open scoped PowerSeries
variable {F ι τ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] [Fintype τ] {S : Sys F ι} {B : τ → Matrix ι ι F[X]}
  {O : ValuationSubring F} {p : ℕ} (h : IsOrder S B O p)

theorem fund_value (a b : ι) (n : ℕ) : (PowerSeries.coeff n ((family S B).fund a b)).constantCoeff = PowerSeries.coeff n (S.fund a b) := by
  have : (family S B).map MvPolynomial.constantCoeff = S := by
    cases S
    simp only [family, Sys.map, Sys.mk.injEq]
    constructor <;> ext <;> simp [Matrix.sum_apply]
  conv_rhs => rw [← this, Sys.fund_map]
  simp

include h

theorem model : Model (order S B O p) where
  fg := Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union <| (Set.finite_iUnion fun x : ι × ι =>
    (higher (family S B).q (family S B).A p x.1 x.2).finite_range_coeff.image ((p : F)⁻¹ • ·)).subset
      (by rintro _ ⟨a, b, j, rfl⟩; exact Set.mem_iUnion.2 ⟨(a, b), _, ⟨j, rfl⟩, rfl⟩), rfl⟩
  var t := Algebra.subset_adjoin (.inl ⟨t, rfl⟩)
  point x := h.point _ x.2

theorem exists_equations {lift : MvPolynomial τ F → order S B O p} (hl : ∀ x : order S B O p, lift x = x) :
    ∃ q : O[X], IsUnit (q.coeff 0) ∧ q.natDegree ≤ (family S B).deg ∧ ∀ i < p ^ 2, ∀ M, M + i ≤ p ^ 2 →
      Over ((family S B).fund.map (termwise lift)) (i * (family S B).deg) M
        ((q.map (algebraMap O (order S B O p)) : (order S B O p)⟦X⟧) ^ i • ((family S B).fund.map (termwise lift)).map (hasse i)) := by
  obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := O.subtype) S.q).2 fun j => ⟨⟨_, h.q j⟩, rfl⟩)
  let f := (order S B O p).val.toRingHom
  have inj : Function.Injective f := Subtype.val_injective
  have fq : (q.map (algebraMap O _)).map f = (family S B).q := by simp only [family, Sys.map, ← hq, map_map]; rfl
  refine ⟨q, .of_mul_eq_one ⟨_, h.inv⟩ (Subtype.ext ?_), ?_, fun i hi M hM => ?_⟩
  · simpa [← hq] using mul_inv_cancel₀ S.unit.ne_zero
  · rw [← natDegree_map_eq_of_injective O.subtype_injective, hq, ← natDegree_map_eq_of_injective (MvPolynomial.C_injective τ F)]
    exact (family S B).natDegree_q_lt.le
  choose G hG using fun a b => (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := f)
    ((i.factorial : F)⁻¹ • higher (family S B).q (family S B).A i a b)).2 fun j => ⟨⟨_, h.higher i hi a b j⟩, (coeff_smul _ _ _).symm⟩)
  have near (a b) : PowerSeries.X ^ p ^ 2 ∣ PowerSeries.map f (termwise lift ((family S B).fund a b)) - (family S B).fund a b :=
    PowerSeries.X_pow_dvd_iff.2 fun m hm => by simp [termwise, hl ⟨_, h.fund m hm a b⟩, f]
  refine over_iff.2 ⟨.of G, fun a b => ?_, fun a b => ?_⟩
  · rw [← natDegree_map_eq_of_injective inj, Matrix.of_apply, hG]
    exact (natDegree_smul_le _ _).trans (natDegree_higher_le (Sys.natDegree_q_lt _).le (fun _ _ => (Sys.natDegree_A_lt _ _ _).le) _ _ _)
  have reflect (y) (hy : PowerSeries.X ^ M ∣ PowerSeries.map f y) : PowerSeries.X ^ M ∣ y := by
    simpa only [PowerSeries.X_pow_dvd_iff, PowerSeries.coeff_map, map_eq_zero_iff f inj] using hy
  have e : ((family S B).q : (MvPolynomial τ F)⟦X⟧) ^ i * hasse i ((family S B).fund a b) = ∑ c, ((G a c).map f : (MvPolynomial τ F)⟦X⟧) * (family S B).fund c b := by
    have e := congrArg (fun Y => (i.factorial : F)⁻¹ • Y a b) ((family S B).solves_fund.higher i)
    have coe (c : F) (g : (MvPolynomial τ F)[X]) : ((c • g : (MvPolynomial τ F)[X]) : (MvPolynomial τ F)⟦X⟧) = c • (g : (MvPolynomial τ F)⟦X⟧) := by ext : 1; simp
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.mul_apply] at e
    rw [← factorial_smul_hasse, ← Nat.cast_smul_eq_nsmul F, mul_smul_comm, inv_smul_smul₀ (Nat.cast_ne_zero.2 i.factorial_ne_zero)] at e
    simp only [e, hG, coe, Finset.smul_sum, smul_mul_assoc]
  refine reflect _ ?_
  convert ((dvd_hasse (near a b) hM).mul_left (((family S B).q : (MvPolynomial τ F)⟦X⟧) ^ i)).sub
    (Finset.dvd_sum (s := .univ) fun c _ => ((pow_dvd_pow _ (show M ≤ p ^ 2 by omega)).trans (near c b)).mul_left ((G a c).map f : (MvPolynomial τ F)⟦X⟧)) using 1
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.mul_apply, map_sub, map_mul, map_pow, map_sum, map_hasse, up_apply, Matrix.of_apply,
    ← polynomial_map_coe, fq, mul_sub, Finset.sum_sub_distrib, e, sub_sub_sub_cancel_right]

section
variable {R : Type} [CommRing R] [Algebra O R] [Algebra (ResidueField O) R] [IsScalarTower O (ResidueField O) R] {I : Ideal (MvPolynomial τ F)}
  (ρ : Reduction (model h) I R) {lift : MvPolynomial τ F → order S B O p}

theorem isTangent {k : ℕ} (hI : MvPolynomial.idealOfVars τ F ^ k ≤ I) (hl : ∀ x : order S B O p, lift x = x)
    (point : ∀ x, ρ.point (ρ.π (lift x)) = red O x.constantCoeff) {t : R →ₗ[ResidueField O] ResidueField O} (t0 : t ≠ 0)
    (ht : ∀ x y, t (x * y) = ρ.point x * t y + t x * ρ.point y) : IsTangent S B O p k fun x => t (ρ.π (lift x)) := by
  have t1 : t 1 = 0 := by simpa using ht 1 1
  refine ⟨fun c hc => ?_, Subtype.forall'.2 fun x => Subtype.forall'.2 fun y => ?_, Subtype.forall'.2 fun x => Subtype.forall'.2 fun y => ?_,
    Subtype.forall'.2 fun x hk => ?_, ?_⟩
  · rw [show lift (.C c) = algebraMap O _ ⟨c, hc⟩ from hl (algebraMap O _ ⟨c, hc⟩), ρ.const, Algebra.algebraMap_eq_smul_one, map_smul, t1, smul_zero]
  · rw [← Subalgebra.coe_add, hl, hl, hl, map_add, map_add]
  · rw [← point, ← point, ← Subalgebra.coe_mul, hl, hl, hl, map_mul, ht]
  · rw [hl, ρ.eq_zero (hI hk), map_zero]
  · obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 t0
    obtain ⟨x, rfl⟩ := ρ.onto y
    exact ⟨x, x.2, by rwa [hl]⟩

theorem card_add_le {n u N W : ℕ} {Φ : Set ((Fin n → Fin W) → F)} (hI : Ideal.span (values S B Φ N) ≤ I) (coe_lift : ∀ x ∈ order S B O p, (lift x).1 = x)
    (hu : u < p) (hW : u * p ≤ W) {σ : Type} [Fintype σ] {γ : σ → Fin n → ℕ} (lt : ∀ s i, γ s i < u * p)
    (ind : LinearIndependent (ResidueField O) fun s x => ρ.π (jet ((family S B).fund.map (termwise lift)) N (γ s) x)) :
    Fintype.card σ + finrank F (Submodule.span F Φ) ≤ W ^ n := by
  let δ (s : σ) : (Fin n → Fin W) → F := Pi.single (fun i => ⟨γ s i, (lt s i).trans_le hW⟩) 1
  suffices LinearIndependent F fun s => (Submodule.span F Φ).mkQ (δ s) by
    simpa [Submodule.finrank_quotient_add_finrank] using Nat.add_le_add_right this.fintype_card_le_finrank (finrank F (Submodule.span F Φ))
  refine Fintype.linearIndependent_iff.2 fun ℓ e => ρ.independent ind ℓ fun x => ?_
  let v := Fintype.linearCombination F fun β : Fin n → Fin W => jet (family S B).fund N (β ·) x
  have le : Submodule.span F Φ ≤ ((Ideal.span (values S B Φ N)).restrictScalars F).comap v := Submodule.span_le.2 fun m hm =>
    Ideal.subset_span ⟨m, hm, fun i => (x i).1, fun i => (x i).2.1, fun i => (x i).2.2, fun i => Fin.is_le _, rfl⟩
  simp only [← map_smul, ← map_sum] at e
  have : v (∑ s, ℓ s • δ s) ∈ Ideal.span (values S B Φ N) := le ((Submodule.Quotient.mk_eq_zero _).1 e)
  refine hI ((congrArg (· ∈ Ideal.span (values S B Φ N)) ((map_sum v _ _).trans (Finset.sum_congr rfl fun s _ => ?_))).mp this)
  rw [map_smul, Fintype.linearCombination_apply_single, one_smul, jet, jet, SubmonoidClass.coe_finsetProd]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  simp only [PowerSeries.coeff_X_pow_mul', Matrix.map_apply, termwise, PowerSeries.coeff_mk]
  split_ifs
  exacts [(coe_lift _ (h.fund _ ((Nat.sub_le _ _).trans_lt ((lt s i).trans (by nlinarith))) _ _)).symm, rfl]

end

theorem exists_antecedent (prime : p.Prime) [CharP (ResidueField O) p] {k n u N W d : ℕ} (Φ : Set ((Fin n → Fin W) → F)) (hd : (family S B).deg + 1 = d)
    (hI : Ideal.span (values S B Φ N) ⊔ MvPolynomial.idealOfVars τ F ^ k ≤ MvPolynomial.idealOfVars τ F) (hu : u < p) (hW : u * p ≤ W) (hN : p + d * p ≤ N) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra (ResidueField O) R) (_ : Module.Finite (ResidueField O) R) (V : Frame (ResidueField O) R ι ((Fintype.card ι + 1) * d)),
      IsNilpotent (RingHom.ker V.point) ∧ (∀ i j, i + j < p → V.Solves i (.span {PowerSeries.X ^ j})) ∧
      (∀ D M, M ≠ 0 → M < p → Independent (S.fund.map (termwise (red O))) ((D + d + Fintype.card ι * d) * p) (M * p) →
        (∀ t, IsTangent S B O p k t →
          Moves (S.fund.map (termwise (red O))) ((family S B).fund.map (termwise t)) ((D + d + Fintype.card ι * d) * p) (M * p)) → V.Good D M) ∧
      (∀ i ≤ k, finrank F (MvPolynomial τ F ⧸ Ideal.span (values S B Φ N) ⊔ MvPolynomial.idealOfVars τ F ^ i) ≤
        finrank (ResidueField O) (R ⧸ RingHom.ker V.point ^ i)) ∧
      p ^ n * jetRank (ResidueField O) n u V.Z + finrank F (Submodule.span F Φ) ≤ W ^ n := by
  subst hd
  have := Fact.mk prime
  have two := prime.two_le
  obtain ⟨R, _, _, _, _, ⟨ρ⟩⟩ := exists_reduction (model h) hI
  have (x : MvPolynomial τ F) : ∃ y : order S B O p, (x ∈ order S B O p → y = x) ∧ ρ.point (ρ.π y) = red O x.constantCoeff := by
    by_cases hx : x ∈ order S B O p
    · exact ⟨⟨x, hx⟩, fun _ => rfl, by simp only [ρ.point_eq, red, h.point x hx]; rfl⟩
    · obtain ⟨y, hy⟩ := ρ.onto (algebraMap _ R (red O x.constantCoeff))
      exact ⟨y, by simp [hx, hy]⟩
  choose lift coe_lift point using this
  have hl (x : order S B O p) : lift x = x := Subtype.ext (coe_lift _ x.2)
  obtain ⟨q, q0, hq, eqn⟩ := exists_equations h hl
  let Y := ((family S B).fund.map (termwise lift)).map (PowerSeries.map ρ.π.toRingHom)
  have hY (a b m) : PowerSeries.coeff m (Y a b) = ρ.π (lift (PowerSeries.coeff m ((family S B).fund a b))) := by simp [Y, termwise]
  have Y0 : Y.map (PowerSeries.constantCoeff (R := R)) = 1 := by
    ext a b
    have := hY a b 0
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, Sys.constantCoeff_fund_apply] at this
    simp only [Matrix.map_apply, this, Matrix.one_apply]
    split_ifs
    exacts [(congrArg ρ.π (hl 1)).trans (map_one _), (congrArg ρ.π (hl 0)).trans (map_zero _)]
  obtain ⟨V, hV, hZ, solves⟩ := exists_frame (L := p - 1) (q := q.map (residue O)) prime.ne_zero ρ.point Y0
    (by rw [coeff_map]; exact (q0.map _).ne_zero) (natDegree_map_le.trans hq) (by omega) fun i hi => by
      refine ((eqn i (by nlinarith) ((p - 1) * p) (by nlinarith [Nat.sub_add_cancel prime.pos])).map ρ.π.toRingHom).congr fun a b => ?_
      have : (q.map (algebraMap O _)).map ρ.π.toRingHom = (q.map (residue O)).map (algebraMap _ R) := by
        ext j; simp only [coeff_map]; exact ρ.const _
      simp only [Y, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_hasse, ← polynomial_map_coe, this, sub_self, dvd_zero]
  clear_value Y
  have cut {M} (hM : M < p) := hZ.mono le_rfl (Nat.mul_le_mul_right p (Nat.le_sub_one_of_lt hM))
  refine ⟨R, _, _, ρ.finite le_sup_right, V, hV ▸ ρ.nilpotent le_sup_right, fun i j hij => solves i j (by omega), fun D M M0 hM ind moves => ?_,
    fun i hi => hV ▸ ρ.finrank_le le_sup_right (sup_le_sup_left (Ideal.pow_le_pow_right hi) _) le_sup_right, ?_⟩
  · have e : Y.map (termwise V.point) = S.fund.map (termwise (red O)) := by ext a b m; simp [termwise, hY, hV, point, fund_value]
    refine good_of V Y0 M0 (cut hM) (e ▸ ind) fun t t0 ht => ?_
    rw [e, show Y.map (termwise t) = (family S B).fund.map (termwise fun x => t (ρ.π (lift x))) by ext a b m; simp [termwise, hY]]
    exact moves _ (isTangent h ρ le_sup_right hl point t0 (hV ▸ ht))
  obtain ⟨σ, _, γ, card, lt, ind⟩ := exists_jets (κ := ResidueField O) (cut hu) hN n
  refine card ▸ card_add_le h ρ le_sup_left coe_lift hu hW lt ?_
  convert ind using 3
  simp [jet, PowerSeries.coeff_X_pow_mul', hY, termwise, apply_ite ρ.π]

end PCurvatureTheory.Zero.Antecedent
