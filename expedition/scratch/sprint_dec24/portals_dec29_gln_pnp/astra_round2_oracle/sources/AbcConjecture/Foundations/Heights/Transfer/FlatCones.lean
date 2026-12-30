module

public import AbcConjecture.Foundations.Heights.Transfer.Reduction
public import AbcConjecture.Foundations.Heights.Variables.Shear
import AbcConjecture.Foundations.Heights.ZetaClasses.TameLift

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone ZetaClasses
namespace Setup
variable {R : Regime} (S : Setup R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem hat_near [DecidableEq σ] {Z : σ → IntVariableSeq} {E E'} (h : R.Hat Z E) (h' : R.Hat Z E') (a) :
    S.Near (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have both := S.isZeta.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact near_of_eventuallyEq (both.mono fun p hp => (zeta_zero hp.1 hp.2.1).trans (zeta_zero hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((near_of_eventuallyEq (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (near_box ha hb)).trans
      (near_of_eventuallyEq (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((near_of_eventuallyEq (both.mono fun p hp => zeta_single hp.1 hp.2.1 q t)).trans
      (hat_near_unit (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (near_of_eventuallyEq (both.mono fun p hp => (zeta_single hp.1 hp.2.2 q t).symm))

private theorem red_mv [DecidableEq σ] {Z : σ → IntVariableSeq} {E} (hE : R.Hat Z E) {x : S.X} {a}
    (h : S.Red x fun p => S.ζ p (E p) a) (g : GroupSeq) :
    S.Red (g • x) fun p => S.ζ p (fun α => variableMap₂ (g p.1) (E p α)) a :=
  (h.mv g).congr (near_of_eventuallyEq ((S.isZeta.and hE.1).mono fun p hp => hp.1.equi _ a (g p.1) hp.2))

theorem exists_zeta {Z : IntVariableSeq} {z} (h : R.HasSize Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.sz z ∧
    ∀ E, R.Hat (fun _ : Unit => Z) E → S.Red x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, near⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := exists_class adm hat.1 near
  obtain ⟨g, hg⟩ := Regime.match_sameLaw hL.1 h.1 (Regime.Config.sameLaw hL h)
  refine ⟨g • x, (S.D_g g x).trans_le ((S.D_le_ht rep).trans height), fun E hE => ?_⟩
  exact (S.red_mv hat ⟨y, rep, near⟩ g).congr (S.hat_near ((hat.smul hL.1 g).aeq hg) hE _)

private theorem exists_red [DecidableEq σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.HasSize (Z α) (z α)) {E} (hE : R.Hat Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.sz (z q.1)) ∧ S.Red x fun p => S.ζ p (E p) a := by
  have both := S.isZeta.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, red_zero.congr (near_of_eventuallyEq (both.mono fun p hp => (zeta_zero hp.1 hp.2).symm))⟩
    simpa using (S.D_smul 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, rx⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.D_box x y).trans ((add_le_add hx hy).trans_eq ?_),
      (rx.box ry).congr (near_of_eventuallyEq (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, rx⟩ := S.exists_zeta (h q.1) q.2
    refine ⟨t • x, ?_, ((rx _ (hE.comp (only q.1))).smul t).congr (near_of_eventuallyEq (both.mono fun p hp => ?_))⟩
    · rw [S.D_smul, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← zeta_single hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem loc_of_size {Z : σ → IntVariableSeq} (h : ∀ α, ∃ z, R.HasSize (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem K_red [DecidableEq σ] {Z : σ → IntVariableSeq} (h : ∀ α, ∃ z, R.HasSize (Z α) z) {E} (hE : R.Hat Z E) (a) :
    S.Red (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.exists_red (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', hE', red⟩ := good.2.choose_spec
    exact red.congr (S.hat_near (hat_congr_inst _ _ hE') hE a)
  · exact absurd ⟨loc_of_size h, x, E, hat_congr_inst _ _ hE, hx⟩ good

private theorem K_eq_zero {Z : σ → IntVariableSeq} (hi : ¬ R.IndepRes Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@Regime.Hat.indepRes _ _ _ (_) _ _ hE l)

theorem K_flat [DecidableEq σ] (Z : σ → IntVariableSeq) (h : ∀ α, ∃ z, R.HasSize (Z α) z) (hi : R.IndepRes Z) :
    ∃ c : FlatChart S.X (σ × Fin R.n) (gram σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := Regime.exists_hat (loc_of_size h) hi
  have both := S.isZeta.and hE.1
  have red := S.K_red h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (near_of_eventuallyEq (both.mono fun p hp => hp.1.add _ a b hp.2))).unique
      ((red a).box (red b))
  · exact ((red _).congr (near_of_eventuallyEq (both.mono fun p hp => hp.1.smul _ t a hp.2))).unique ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendsto_inner_of_reduces (red b)) (tendsto_inner_zeta_gram hE.1 a b)
theorem K_sub (Z : σ → IntVariableSeq) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.HasSize (Z α) z)
    (hi : R.IndepRes Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := Regime.exists_hat (loc_of_size h) hi
  exact ((S.K_red h hE a).congr (near_of_eventuallyEq ((S.isZeta.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).unique (S.K_red (fun β => h (e β)) (hE.comp e) _)
theorem K_g (Z : σ → IntVariableSeq) (g : GroupSeq) (a) (h : ∀ α, ∃ z, R.HasSize (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.HasSize (g • Z α) z := fun α => (h α).imp fun z hz => Regime.Config.smul hz g
  by_cases hi : R.IndepRes Z
  · obtain ⟨E, hE⟩ := Regime.exists_hat (loc_of_size h) hi
    exact (S.red_mv hE (S.K_red h hE a) g).unique (S.K_red h' (hE.smul (loc_of_size h) g) a)
  · rw [S.K_eq_zero hi, S.K_eq_zero fun hi' => hi
      (hi'.of_sameLaw (loc_of_size h') (loc_of_size h) (Regime.sameLaw_smul (loc_of_size h) g))]
    have zero : S.ultralimitSMul g 0 = 0 := by simpa only [HCone.zero_smul'] using S.ultralimitSMul_smul g 0 0
    exact Subtype.ext zero
theorem K_almostEq (Z Z' : σ → IntVariableSeq) (a) (h : ∀ α, ∃ z, R.HasSize (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.AlmostEqual (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.HasSize (Z' α) z := fun α => (h α).imp fun z hz =>
    Regime.Config.of_sameLaw hz (fun _ => l α) (Regime.sameLaw_of_forall_aeq hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.IndepRes Z
  · obtain ⟨E, hE⟩ := Regime.exists_hat (loc_of_size h) hi
    exact (S.K_red h hE a).unique (S.K_red h' (hE.aeq e) a)
  · rw [S.K_eq_zero hi, S.K_eq_zero fun hi' => hi
      (hi'.of_sameLaw l (loc_of_size h) (Regime.sameLaw_of_forall_aeq (loc_of_size h) l e).symm)]
theorem K_shear [DecidableEq σ] (Z : σ → IntVariableSeq) (α γ : σ) (β χ : IntegerSeq) (a) (hne : α ≠ γ)
    (h : ∀ α, ∃ z, R.HasSize (Z α) z) (hi : R.IndepRes Z) (hβ : R.Exp β) (_hχ : R.Exp χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.HasSize (β • Z α + χ • Z γ) z)
    (hl : ∀ l, lev (fun j => a (α, j)) l ≤ lev (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := Regime.exists_hat (loc_of_size h) hi
  have h' : ∀ δ, ∃ z, R.HasSize (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.K_red h' (hE.shear hne hβ h0) a).congr (near_of_eventuallyEq ?_)).unique (S.K_red h hE a)
  filter_upwards [S.isZeta, hE.1, ShearDivision.mostPrimes_isUnit hβ h0] with p hζ hu unit using hζ.shear _ a α γ _ _ hne unit hu hl
theorem D_K (Z : IntVariableSeq) (z) (a : Fin R.n → ℝ≥0) (h : R.HasSize Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ mass R.n S.κ a * R.sz z := by
  obtain ⟨E, hE⟩ := Regime.exists_hat h.1 (Regime.Config.indepRes' h)
  obtain ⟨x, hx, red⟩ := S.exists_red (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.K_red (fun _ => ⟨z, h⟩) hE _).unique red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, mass, Finset.sum_mul, mul_assoc]
end Setup

end AbcFoundations.Heights
