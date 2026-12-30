import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Composition

open NumberField Filter RamanujanSelberg
open QuaternionForms (WeilGroup)
open scoped Classical

namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top

theorem ae_of_fam (M : Model) (h : AsaiModelHypotheses M) {E : Type} [Field E] [NumberField E] {γ δ : Sys E} (wa : IsWeaklyAutomorphic γ) (wa' : IsWeaklyAutomorphic δ)
    (e : ∀ (p : Nat.Primes) (t : E →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, M.fam t γ g = M.fam t δ g) : γ =ᶠ[cofinite] δ := by
  obtain ⟨Y, hY, -⟩ := (h.rules E).1.full γ wa
  obtain ⟨Y', hY', -⟩ := (h.rules E).1.full δ wa'
  obtain ⟨_, u⟩ := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr E).tm γ wa
  obtain ⟨_, u'⟩ := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr E).tm δ wa'
  filter_upwards [hY.2, hY'.2, u, u'] with w s s' ⟨_, n⟩ ⟨_, n'⟩
  obtain ⟨p, t, ht⟩ := (h.named E).1 w
  obtain ⟨g, hg, dg⟩ := (((h.named E).2 p t).2 w ht).1.2
  refine vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (fun h => by simpa using n 0 h) fun h => by simpa using n' 0 h) fun j _ => ?_
  have dj : WeilGroup.deg (g ^ j).1 = primeDegreeK w * j := by simp [← dg, WeilGroup.deg, mul_comm]
  exact (h.good E Y γ hY p t w _ ht s _ (pow_mem hg j) j dj).symm.trans <| (e p t _ (pow_mem hg j)).trans <| h.good E Y' δ hY' p t w _ ht s' _ (pow_mem hg j) j dj

theorem localBaseChange (M : Model) (P : RealPlace M) (A : ArchFamily) (h : AsaiModelHypotheses M) (n : P.Natural) (g : P.Gives A)
    (_a : ∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) (_fu : Functorial M.fam) (_fi : FunctorialInf A)
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] : LocalBaseChange M.fam A K E := fun γ wa => by
  unfold RealPlace.Gives at g
  beta_reduce at g
  obtain ⟨wr, fin⟩ := h.base K E γ wa
  refine ⟨wr, fin, fun τ w o => ?_⟩
  have r := h.rules
  obtain ⟨φ, tφ⟩ := (M.aut K γ).1 wa
  obtain ⟨d, c⟩ := tφ.1
  obtain ⟨y, hy⟩ := ((r K).2.2.2 ⟨2, Nat.prime_two⟩).1.ex (((M.e _).comp (M.ε E)).comp (algebraMap K E))
  have hy : ∀ a, M.gal y (M.ε K a) = M.ε E (algebraMap K E a) := fun a => (M.e _).injective (hy a)
  have m : ∀ u ∈ M.H E, y⁻¹ * u * y ∈ M.H K := fun u hu => (M.mem K _).2 fun a => by
    simp only [map_mul, AlgEquiv.mul_apply, hy, (M.mem E u).1 hu]
    simp [← hy]
  have c' : Automorphic.IsChar d fun u : M.H E => φ ⟨_, m u u.2⟩ := c.comp (((MulAut.conj y).symm.toMonoidHom.comp (M.H E).subtype).codRestrict _ fun u => m u u.2)
    (Continuous.subtype_mk (show Continuous fun u : M.H E => y⁻¹ * u * y by fun_prop) _)
  have ext : ∀ x z, x⁻¹ * z * x ∈ M.H E → Automorphic.Curve.extend (⟨_, c'.continuous⟩ : C(M.H E, ℂ)) (x⁻¹ * z * x) = Automorphic.Curve.extend φ ((x * y)⁻¹ * z * (x * y)) := fun x z u => by
    rw [show (x * y)⁻¹ * z * (x * y) = y⁻¹ * (x⁻¹ * z * x) * y by group]
    simp only [Automorphic.Curve.extend, u, m _ u, dite_true, ContinuousMap.coe_mk]
  obtain ⟨δ, tδ⟩ := M.sys E ⟨_, c'.continuous⟩ d c'
  have tr := ((r E).2.2.1.congr _ _ _ tδ).2 <| ae_of_fam M h ((M.aut E δ).2 ⟨_, tδ⟩) wr fun p t k hk => by
    obtain ⟨x, hx⟩ := ((r E).2.2.2 p).1.ex t
    rw [fin p t k hk, h.well E _ _ tδ, h.well K _ _ tφ, ((r E).2.2.2 p).1.eq x t _ k hx tδ.1.choose_spec.map_conj,
      ((r K).2.2.2 p).1.eq (x * y) _ _ k (fun a => by simpa [hy] using hx _) c.map_conj, ext _ _ ((((r E).2.2.2 p).1.mem x t k hx).2 hk)]
  obtain ⟨z, rfl⟩ := (P.b E).surjective τ
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
  have e : (ac w).comp (P.b E z) = P.b E z := by
    unfold ac
    split_ifs with c
    exacts [o c, rfl]
  beta_reduce
  rw [n.comp K E (algebraMap K E) z (z * y) fun a => by rw [map_mul, AlgEquiv.mul_apply, hy], g _ _ _ tr, g _ _ _ tφ]
  exact ext _ _ (mul_assoc z⁻¹ _ z ▸ QuotientGroup.eq.1 ((P.b E).injective ((n.act ..).trans e).symm))

end GeneralLinearForms.MainTheorems₃
