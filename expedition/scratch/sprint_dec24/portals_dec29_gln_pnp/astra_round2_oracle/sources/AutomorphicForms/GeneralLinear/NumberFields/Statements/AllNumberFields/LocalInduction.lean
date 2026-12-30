import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Composition

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
open LGroupTensorPower (W)
open WhittakerExponentBound (ind)
open scoped AsaiTensorInduction

namespace Ind
section
variable {Γ X : Type} [Group Γ] [Fintype X] [MulAction Γ X] {n : ℕ}

def B (G : W Γ X n) : Matrix (X × Fin n) (X × Fin n) ℂ := of fun a b => if G.right⁻¹ • a.1 = b.1 then (G.left () a.1).val a.2 b.2 else 0

theorem B_mul (G H : W Γ X n) : B (G * H) = B G * B H := by
  ext a c
  simp only [B, of_apply, WreathCycleRepresentatives.ml, Submonoid.coe_mul, mul_apply, Fintype.sum_prod_type_right, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [mul_smul]

theorem B_one : B (1 : W Γ X n) = 1 := by
  ext a b
  simp [B, one_apply, Prod.ext_iff, ite_and]

theorem B_inv (G : W Γ X n) : B G⁻¹ = star (B G) := by
  ext a b
  have : ∀ y, (G⁻¹.left () y).val = star (G.left () (G.right⁻¹⁻¹ • y)).val := fun y => rfl
  simp only [B, of_apply, this, star_apply, SemidirectProduct.inv_right, inv_inv, inv_smul_eq_iff, eq_comm (a := b.1)]
  split_ifs with h <;> simp [h]

def r : W Γ X n →* UnitaryMatrixGroup₂ (Fintype.card (X × Fin n)) where
  toFun G := ⟨(B G).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm, mem_unitaryGroup_iff.2 (by
    rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose, ← B_inv, ← B_mul, mul_inv_cancel, B_one, submatrix_one_equiv])⟩
  map_one' := Subtype.ext (by simp [B_one])
  map_mul' G H := Subtype.ext (by simp [B_mul])

theorem cont : IsContinuousOnDual (r : W Γ X n →* _) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  have : ∀ x, Continuous fun U : Unit → X → UnitaryMatrixGroup₂ n => (U () x).val := fun _ => by fun_prop
  exact .if_const ((1 : Γ)⁻¹ • ((Fintype.equivFin _).symm i).1 = ((Fintype.equivFin _).symm j).1) ((this _).matrix_elem _ _) continuous_const

theorem tr (G : W Γ X n) (F : X → ℂ) (h : ∀ x, G.right ^ 1 • x = x → cycleEntryTrace G () x 1 = F x) (h' : ∀ x, G.right • x ≠ x → F x = 0) : (r G).val.trace = ∑ x, F x := by
  refine ((Fintype.equivFin _).symm.sum_comp fun a => B G a a).trans ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ => ?_))
  by_cases e : G.right • x = x
  · simp [B, inv_smul_eq_iff, e, ← h x (by rwa [pow_one]), cycleEntryTrace, trace]
  · simp [B, inv_smul_eq_iff, Ne.symm e, h' x e]
end

theorem ps_roots {f : ℕ} (hf : 0 < f) (j : ℕ) (a : Multiset ℂ) : FunctorialLifts₂.ps j (a.bind (Polynomial.nthRoots f)) = f * if f ∣ j then FunctorialLifts₂.ps (j / f) a else 0 := by
  have : ∀ z : ℂ, FunctorialLifts₂.ps j (Polynomial.nthRoots f z) = f * if f ∣ j then z ^ (j / f) else 0 := fun z => by
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hf
    rw [Descent.RootPowerSums.ps_roots hf]
    split_ifs with h
    · rw [← pow_mul, Nat.mul_div_cancel' h]
    · simp
  simp only [FunctorialLifts₂.ps_bind, this, Multiset.sum_map_mul_left]
  split_ifs <;> simp [FunctorialLifts₂.ps]

variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E] [Algebra K E]

theorem sum_emb {Ω : Type} [Field Ω] [CharZero Ω] {u : N →+* Ω} (hu : ∀ t : E →+* Ω, t.comp (algebraMap K E) = u.comp (algebraMap K N) ↔ ∃ x : E →ₐ[K] N, u.comp x.toRingHom = t)
    (F : (E →+* Ω) → ℂ) : ∑ x : E →ₐ[K] N, F (u.comp x.toRingHom) = ∑ t : E →+* Ω with t.comp (algebraMap K E) = u.comp (algebraMap K N), F t :=
  Finset.sum_bij (fun x _ => u.comp x.toRingHom) (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hu _).2 ⟨x, rfl⟩⟩) (fun _ _ _ _ e => AsaiTensorInduction.comp_inj u e)
    (fun t ht => ((hu t).1 (Finset.mem_filter.1 ht).2).imp fun _ e => ⟨Finset.mem_univ _, e⟩) fun _ _ => rfl

theorem cls {n : ℕ} (v : Pl K) (δ : Sys E) (j : ℕ) (H : W Gal(N/K) (E →ₐ[K] N) n) (b : (E →ₐ[K] N) → Pl E)
    (cd : ∀ w : Pl E, w.under (𝓞 K) = v → Nat.card {x : E →ₐ[K] N // b x = w} = w.asIdeal.inertiaDeg (𝓞 K)) (c1 : ∀ x, (b x).under (𝓞 K) = v)
    (c2 : ∀ x, H.right • x = x ↔ (b x).asIdeal.inertiaDeg (𝓞 K) ∣ j)
    (h2 : ∀ (x : E →ₐ[K] N) (k e : ℕ), H.right ^ k • x = x → placeAbsNorm₂ v ^ (j * k) = placeAbsNorm₂ (b x) ^ e → cycleEntryTrace H () x k = FunctorialLifts₂.ps e (δ (b x))) :
    (r H).val.trace = FunctorialLifts₂.ps j (ind E δ v) := by
  obtain ⟨S, hS, -⟩ := s_GodementJacquet_St_fib K E v
  let F : Pl E → ℂ := fun w => if w.asIdeal.inertiaDeg (𝓞 K) ∣ j then FunctorialLifts₂.ps (j / w.asIdeal.inertiaDeg (𝓞 K)) (δ w) else 0
  rw [tr H (fun x => F (b x)) (fun x e => ?_) fun x e => ite_eq_right (mt (c2 x).2 e), ind, show {w : Pl E | w.under (𝓞 K) = v} = ↑S from Set.ext fun w => (hS w).symm,
    finsum_mem_coe_finset, Descent.RootPowerSums.ps_sum, ← Finset.sum_fiberwise_of_maps_to' (t := S) (g := b) fun y _ => (hS _).2 (c1 y)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [ps_roots (AsaiTensorInduction.placeNorm_eq_pow_inertiaDeg w).1, Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, cd w ((hS w).1 hw), nsmul_eq_mul]
  · have d := (c2 x).1 (by rwa [pow_one] at e)
    exact (h2 x 1 _ e (by rw [(AsaiTensorInduction.placeNorm_eq_pow_inertiaDeg (K := K) (b x)).2, c1, ← pow_mul, Nat.mul_div_cancel' d, mul_one])).trans (ite_eq_left d).symm

theorem sat [IsGalois K N] {f : RealIsobaricSum E} {δ : Sys E} (h : Has f δ) (cyc : AsaiTensorInduction.Cyc K N E) (cl : (AsaiTensorInduction.dat K N h).Classes) {Y : RealIsobaricSum K}
    (s : (AsaiTensorInduction.dat K N h).SatLift (r (n := f.rank)) Y) : ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (ind E δ v) := by
  have hu : ∀ᶠ w : Pl E in cofinite, w.asIdeal.ramificationIdx (𝓞 K) = 1 := GeneralLinearForms.Proofs₂.SelbergMembership_all.unr places_over_level_properties
  filter_upwards [cl.ae, ((eventually_cofinite.1 hu).image fun w => w.under (𝓞 K)).eventually_cofinite_notMem] with v g hv
  obtain ⟨Q, rfl⟩ := (s_fr K N).onto v
  obtain ⟨cd, cx⟩ := cyc Q fun w hw => not_not.1 fun e => hv ⟨w, e, hw⟩
  obtain ⟨gd, un⟩ := g Q rfl
  obtain ⟨σ, hσ⟩ := (s_fr K N).ex Q
  obtain ⟨G, hG, -⟩ := cl.ex Q _ 1 σ gd (by rwa [pow_one])
  refine (s Q _ G gd hG _).2 ⟨Mod.ps_inj fun j => ?_, fun τ hτ => by rw [un τ hτ, map_one, map_one]⟩
  have hH := cl.pow Q _ 1 G j hG
  rw [one_mul] at hH
  symm
  rw [FunctorialLifts₂.ps, uni_pow, ← map_pow]
  exact cls _ δ j _ _ cd (fun x => (cx x).1) (fun x => ((cx x).2 _ _ hH.1).2) (hH.2 ())
end Ind

theorem localInduction (M : Model) (P : RealPlace M) (A : ArchFamily) (h : AsaiModelHypotheses M) (_n : P.Natural) (_g : P.Gives A)
    (a : ∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) (fu : Functorial M.fam) (fi : FunctorialInf A)
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] : LocalInduction M.fam A K E := fun δ wa => by
  obtain ⟨f, hf, -⟩ := (h.rules E).1.full δ wa
  obtain ⟨N, _, _, _, _, -, ex, cyc⟩ := s_cyc K E
  obtain ⟨cl, li⟩ := fu K N (AsaiTensorInduction.dat K N hf)
  obtain ⟨Y, γ, hY, -, s, -, -, e⟩ := li _ (Ind.r (n := f.rank)) Ind.cont
  have hY' : Has Y (ind E δ) := ⟨hY.1, Ind.sat hf cyc cl s⟩
  have wa' := ((h.rules K).1.sat Y _ hY').1
  refine ⟨wa', fun p t g hg => ?_, fun τ w => ?_⟩
  · obtain ⟨wγ, l⟩ := (h.rules K).1.sat Y _ hY
    obtain ⟨φ, tφ⟩ := (M.aut K γ).1 wγ
    have tφ' := ((h.rules K).2.2.1.congr _ _ (ind E δ) tφ).2 ((hY.2.and hY'.2).mono fun v b => (l v _ b.1).symm.trans (l v _ b.2))
    obtain ⟨u, rfl, hu⟩ := ex _ t
    obtain ⟨⟨l, hl⟩, e⟩ := e p u
    have v := hl ⟨g, hg⟩
    have fx : ∀ x : E →ₐ[K] N, g ∈ CompletionLanglandsSubgroup (u.comp x.toRingHom) ↔ (l ⟨g, hg⟩).right • x = x := fun x =>
      Subgroup.mem_iInf.trans <| (forall_congr' fun y => (Eq.congr_left (v.1 (x y)).symm).trans u.injective.eq_iff).trans (AlgHom.ext_iff (φ₁ := (l ⟨g, hg⟩).right • x)).symm
    beta_reduce
    rw [h.well K _ _ tφ', ← h.well K _ _ tφ, ← Finset.filter_filter, Finset.sum_filter, ← Ind.sum_emb hu]
    refine (e g _ v).trans (Ind.tr _ _ (fun x c => ?_) fun x c => ite_eq_right (mt (fx x).1 c))
    rw [v.2 () x 1 c, pow_one, ite_eq_left ((fx x).2 (by rwa [pow_one] at c))]
  · by_cases c : Outer w → ComplexEmbedding.IsReal τ
    · obtain ⟨u, rfl, hu⟩ := ex _ τ
      obtain ⟨g, e⟩ := fi K N (AsaiTensorInduction.dat K N hf) _ (Ind.r (n := f.rank)) Y _ Ind.cont hY' s u w
      obtain ⟨G, v⟩ := g c
      rw [← Ind.sum_emb hu]
      refine (e G v).trans (Ind.tr _ _ (fun x c => (v.2 () x 1 c).trans (by rw [pow_one])) fun x c => ?_)
      have k : (ac w).comp (u.comp x.toRingHom) ≠ u.comp x.toRingHom := fun k => c (AlgHom.ext fun y => u.injective ((v.1 (x y)).trans (RingHom.congr_fun k y)))
      unfold ac at k
      split_ifs at k with o
      exacts [(a E).off _ _ _ wa k o, absurd rfl k]
    · obtain ⟨o, c⟩ := not_imp.1 c
      refine ((a K).off _ _ _ wa' c o).trans (Finset.sum_eq_zero fun t ht => ?_).symm
      exact (a E).off _ _ _ wa (fun k => c ((Finset.mem_filter.1 ht).2 ▸ k.comp _)) o

end GeneralLinearForms.MainTheorems₃
