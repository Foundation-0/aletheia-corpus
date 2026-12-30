import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Composition
import GaussianModel.RankTwo.BaseField.Existence.Takagi.Frobenius

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical Pointwise

namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted ModelCorollaries.Statement

theorem jordan {G : Type} [Group G] [Finite G] (H : Subgroup G) (h : ∀ g, ∃ τ, τ⁻¹ * g * τ ∈ H) : H = ⊤ := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient G (G ⧸ H))
  have b := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (G ⧸ H)
  have o : Fintype.card (MulAction.orbitRel.Quotient G (G ⧸ H)) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.2 ((MulAction.pretransitive_iff_subsingleton_quotient G (G ⧸ H)).1 inferInstance)
  have p : ∀ g : G, 1 ≤ Fintype.card (MulAction.fixedBy (G ⧸ H) g) := fun g =>
    have ⟨τ, m⟩ := h g
    Fintype.card_pos_iff.2 ⟨⟨τ, (QuotientGroup.eq.2 (by rwa [mul_assoc] at m) : (τ : G ⧸ H) = (g * τ : G)).symm⟩⟩
  by_contra n
  obtain ⟨x, hx⟩ := not_forall.1 (mt (Subgroup.eq_top_iff' H).2 n)
  have q : 1 < Fintype.card (MulAction.fixedBy (G ⧸ H) (1 : G)) := Fintype.one_lt_card_iff.2
    ⟨⟨(1 : G), one_smul G _⟩, ⟨x, one_smul G _⟩, fun e => hx (by simpa using QuotientGroup.eq.1 (Subtype.ext_iff.1 e))⟩
  have := (Finset.sum_lt_sum (fun g _ => p g) ⟨1, Finset.mem_univ _, q⟩).trans_le (b.trans_le (Nat.mul_le_mul_right _ o))
  simp at this

variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N]

theorem isFr {v : Pl K} {σ : Gal(N/K)} (h : ModelCorollaries.Statement.IsArtin v σ) : ∃ Q : Pl N, Q.under (𝓞 K) = v ∧ IsFr Q (Ideal.absNorm v.asIdeal) σ :=
  have ⟨w, p, o, f⟩ := h
  ⟨⟨w, p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot w⟩, IsDedekindDomain.HeightOneSpectrum.ext o.over.symm, f⟩

theorem eq_top (H : Subgroup Gal(N/K)) (h : ∀ᶠ v : Pl K in cofinite, ∃ σ ∈ H, ModelCorollaries.Statement.IsArtin v σ) : H = ⊤ := jordan H fun g => by
  have f := eventually_cofinite.1 (h.and (s_fr K N).unr)
  have z : 0 < ∏ v ∈ f.toFinset, Ideal.absNorm v.asIdeal := Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  obtain ⟨P, ⟨m, p, fr⟩, a⟩ := ((Takagi.chebotarev g).and_eventually (Takagi.tendsto_under.eventually (Takagi.eventually_away (K := K) z))).exists
  let W : Pl N := ⟨P, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField N)⟩
  obtain ⟨⟨σ, hσ, s⟩, u⟩ := not_not.1 fun n =>
    p.coprime_iff_not_dvd.1 a (Finset.dvd_prod_of_mem (fun v : Pl K => Ideal.absNorm v.asIdeal) (a := W.under (𝓞 K)) (f.mem_toFinset.2 n))
  obtain ⟨Q, e, s⟩ := isFr s
  have := Q.isPrime
  obtain ⟨τ, t⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 N) Gal(N/K) Q.asIdeal P (congrArg (·.asIdeal) e)
  have c := IsArithFrobAt.conj (R := 𝓞 K) (Q := Q.asIdeal) (σ := σ) (by rw [← e] at s; exact s) τ
  rw [← t] at c
  refine ⟨τ, ?_⟩
  rw [mul_inv_eq_one.1 (u W rfl _ ((s_fr K N).div W _ _ _ fr c))]
  simpa [mul_assoc] using hσ

theorem cuspidal (t : AdelicTransferComparison.Transfers) (pot : Descent.Potential) (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N]
    (d : ℕ) (r : Gal(N/K) →* UnitaryMatrixGroup₂ d) (Y : RealIsobaricSum K) (γ : Sys K) (hY : Has Y γ) (fit : ∀ᶠ v in cofinite, Fits r v (γ v))
    (irr : LanglandsGroupStatements.IsIrreducible fun σ => Unitary.toUnits (r σ)) (hd : 0 < d) : Y.r = 1 := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, C, a⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨⟨Λ⟩, g⟩ := (corollaries t pot K).group L Θ Z C h a
  obtain ⟨⟨φ, p⟩, g⟩ := (g Λ).2.2 0 Fin.elim0 N
  let ρ : LGroup (E := K) Fin.elim0 N →ₜ* GL (Fin d) ℂ := .comp ⟨Unitary.toUnits.comp r, continuous_of_discreteTopology⟩ (.snd ..)
  have f := eventually_cofinite.1 hY.2
  have : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, v ∉ f.toFinset → (∀ i, Sat v (Y.f i).φ (b i)) ∧ γ v = ∑ i, b i := fun v => by
    by_cases s : Y.HasIsobaricSatakeParameters v (γ v)
    · exact s.imp fun b e _ => ⟨e.1, by simpa [hY.1 _] using e.2⟩
    · exact ⟨0, fun n => absurd (f.mem_toFinset.2 s) n⟩
  choose b hb using this
  choose x _ hx using fun i => Best.eigenform (Y.f i) f.toFinset (b · i) fun w hw => (hb w hw).1 i
  let l : Multiset (CuspFormAnyRank K) := Finset.univ.val.map fun i => ⟨_, Nat.succ_pos _, (x i).2⟩
  have e : ∀ᶠ v in cofinite, ∀ c, IsClass v c → (ρ c).val.charpoly.roots = l.bind (·.params v) := by
    filter_upwards [fit, f.toFinset.eventually_cofinite_notMem] with v fv hv c k
    obtain ⟨Q, e, s⟩ := isFr k.2
    refine ((fv Q e _).2 s).trans ((hb v hv).2.trans ?_)
    rw [Multiset.bind_map]
    exact (Multiset.bind_congr fun i _ => hx i v hv).symm
  have rk : (l.map CuspFormAnyRank.n).sum = d := by
    obtain ⟨v, ⟨⟨u, hu⟩, k⟩, e⟩ := (p.2.and e).exists
    rw [← uni_card (r (φ u).2), show (r (φ u).2).val.charpoly.roots = _ from e _ (k u hu), Multiset.card_bind]
    exact congrArg _ (Multiset.map_congr rfl fun c _ => by simp [CuspFormAnyRank.params])
  have top := eq_top ((MonoidHom.snd ..).comp φ.toMonoidHom).range (p.2.mono fun v ⟨⟨u, hu⟩, k⟩ => ⟨_, ⟨u, rfl⟩, (k u hu).2⟩)
  simpa [l] using (((g φ p).1 d ρ).2 l ⟨rk, e⟩).2 ⟨hd, fun V s => irr V fun σ => by
    obtain ⟨u, rfl⟩ := MonoidHom.range_eq_top.1 top σ
    exact s u⟩

end GeneralLinearForms.MainTheorems₃
