import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction
import AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.Link.Best
open LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

variable {E : Type} [Field E] [NumberField E]

theorem eigenform (g : Form E) (S : Finset (Pl E)) (a : Sys E) (h : Par g S a) :
    ∃ x : (m : ℕ) × FormsOfAllRanks.Statement.Eigenform (m + 1) E, x.2.S = S ∧ ∀ v ∉ S, FormsAsCovers.Statement.params x.2 v = a v := by
  obtain ⟨n, hn, φ, c⟩ := g
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : ∀ v, ∃ α : Fin (m + 1) → ℂ, v ∉ S → Finset.univ.val.map α = a v := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h' => absurd hv h'⟩
    · exact (exists_list _ (h v hv).1).imp fun _ e _ => e
  choose α hα using this
  exact ⟨⟨m, φ, S, α, isCuspK_iff.1 (isCuspK_of_isCuspForm c), fun v hv => Main.SatakeParameterComparison.hasSatake (hα v hv ▸ h v hv)⟩, rfl, hα⟩

theorem under {v : Pl E} {p : Pl ℚ} {j : ℕ} (h : Weights.Statement.ResidueFieldSize v = Weights.Statement.ResidueFieldSize p ^ j) :
    v.under (𝓞 ℚ) = p ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = j := by
  obtain ⟨e, d⟩ := (s_RecurrencesAndSeparation_St_pt ℚ E).2.1 v
  have e' : Weights.Statement.ResidueFieldSize (v.under (𝓞 ℚ)) ^ v.asIdeal.inertiaDeg (𝓞 ℚ) = Weights.Statement.ResidueFieldSize p ^ j := e.symm.trans h
  have p1 := R.IndP.prime_placeNorm_rat (v.under (𝓞 ℚ))
  have p2 := R.IndP.prime_placeNorm_rat p
  have n : Weights.Statement.ResidueFieldSize (v.under (𝓞 ℚ)) = Weights.Statement.ResidueFieldSize p :=
    (Nat.prime_dvd_prime_iff_eq p1 p2).1 (p1.dvd_of_dvd_pow (e' ▸ dvd_pow_self _ d.ne'))
  refine ⟨Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext ((R.IndP.placeNorm_rat_eq_prime _).symm.trans (n.trans (R.IndP.placeNorm_rat_eq_prime _)))), ?_⟩
  rw [n] at e'
  exact Nat.pow_right_injective p2.two_le e'

theorem baseChange_of_C6 (h : BaseChangeExists ℚ E) : FormsAsCovers.Statement.BaseChange E := by
  intro n hn f
  obtain ⟨g, hg⟩ := (s_eig ℚ).2 n hn (ofReleaseK f)
  obtain ⟨Y, -, hU, hY, -⟩ := h g
  obtain ⟨S, o⟩ := (numberFieldPlaces_aux_holds ℚ E).1 f.S
  have : ∀ w : Pl E, ∃ b : Fin Y.r → Multiset ℂ, w ∉ S → (∀ i, Sat w (Y.f i).φ (b i)) ∧
      (FormsAsCovers.Statement.params f (w.under (𝓞 ℚ))).map (· ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) = ∑ i, b i := fun w => by
    by_cases hw : w ∈ S
    · exact ⟨0, fun h' => absurd hw h'⟩
    · exact ((Proofs₂.SelbergMembership_prod.sat_iff_exists_sum_of_unitary Y hU w _).1 (hY w _ (hg _ fun c => hw ((o w).2 c)))).imp fun _ e _ => e
  choose b hb using this
  choose x hS hx using fun i => eigenform (Y.f i) S (b · i) fun w hw => (hb w hw).1 i
  refine ⟨Finset.univ.val.map x, fun p hp v j e => ?_⟩
  obtain ⟨rfl, rfl⟩ := under e
  have hv : v ∉ S := fun c => hp ((o v).1 c)
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
    rwa [hS]
  · rw [(hb v hv).2, Multiset.bind_map, Multiset.bind_congr fun i _ => hx i v hv]
    rfl

end GeneralLinearForms.Link.Best
