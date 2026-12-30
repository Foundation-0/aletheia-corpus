import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.LimitPairing

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.DirichletMeans
open GeneralLinearForms.LanglandsGroupStatements.Pair (bd_const bd_add bd_smul bd_sub bounded_mul_conj bd_sum)
open Null

namespace Cone
variable {k : Type} [Field k] [NumberField k]

theorem bd_tr {γ : Sys k} (h : IsWeaklyAutomorphic γ) : Bd (tr γ) := (auxiliary_assembly_step_holds k).tm _ ((was k).tm _ h)

theorem tr_add (γ δ : Sys k) : tr (γ + δ) = tr γ + tr δ := funext fun v => by simp [tr]

theorem proj {M : (Pl k → ℂ) → ℂ} (A : MeanOverPlacesRules M) {x : Pl k → ℂ} (bx : Bd x) (hx : ∀ δ, IsWeaklyAutomorphic δ → ∃ n : ℕ, HasMeanInnerProduct x (tr δ) n) :
    ∃ c, IsWeaklyAutomorphic c ∧ ∀ δ, IsWeaklyAutomorphic δ → HasMeanInnerProduct (x - tr c) (tr δ) 0 := by
  have m := auxiliary_assembly_step_holds k
  have ex : ∃ n, ∃ c, IsWeaklyAutomorphic c ∧ ⌊(P M (x - tr c) (x - tr c)).re⌋₊ = n := ⟨_, 0, ⟨∅, 0, by simp, by simp⟩, rfl⟩
  obtain ⟨c, hc, e⟩ := Nat.find_spec ex
  have bc := bd_sub bx (bd_tr hc)
  have mi : ∀ d, IsWeaklyAutomorphic d → ¬ (P M (x - tr d) (x - tr d)).re + 1 ≤ (P M (x - tr c) (x - tr c)).re := fun d hd h => by
    have h1 := Nat.find_min' ex ⟨d, hd, rfl⟩
    have h2 := Nat.floor_mono h
    rw [Nat.floor_add_one (nonneg A (bd_sub bx (bd_tr hd)))] at h2
    omega
  have cu : ∀ S u, IsUnimodularCuspidalOff S u → HasMeanInnerProduct (x - tr c) (tr u) 0 := fun S u hu => by
    have bu := bd_tr hu.wa
    obtain ⟨n, hn⟩ := hx u hu.wa
    obtain ⟨n', hn'⟩ := (waP k c u hc hu.wa).1
    have h := Pair.sub_l m bx (bd_tr hc) bu hn hn'
    have sq := fun t => sq_add A t bc bu
    simp only [pairing_eq_of_inner A bc bu h, pairing_eq_of_inner A bu bu ((was k).cuspCondition₂ S u hu).2, sub_re, natCast_re, one_re] at sq
    rcases lt_trichotomy n n' with l | l | l
    · obtain ⟨δ, hδ, e⟩ := mem k S u c hu hc fun z => by
        have := Pair.unique (Pair.symm m z) hn'
        rw [map_zero] at this
        have : 0 = n' := by exact_mod_cast this
        omega
      have e' : x - tr δ =ᶠ[cofinite] x - tr c + ((1 : ℝ) : ℂ) • tr u := e.mono fun v hv => by
        simp only [tr, hv, Pi.sub_apply, Pi.add_apply, ofReal_one, one_smul, Multiset.sum_add]
        ring
      refine (mi δ hδ ?_).elim
      have b := bd_sub bx (bd_tr hδ)
      have : (n : ℝ) + 1 ≤ n' := by exact_mod_cast l
      rw [congr A b b e' e', sq]
      linarith
    · simpa [l] using h
    · refine (mi _ (hc.add hu.wa) ?_).elim
      have e' : x - tr (c + u) = x - tr c + ((-1 : ℝ) : ℂ) • tr u := by
        rw [tr_add]; simp [sub_eq_add_neg, add_assoc, add_comm]
      have : (n' : ℝ) + 1 ≤ n := by exact_mod_cast l
      rw [e', sq]
      linarith
  refine ⟨c, hc, fun δ hδ => ?_⟩
  obtain ⟨S, r, u, hu, e⟩ := hδ.fam
  have := Pair.sum_r m Finset.univ (fun i => tr (u i)) (fun _ => 0) bc fun i _ => ⟨bd_tr (hu i).wa, cu S _ (hu i)⟩
  rw [Finset.sum_const_zero] at this
  refine Pair.congr m bc (bd_sum _ _ fun i _ => bd_tr (hu i).wa) .rfl ((ev_notMem S).mono fun v hv => ?_) this
  rw [← match_tr_sum, tr, tr, e v hv, Finset.sum_apply]

end Cone
open Cone

theorem s_cone : St_cone := by
  intro lim nul k _ _ ι I x b η s bx hb hs
  obtain ⟨⟨M₀, h₀⟩, api, uq⟩ := lim k
  have bs := fun j => bd_tr (hs j).1
  have cv : ∀ M, IsLim M → ∀ φ, Bd φ → Tendsto (fun j => P M (tr (s j)) φ) atTop (𝓝 (P M x φ)) := fun M hM φ bφ => by
    have A := api M hM
    have t := (tendsto_finsetSum I fun i hi => nul k M (η i) _ A (hb i hi).2 (bounded_mul_conj (hb i hi).1 bφ)).const_add (P M x φ)
    rw [Finset.sum_const_zero, add_zero] at t
    refine t.congr fun j => ?_
    have bb : ∀ i ∈ I, Bd (η i j * b i) := fun i hi => by
      obtain ⟨⟨D, hD⟩, ⟨C, hC⟩, -⟩ := hb i hi
      exact bounded_of_eventually_norm_le _ (C * D) ((hC j).mono fun v hv => (norm_mul_le _ _).trans (mul_le_mul hv (hD v) (norm_nonneg _) ((norm_nonneg _).trans hv)))
    have e := sum_l A I (fun _ => 1) _ bb bφ
    simp only [one_smul, one_mul] at e
    rw [congr A (bs j) bφ (hs j).2 .rfl, add_l A bx (bd_sum _ _ bb) bφ, e]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg M (funext fun v => ?_))
    simp only [Pi.mul_apply, mul_assoc]
  have hx : ∀ δ, IsWeaklyAutomorphic δ → ∃ n : ℕ, HasMeanInnerProduct x (tr δ) n := fun δ hδ => by
    choose n hn using fun j => (waP k (s j) δ (hs j).1 hδ).1
    have t : ∀ M, IsLim M → Tendsto (fun j => (n j : ℂ)) atTop (𝓝 (P M x (tr δ))) := fun M hM =>
      (cv M hM _ (bd_tr hδ)).congr fun j => pairing_eq_of_inner (api M hM) (bs j) (bd_tr hδ) (hn j)
    obtain ⟨m, hm⟩ := (isometry_ofReal.isClosedEmbedding.comp Nat.isClosedEmbedding_coe_real).isClosed_range.mem_of_tendsto (t M₀ h₀)
      (.of_forall fun j => ⟨n j, rfl⟩)
    exact ⟨m, uq _ _ (bounded_mul_conj bx (bd_tr hδ)) fun M hM => (tendsto_nhds_unique (t M hM) (t M₀ h₀)).trans hm.symm⟩
  obtain ⟨c, hc, h⟩ := proj (api M₀ h₀) bx hx
  have bc := bd_sub bx (bd_tr hc)
  refine ⟨c, hc, uq _ _ (bounded_mul_conj bc bc) fun M hM => ?_⟩
  have z : ∀ δ, IsWeaklyAutomorphic δ → P M (tr δ) (x - tr c) = 0 := fun δ hδ =>
    pairing_eq_of_inner (api M hM) (bd_tr hδ) bc (by simpa using Pair.symm (auxiliary_assembly_step_holds k) (h δ hδ))
  have t := cv M hM _ bc
  simp only [z _ (hs _).1] at t
  have e := sub_l (api M hM) bx (bd_tr hc) bc
  rwa [z c hc, ← tendsto_nhds_unique tendsto_const_nhds t, sub_zero] at e

end GeneralLinearForms.Descent
