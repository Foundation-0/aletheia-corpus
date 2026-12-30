import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top Automorphic Automorphic.Primes
open GeneralLinearForms.RankinSelbergIntegrals (ls)

namespace Rankin
variable {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} {γ : Sys k} {n : ℕ}

theorem euler (h : ∀ v ∉ S, (γ v).card = n ∧ ∀ z ∈ γ v, ‖z‖ = 1) : Euler (tr γ) fun s => exp (∑' p, ls S γ s p) := by
  have b : ∀ v : Pl k, ∀ z ∈ (if v ∈ S then Multiset.replicate n 0 else γ v), ‖z‖ ≤ 1 := fun v z hz => by
    split_ifs at hz with hv
    · simp [Multiset.eq_of_mem_replicate hz]
    · exact ((h v hv).2 z hz).le
  have := FormsAsCovers.Close.euler_of_tempered (k := k) (β := fun v => if v ∈ S then Multiset.replicate n 0 else γ v) (g := tr γ) (d := n) (θ := 0)
    (fun v => by split_ifs with hv; exacts [Multiset.card_replicate _ _, (h v hv).1]) one_pos
    (fun v z hz => by rw [Real.rpow_zero]; exact b v z hz)
    (S.eventually_cofinite_notMem.mono fun v hv => ⟨by rw [ite_eq_right hv]; rfl, b v⟩)
  convert this using 2 with s
  refine congrArg exp (tsum_congr fun p => ?_)
  simp only [ls, AutomorphicGLn.Statement.powerSums, AutomorphicGLn.Statement.size, Weights.Statement.ResidueFieldSize, SatakeSystemBackground.ps, Qp, q, one_mul]
  split_ifs with hv
  · simp
  · rw [cpow_neg, ← div_div, div_eq_mul_inv]
    push_cast
    rfl

theorem residue (h : ∀ v ∉ S, (γ v).card = n ∧ ∀ z ∈ γ v, ‖z‖ = 1) {H : ℂ → ℂ} {u : ℝ} {m : ℕ} (hd : DifferentiableOn ℂ H {s | 0 < s.re})
    (h0 : ∀ s : ℂ, 1 ≤ s.re → H s ≠ 0) (he : IsEuler S (fun v => eulerFactorPolynomial (γ v)) fun s => H s / (s - 1 - u * I) ^ m) (t : ℝ) :
    Residue (tr γ) t (if t = u then m else 0) := by
  obtain ⟨l1, l2⟩ := s_RankinSelbergIntegrals_St_log k S γ
  have l := fun (x : ℝ) (hx : 1 < x) => (l2 x (l1 n 0 x (fun v hv => ⟨(h v hv).1.le, fun z hz => by simp [(h v hv).2 z hz]⟩) (by linarith))).2
  have op : ∀ x : ℝ, IsOpen {s : ℂ | x < s.re} := fun x => isOpen_lt continuous_const continuous_re
  have aA : ∀ s, AnalyticAt ℂ ((· - (1 + u * I)) ^ m : ℂ → ℂ) s := fun s => by fun_prop
  have aH : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ H s := fun s hs => hd.analyticAt ((op 0).mem_nhds hs)
  have aD : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ (fun s => exp (∑' p, ls S γ s p)) s := fun s hs => by
    obtain ⟨x, h1, h2⟩ := exists_between hs
    exact ((l x h1).1.analyticAt ((op x).mem_nhds h2)).cexp'
  have id : Set.EqOn H (fun s => ((· - (1 + u * I)) ^ m : ℂ → ℂ) s * exp (∑' p, ls S γ s p)) {s : ℂ | 1 < s.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 3) (fun s hs => aH s (one_pos.trans hs)) (fun s hs => (aA s).mul (aD s hs))
      (convex_halfSpace_re_gt 1).isPreconnected (by norm_num) ?_
    filter_upwards [(op 2).mem_nhds (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with s hs
    have ne : s - 1 - u * I ≠ 0 := fun e => by
      have := congrArg re e
      simp at this
      linarith
    rw [← (he s hs).unique ((l 2 one_lt_two).2 s hs), Pi.pow_apply, ← sub_sub, mul_div_cancel₀ _ (pow_ne_zero m ne)]
  have oA : analyticOrderAt ((· - (1 + u * I)) ^ m : ℂ → ℂ) (1 + t * I) = ((if t = u then m else 0 : ℕ) : ℕ∞) := by
    split_ifs with e
    · rw [e, analyticOrderAt_centeredMonomial]
    · refine (aA _).analyticOrderAt_eq_zero.2 (pow_ne_zero m fun e' => e ?_)
      simpa [sub_eq_zero] using e'
  have oH : analyticOrderAt H (1 + t * I) = 0 := (aH _ (by simp)).analyticOrderAt_eq_zero.2 (h0 _ (by simp))
  have := (euler h).residue (t := t) (aA _) (by rw [oA]; exact ENat.natCast_ne_top _) (aH _ (by simp)) id
  rw [analyticOrderNatAt, analyticOrderNatAt, oA, oH, ENat.toNat_natCast] at this
  simpa using this

theorem pair {a b : Sys k} (ha : IsUnimodularCuspidalOff S a) (hb : IsUnimodularCuspidalOff S b) : ∃ (u : ℝ) (m : ℕ), (∀ t, Residue (fun v => tr a v * conj (tr b v)) t (if t = u then m else 0)) ∧
    ((m = 1 ∧ EqOff S b (tw a fun v => qs v (u * I))) ∨ (m = 0 ∧ ¬ EqOff S a b)) := by
  obtain ⟨H, u, m, hd, h0, he, h⟩ := s_RankinSelbergIntegrals_St_ok0.g3 k S a b ha.1 hb.1
  obtain ⟨n, -, hn⟩ := (s_RankinSelbergIntegrals_St_ok0.api k).card S a ha.1
  obtain ⟨n', -, hn'⟩ := (s_RankinSelbergIntegrals_St_ok0.api k).card S b hb.1
  refine ⟨u, m, fun t => ?_, h⟩
  rw [← funext (Uniq.trace_tensor_conj a b)]
  refine residue (γ := fun v => ten (a v) (cj b v)) (n := n * n') (fun v hv => ⟨?_, fun z hz => ?_⟩) hd h0 he t
  · rw [Proofs₂.ExactTransfers_c2.card_tensor₂, cj, Multiset.card_map, hn v hv, hn' v hv]
  · simp only [ten, cj, Multiset.mem_bind, Multiset.mem_map] at hz
    obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := hz
    rw [norm_mul, RCLike.norm_conj, ha.2 v hv x hx, hb.2 v hv y hy, one_mul]
end Rankin

theorem s_rankin : St_rankin := by
  intro k _ _ S a b ha hb
  have api := s_RankinSelbergIntegrals_St_ok0.api k
  have q0 : ∀ v : Pl k, (q v : ℂ) ≠ 0 := fun v => ofReal_ne_zero.2 (by have := (numberFieldPlaces_residueCard_holds k).1 v; linarith)
  constructor
  · obtain ⟨u, m, hr, ⟨rfl, h⟩ | ⟨-, h⟩⟩ := Rankin.pair ha ha
    · obtain ⟨n, n0, hn⟩ := api.card S a ha.1
      have : n * u = 0 := (numberFieldPlaces_residueCard_holds k).2.2 S _ fun v hv => by
        have e := congrArg Multiset.prod (h v hv)
        have p0 : (a v).prod ≠ 0 := norm_ne_zero_iff.1 (by rw [(api.nrm S a ha.1 v hv).1]; exact one_ne_zero)
        rw [tw, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, hn v hv, left_eq_mul₀ p0, qs, ← cpow_nat_mul] at e
        rw [qs, ← e]
        push_cast
        ring_nf
      obtain rfl : u = 0 := (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n0.ne')
      exact fun t => by simpa using hr t
    · exact absurd (fun _ _ => rfl) h
  · obtain ⟨u, m, hr, ⟨-, h⟩ | ⟨rfl, -⟩⟩ := Rankin.pair ha hb
    · refine .inr ⟨u, fun v hv => ?_⟩
      have e : qs v (u * I) * osc u v = 1 := by
        have : osc u v = (q v : ℂ) ^ (u * I) := by simp [osc, q, GaussianFoundations.Ideles.pnorm]
        rw [this, qs, ← cpow_add _ _ (q0 v), neg_add_cancel, cpow_zero]
      simp [h v hv, tw, mul_assoc, e]
    · exact .inl fun t => by simpa using hr t

end GeneralLinearForms.Descent
