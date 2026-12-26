/- Reading edition
Constructs valuation subrings, uniformizers, and local subfields on the ultraproduct from
sequences of places, defines an outer place mass, and proves its measure-like properties
and height comparison bounds.
-/

import P.AdditionalResults.O.OrbitHeightsInUltraproducts
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section

namespace InfiniteDepthScaling
variable (σ : InfiniteDepthScaling) {ι : Type} [Fintype ι]
def asymptoticallyBoundedPoints : Type := {q : σ.I → NontrivialValuationSubring // ∀ N : ℕ, 0 < N → ∀ᶠ i in σ.U, (q i).v N = 1}
def placeSubring2 (q : σ.asymptoticallyBoundedPoints) : ValuationSubring σ.Q := (σ.exists_val_subring_of_finite_places q.1).choose
theorem placeSubring_over (q : σ.asymptoticallyBoundedPoints) : Over Qbar (σ.placeSubring2 q) := (σ.exists_val_subring_of_finite_places q.1).choose_spec.1
theorem placeSubring_valuation_le_iff (q : σ.asymptoticallyBoundedPoints) (x y : σ.Q) : (σ.placeSubring2 q).valuation x ≤ (σ.placeSubring2 q).valuation y ↔
    ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ (q.1 i).v (σ.rep y i) := ((σ.exists_val_subring_of_finite_places q.1).choose_spec.2 x y).trans ⟨fun ⟨N, hN, h⟩ =>
    (h.and (q.2 N hN)).mono fun i h => by simpa [h.2] using h.1, fun h => ⟨1, one_pos, by simpa using h⟩⟩
theorem placeSubring_valuation_iff (q : σ.asymptoticallyBoundedPoints) (x : σ.Q) : ((σ.placeSubring2 q).valuation x = 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) = 1) ∧
    ((σ.placeSubring2 q).valuation x < 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) < 1) ∧
    (x ∈ σ.placeSubring2 q ↔ ∀ᶠ i in σ.U, σ.rep x i ∈ (q.1 i).1) := by
  have h1 : (σ.placeSubring2 q).valuation x ≤ 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ 1 := by
    rw [← map_one (σ.placeSubring2 q).valuation, placeSubring_valuation_le_iff]
    exact eventually_congr (σ.eventually_rep_one.mono fun i h => by rw [h, map_one])
  have h2 : 1 ≤ (σ.placeSubring2 q).valuation x ↔ ∀ᶠ i in σ.U, 1 ≤ (q.1 i).v (σ.rep x i) := by
    rw [← map_one (σ.placeSubring2 q).valuation, placeSubring_valuation_le_iff]
    exact eventually_congr (σ.eventually_rep_one.mono fun i h => by rw [h, map_one])
  refine ⟨by simp only [le_antisymm_iff, eventually_and, h1, h2], by simp only [← not_le, h2, Ultrafilter.eventually_not], ?_⟩
  simpa only [ValuationSubring.valuation_le_one_iff] using h1
theorem exists_maxValuation_eq_eventually (q : σ.asymptoticallyBoundedPoints) (a : ι → σ.Q) : ∃ x, maxValuation2 (σ.placeSubring2 q) a = (σ.placeSubring2 q).valuation x ∧
    ∀ᶠ i in σ.U, maxValuation2 (q.1 i).1 (fun j => σ.rep (a j) i) = (q.1 i).v (σ.rep x i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp [maxValuation2]; rfl, σ.zero_represents_zero.mono fun i h => by simp [maxValuation2, h]; rfl⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => (σ.placeSubring2 q).valuation (a j)
  exact ⟨a j, le_antisymm (Finset.sup_le fun j _ => hj j)
    (Finset.le_sup (f := fun j => (σ.placeSubring2 q).valuation (a j)) (Finset.mem_univ j)),
    (eventually_all.2 fun j' => (σ.placeSubring_valuation_le_iff q _ _).1 (hj j')).mono fun i h => le_antisymm (Finset.sup_le fun j _ => h j)
      (Finset.le_sup (f := fun j => (q.1 i).v (σ.rep (a j) i)) (Finset.mem_univ j))⟩
theorem maxValuation_le_mul_iff {ι' : Type} [Fintype ι'] (q : σ.asymptoticallyBoundedPoints) (a : ι → σ.Q) (b : ι' → σ.Q) (x : σ.Q) :
    maxValuation2 (σ.placeSubring2 q) a ≤ (σ.placeSubring2 q).valuation x * maxValuation2 (σ.placeSubring2 q) b ↔ ∀ᶠ i in σ.U,
      maxValuation2 (q.1 i).1 (fun j => σ.rep (a j) i) ≤ (q.1 i).v (σ.rep x i) * maxValuation2 (q.1 i).1 fun j => σ.rep (b j) i := by
  obtain ⟨a', h1, h2⟩ := σ.exists_maxValuation_eq_eventually q a
  obtain ⟨b', h3, h4⟩ := σ.exists_maxValuation_eq_eventually q b
  rw [h1, h3, ← map_mul, placeSubring_valuation_le_iff]
  exact eventually_congr ((h2.and (h4.and (σ.represents_real_smul x b'))).mono fun i h => by rw [h.1, h.2.1, h.2.2, map_mul])
def uniformizer7 (q : σ.asymptoticallyBoundedPoints) : σ.Q := ((fun i => ((q.1 i).residuePrime2 : Qbar) : σ.I → Qbar) : σ.Q)
theorem exists_localSubfield (q : σ.asymptoticallyBoundedPoints) : ∃ E : IntermediateField Qbar σ.Q, ∀ a, a ∈ E ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).UniformResiduesBelowDepth := ⟨{
    carrier := {a | ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).UniformResiduesBelowDepth}
    mul_mem' := fun {a b} ha hb => ((σ.represents_real_smul a b).and (Eventually.and ha hb)).mono fun i h => h.1 ▸ mul_mem h.2.1 h.2.2
    add_mem' := fun {a b} ha hb => ((σ.eventually_rep_field_ops a b 0 0).and (Eventually.and ha hb)).mono fun i h =>
      h.1.1 ▸ add_mem h.2.1 h.2.2
    algebraMap_mem' := fun c => (exists_mem_subfield_away_from c).elim fun N hN => ((σ.eventually_rep_field_ops 0 0 c 0).and (q.2 N hN.1)).mono fun i h =>
      h.1.2.2.2.2.1.symm ▸ hN.2 _ h.2
    inv_mem' := fun a ha => ((σ.eventually_rep_field_ops a a 0 0).and ha).mono fun i h => h.1.2.2.1 ▸ inv_mem h.2 }, fun _ => Iff.rfl⟩
def localSubfield (q : σ.asymptoticallyBoundedPoints) : IntermediateField Qbar σ.Q := (σ.exists_localSubfield q).choose
theorem mem_localSubfield_iff (q : σ.asymptoticallyBoundedPoints) (a) : a ∈ σ.localSubfield q ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).UniformResiduesBelowDepth := (σ.exists_localSubfield q).choose_spec a
def placeMass (s : Set σ.asymptoticallyBoundedPoints) : ℝ≥0∞ :=
  ⨅ (T : σ.I → Set NontrivialValuationSubring) (_ : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i), σ.scaledUltralimit fun i => outerMass (T i)
theorem placeMass_le_of_cover {s : Set σ.asymptoticallyBoundedPoints} (T : σ.I → Set NontrivialValuationSubring) (h : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i) :
    σ.placeMass s ≤ σ.scaledUltralimit fun i => outerMass (T i) := iInf₂_le T h
theorem le_placeMass_of_cover {s : Set σ.asymptoticallyBoundedPoints} (T : σ.I → Set NontrivialValuationSubring) (h : ∀ q : σ.asymptoticallyBoundedPoints, (∀ᶠ i in σ.U, q.1 i ∈ T i) → q ∈ s) :
    (σ.scaledUltralimit fun i => outerMass (T i)) ≤ σ.placeMass s := by
  refine le_iInf₂ fun T' hT' => ?_
  by_cases e : ∀ n : ℕ, ∀ᶠ i in σ.U, ∃ O : NontrivialValuationSubring, O ∈ T i ∧ O ∉ T' i ∧ ∀ N : ℕ, 0 < N → N ≤ n → O.v N = 1
  · obtain ⟨q, hq⟩ := σ.diagonal2 _ (fun n n' i O l h => ⟨h.1, h.2.1, fun N h0 hN => h.2.2 N h0 (hN.trans l)⟩) e
    obtain ⟨i, h1, h2⟩ := ((hq 0).and (hT' _ (h ⟨q, fun N hN => (hq N).mono fun i h => h.2.2 N hN le_rfl⟩
      ((hq 0).mono fun i h => h.1)))).exists
    exact (h1.2.1 h2).elim
  obtain ⟨n, hn⟩ := not_forall.1 e
  refine (σ.scaled_ultralimit_le_of_eventually (g := fun i => outerMass (T' i) + outerMass {O | O.v (n.factorial : Qbar) ≠ 1})
    ((Ultrafilter.eventually_not.2 hn).mono fun i h => (placeMeasure_mono fun O hO => ?_).trans (placeMeasure_union_le _ _))).trans_eq ?_
  · refine or_iff_not_imp_left.2 fun h' e => h ⟨O, hO, h', fun N h0 hN => ?_⟩
    exact ((O.1.valuation_le_one_iff _).2 (natCast_mem _ N)).eq_or_lt.resolve_right fun l =>
      ((O.residue_prime_and_dvd_iff.2 _).2 (((O.residue_prime_and_dvd_iff.2 N).1 l).trans (Nat.dvd_factorial h0 hN))).ne e
  · rw [scaled_ultralimit_add2, σ.scaled_ultralimit_const_eq_zero (placeMeasure_badPrimes_ne_top n.factorial_pos), add_zero]
theorem placeMass_empty : σ.placeMass ∅ = 0 := le_zero_iff.1 ((σ.placeMass_le_of_cover (fun _ => ∅) fun _ h => h.elim).trans_eq
  (by rw [placeMeasure_empty]; exact σ.scaled_ultralimit_const_eq_zero ENNReal.zero_ne_top))
theorem placeMass_mono (s s' : Set σ.asymptoticallyBoundedPoints) (h : s ⊆ s') : σ.placeMass s ≤ σ.placeMass s' := le_iInf₂ fun T hT => σ.placeMass_le_of_cover T fun q hq => hT q (h hq)
theorem placeMass_union_le (s s' : Set σ.asymptoticallyBoundedPoints) : σ.placeMass (s ∪ s') ≤ σ.placeMass s + σ.placeMass s' := by
  conv_rhs => simp only [placeMass, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun T' h' => le_iInf₂ fun T h => (σ.placeMass_le_of_cover (fun i => T i ∪ T' i) fun q hq => hq.elim
    (fun e => (h q e).mono fun _ => .inl) fun e => (h' q e).mono fun _ => .inr).trans ?_
  rw [← scaled_ultralimit_add2]
  exact σ.scaled_ultralimit_le_of_eventually (.of_forall fun i => placeMeasure_union_le _ _)
theorem placeMass_not_mem_localSubfield (a : σ.Q) : σ.placeMass {q | a ∉ σ.localSubfield q} = σ.scaledBadPlaceMass a := by
  have e : ∀ q : σ.asymptoticallyBoundedPoints, a ∉ σ.localSubfield q ↔ ∀ᶠ i in σ.U, q.1 i ∈ {O : NontrivialValuationSubring | σ.rep a i ∉ O.UniformResiduesBelowDepth} := fun q =>
    (not_congr (σ.mem_localSubfield_iff q a)).trans Ultrafilter.eventually_not.symm
  rw [scaledBadPlaceMass, ultralimit_eq_scaled_ultralimit_of_real]
  simp only [ofReal_badPlaceMass]
  exact le_antisymm (σ.placeMass_le_of_cover _ fun q => (e q).1) (σ.le_placeMass_of_cover _ fun q => (e q).2)
theorem eventually_rep_uniformizer (q : σ.asymptoticallyBoundedPoints) : ∀ᶠ i in σ.U, σ.rep (σ.uniformizer7 q) i = (q.1 i).residuePrime2 := σ.rep_coe _
theorem uniformizer_properties (q : σ.asymptoticallyBoundedPoints) : σ.uniformizer7 q ≠ 0 ∧ (σ.placeSubring2 q).valuation (σ.uniformizer7 q) < 1 ∧
    ∀ a ∈ σ.localSubfield q, (σ.placeSubring2 q).valuation a < 1 → (σ.placeSubring2 q).valuation a ≤ (σ.placeSubring2 q).valuation (σ.uniformizer7 q) := by
  refine ⟨fun e => ?_, (σ.placeSubring_valuation_iff q _).2.1.2 ((σ.eventually_rep_uniformizer q).mono fun i h => h ▸ ((q.1 i).residue_prime_and_dvd_iff.2 _).2 dvd_rfl),
    fun a ha h => (σ.placeSubring_valuation_le_iff q _ _).2 (((σ.eventually_rep_uniformizer q).and (((σ.mem_localSubfield_iff q a).1 ha).and ((σ.placeSubring_valuation_iff q _).2.1.1 h))).mono
      fun i h => h.1 ▸ (q.1 i).valuation_gap_and_simple_root_mem.1 _ h.2.1 h.2.2)⟩
  obtain ⟨i, h1, h2⟩ := ((σ.eventually_rep_uniformizer q).and σ.zero_represents_zero).exists
  exact Nat.cast_ne_zero.2 (q.1 i).residue_prime_and_dvd_iff.1.ne_zero (by rw [← h1, e, h2])
theorem mem_localSubfield_of_simple_root (q : σ.asymptoticallyBoundedPoints) (χ : Polynomial σ.Q) (a) (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ σ.localSubfield q ∧ χ.coeff i ∈ σ.placeSubring2 q)
    (h0 : χ.eval a = 0) (h1 : (σ.placeSubring2 q).valuation (χ.derivative.eval a) = 1) : a ∈ σ.localSubfield q := by
  obtain ⟨p, h2, h3⟩ := σ.exists_polynomial_rep χ
  have h4 := (eventually_all_finset χ.support).2 fun n _ =>
    ((σ.mem_localSubfield_iff q _).1 (hc n).1).and ((σ.placeSubring_valuation_iff q _).2.2.1 (hc n).2)
  refine (σ.mem_localSubfield_iff q a).2 ?_
  filter_upwards [h2, h3 a, h4, (σ.placeSubring_valuation_iff q _).1.1 h1, σ.eventually_rep_one, σ.zero_represents_zero] with i h2 h3 h4 h5 e1 e0
  refine (q.1 i).valuation_gap_and_simple_root_mem.2 (p i) _ ?_ (fun n => ?_) (by rw [← h3.1, h0, e0]) (h3.2 ▸ h5)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, h2.1]
    rcases h2.2 χ.natDegree with h | h <;> rw [hm.coeff_natDegree] at h
    exacts [(one_ne_zero h.2).elim, h.2.trans e1]
  · rcases h2.2 n with h | h
    exacts [h.1 ▸ ⟨zero_mem _, zero_mem _⟩, h.2 ▸ h4 n h.1]
theorem HasDegreeBound2.scaled_adjoint_product_nonneg {σ : InfiniteDepthScaling} {a : σ.Q} {D : ℕ} (h : σ.HasDegreeBound2 a D) : 1 ≤ D := h.exists.elim fun _ h =>
  (minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic _).isIntegral).trans_le h
theorem eventually_of_induction (Φ : σ.I → ℕ → Prop) (h0 : ∀ᶠ i in σ.U, Φ i 0)
    (h : ∀ m : σ.I → ℕ, (∀ᶠ i in σ.U, Φ i (m i)) → ∀ᶠ i in σ.U, Φ i (m i + 1)) (n : σ.I → ℕ) :
    ∀ᶠ i in σ.U, Φ i (n i) := by
  by_contra e
  have : ∀ᶠ i in σ.U, ∃ m, Φ i m ∧ ¬ Φ i (m + 1) := (h0.and (Ultrafilter.eventually_not.2 e)).mono fun i h =>
    by_contra fun e => h.2 (Nat.rec h.1 (fun m hm => by_contra fun e' => e ⟨m, hm, e'⟩) (n i))
  obtain ⟨m, hm⟩ := this.choice
  exact ((h m (hm.mono fun _ h => h.1)).and hm).exists.elim fun _ h => h.2.2 h.1
theorem _root_.BoundContext.Over.valuation_algebraMap_eq_one9 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {c : k} (hc : c ≠ 0) : O.valuation (algebraMap k Ω c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (h c)) ?_
  have := (O.valuation_le_one_iff _).2 (h c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this
theorem _root_.BoundContext.Over.exists_prime_of_valuation2 {k Ω τ : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {y : τ → Ω} (hy : ∀ i, y i ∈ O) : ∃ p : Ideal (MvPolynomial τ k), p.IsPrime ∧ ∀ P, O.valuation (aeval y P) ≤ 1 ∧
      (P ∈ p ↔ O.valuation (aeval y P) < 1) ∧ (P ∉ p ↔ O.valuation (aeval y P) = 1) := by
  have m : ∀ P : MvPolynomial τ k, aeval y P ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact h c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy i)
  refine ⟨(IsLocalRing.maximalIdeal O).comap ((aeval y : _ →ₐ[k] Ω).toRingHom.codRestrict O m), inferInstance, fun P => ?_⟩
  have l := (O.valuation_le_one_iff _).2 (m P)
  have e := O.valuation_lt_one_iff ⟨_, m P⟩
  exact ⟨l, e, (not_congr e).trans (not_lt.trans ⟨l.antisymm, fun e => e.ge⟩)⟩
theorem eventually_rep_ultraOrbit (S : Scheme2 Qbar) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.iteratePoint S x n j) i) = S.map_mem2^[n i] x :=
  (eventually_all.2 fun j => σ.rep_coe fun i => S.map_mem2^[n i] x j).mono fun _ h => funext h
theorem maxValuation_ultraOrbit_eq_one (S : Scheme2 Qbar) (x) (n : σ.I → ℕ) (q : σ.asymptoticallyBoundedPoints) (hx : S.HasDenseRange x) : maxValuation2 (σ.placeSubring2 q) (σ.iteratePoint S x n) = 1 := by
  have e : ∀ m, maxValuation2 (σ.placeSubring2 q) (σ.iteratePoint S x m) = 1 ↔ ∀ᶠ i in σ.U, maxValuation2 (q.1 i).1 (S.map_mem2^[m i] x) = 1 := fun m => by
    obtain ⟨a, h1, h2⟩ := σ.exists_maxValuation_eq_eventually q (σ.iteratePoint S x m)
    rw [h1, (σ.placeSubring_valuation_iff q a).1]
    exact eventually_congr ((h2.and (σ.eventually_rep_ultraOrbit S x m)).mono fun i h => by rw [← h.1, h.2])
  refine (e n).2 (σ.eventually_of_induction (fun i m => maxValuation2 (q.1 i).1 (S.map_mem2^[m] x) = 1) ((e fun _ => 0).1 ?_) (fun m h =>
    (e fun i => m i + 1).1 ?_) n)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.iterate_ne_zero_of_has_dense_range hx 0)
    exact le_antisymm (Finset.sup_le fun j _ => ((σ.placeSubring2 q).valuation_le_one_iff _).2 (σ.placeSubring_over q (x j)))
      (((σ.placeSubring_over q).valuation_algebraMap_eq_one9 hj).ge.trans (Finset.le_sup (f := fun j => (σ.placeSubring2 q).valuation (σ.iteratePoint S x (fun _ => 0) j))
        (Finset.mem_univ j)))
  · rw [← map_ultraOrbit_eq_succ, (S.sup_norm_scheme_map (σ.on_ultraOrbit S hx.1 m) _ (σ.placeSubring_over q)).1, (e m).2 h, one_pow]
theorem exists_mem_valuation_eq_one (S : Scheme2 Qbar) (x) (n : σ.I → ℕ) (D) (q : σ.asymptoticallyBoundedPoints) (hx : S.HasDenseRange x) (hD : S.IsPrimeDivisor D) (h : S.IsExceptional D) :
    ∃ P ∈ D, (σ.placeSubring2 q).valuation (aeval (σ.iteratePoint S x n) P) = 1 := by
  have hS : S.ShiftChainCondition := fun p hp h => (Nat.cast_ne_zero.2 hp.ne_zero h).elim
  choose G hG using fun D : Ideal S.R => (IsNoetherian.noetherian D : D.FG)
  choose p hp hp' using fun m => (σ.placeSubring_over q).exists_prime_of_valuation2 (y := σ.iteratePoint S x m) fun j => ((σ.placeSubring2 q).valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun j => (σ.placeSubring2 q).valuation (σ.iteratePoint S x m j)) (Finset.mem_univ j)).trans_eq (σ.maxValuation_ultraOrbit_eq_one S x m q hx))
  have e : ∀ m, (∀ D ∈ {D | S.IsPrimeDivisor D ∧ S.IsExceptional D}, ¬ D ≤ p m) ↔ ∀ᶠ i in σ.U, ∀ D ∈ {D | S.IsPrimeDivisor D ∧ S.IsExceptional D},
      ∃ P ∈ (G D : Set S.R), (q.1 i).v (aeval (S.map_mem2^[m i] x) P) = 1 := fun m => by
    rw [eventually_all_finite (S.finite_divisors_finitePreimages hS)]
    refine forall₂_congr fun D _ => ?_
    rw [Ultrafilter.eventually_exists_mem_iff (G D).finite_toSet]
    conv_lhs => rw [← hG D, Submodule.span_le, Set.not_subset]
    refine exists_congr fun P => and_congr_right' (((hp' m P).2.2.trans (σ.placeSubring_valuation_iff q _).1).trans (eventually_congr ?_))
    exact ((σ.eventually_rep_aeval3 _ P).and (σ.eventually_rep_ultraOrbit S x m)).mono fun i h => by rw [h.1, h.2]
  have := (e n).2 (σ.eventually_of_induction (fun i m => ∀ D ∈ {D | S.IsPrimeDivisor D ∧ S.IsExceptional D}, ∃ P ∈ (G D : Set S.R),
    (q.1 i).v (aeval (S.map_mem2^[m] x) P) = 1) ((e fun _ => 0).1 fun D hD l => ?_) (fun m h =>
      (e fun i => m i + 1).1 fun D hD l => ?_) n) D ⟨hD, h⟩
  · obtain ⟨P, h1, h2⟩ := Set.not_subset.1 this
    exact ⟨P, h1, (hp' n P).2.2.1 h2⟩
  · obtain ⟨P, h1, h2⟩ := S.exists_mem_eval_ne_zero hx hD.1 hD.2
    refine (hp' _ P).2.2.2 ?_ (l h1)
    rw [← (σ.placeSubring_over q).valuation_algebraMap_eq_one9 h2]
    exact congrArg _ (comp_aeval_apply x (Algebra.ofId Qbar σ.Q) P).symm
  · obtain ⟨D', h1, h2, h3⟩ := S.prime_divisor_le hS (hp m) (fun P hP => (hp' m P).2.1.2 (by
      rw [RingHom.mem_ker.1 (σ.on_ultraOrbit S hx.1 m hP), map_zero]; exact zero_lt_one)) hD.1 hD.2 fun P hP =>
        Ideal.mem_comap.2 ((hp' m _).2.1.2 (by
          rw [aeval_bind₁]; exact (congrArg (fun y => (σ.placeSubring2 q).valuation (aeval y P)) (σ.map_ultraOrbit_eq_succ S x m)).trans_lt
            ((hp' _ P).2.1.1 (l hP))))
    exact (e m).2 h D' ⟨h1, h2⟩ h3

section
variable {ι' B κ : Type} [Fintype ι'] [Fintype B] [Fintype κ]
def HasUltraPlaceBound (j : B → σ.Q) (u : B → κ → σ.Q) (c : ℝ≥0∞) : Prop := ∃ f : σ.I → ℝ,
  (∀ᶠ i in σ.U, HasAdjustedPlaceBound (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) (f i)) ∧ σ.ultralimitFiltration f ≤ c
theorem hasUltraPlaceBound_trivial : σ.HasUltraPlaceBound (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨fun _ => 0, σ.eventually_rep_one.mono fun i h => by simpa only [h] using hasAdjustedPlaceBound_one,
  by simp [ultralimitFiltration]⟩
theorem hasUltraPlaceBound_zero_of_forall_eps {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → σ.HasUltraPlaceBound j u (ENNReal.ofReal ε * c)) : σ.HasUltraPlaceBound j u 0 := by
  obtain ⟨f, hf⟩ := σ.diagonal2 (fun n i (x : ℝ) => HasAdjustedPlaceBound (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) x ∧
    ∀ m ≤ n, (m + 1 : ℝ) * x ≤ 1 * σ.J i + 0) (fun n n' i x l h => ⟨h.1, fun m hm => h.2 m (hm.trans l)⟩) fun n => by
      have c0 := c.toReal_nonneg
      obtain ⟨f, h1, h2⟩ := h (1 / ((n + 1) * (c.toReal + 1))) (by positivity)
      have h3 : σ.ultralimitFiltration f < ENNReal.ofReal (1 / (n + 1)) := h2.trans_lt (by
        conv_lhs => rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal c0]
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)])
      filter_upwards [h1, σ.eventually_le_of_ultralimit_lt h3, σ.first_supplement_of_conjugation.eventually_ge_atTop 0] with i h1 h3 h4
      refine ⟨f i, h1, fun m hm => ?_⟩
      have : (m + 1 : ℝ) * (1 / (n + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ hm
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ m + 1)]
  refine ⟨f, (hf 0).mono fun _ h => h.1, not_lt.1 fun l => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l.ne' ENNReal.one_ne_top
  have := σ.mul_ultralimit_le_of_eventually_le_add (by positivity) zero_le_one ((hf n).mono fun _ h => h.2 n le_rfl)
  rw [ultralimit_scale_eq_one, ENNReal.ofReal_one, one_mul] at this
  refine hn.not_ge (le_trans (mul_le_mul_left ?_ _) this)
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)
theorem height_add_mass_le_of_place_bounds {a : ι → σ.Q} (b : ι' → σ.Q) (ha : a ≠ 0) {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞}
    (hc : σ.HasUltraPlaceBound j u c) (r M n : ℕ) {g : σ.Q} (hg : g ≠ 0) (s s' : Set σ.asymptoticallyBoundedPoints)
    (h0 : ∀ O : ValuationSubring σ.Q, Over Qbar O → ∃ β, O.valuation g * maxValuation2 O a ≤ O.valuation (j β) ^ r * maxValuation2 O b ^ n)
    (h1 : ∀ q ∉ s', ∃ β, (∀ k, (σ.placeSubring2 q).valuation (u β k) = 1) ∧
      (σ.placeSubring2 q).valuation g * maxValuation2 (σ.placeSubring2 q) a ≤ (σ.placeSubring2 q).valuation (j β) ^ r * maxValuation2 (σ.placeSubring2 q) b ^ n)
    (h2 : ∀ q ∈ s, ∃ β, (σ.placeSubring2 q).valuation g * maxValuation2 (σ.placeSubring2 q) a ≤
      (σ.placeSubring2 q).valuation (j β) ^ r * (σ.placeSubring2 q).valuation (σ.uniformizer7 q) ^ (r + M) * maxValuation2 (σ.placeSubring2 q) b ^ n) :
    σ.indicatorWeight a + M * σ.placeMass s ≤ n * σ.indicatorWeight b + r * c + r * σ.placeMass s' := by
  obtain ⟨τ, _, b', e1, -, e2⟩ := σ.exists_pow_tuple_valuation_height b n
  simp only [← e1, ← sup_valuation_smul _ g, ← map_pow, ← map_mul] at h0 h1 h2
  rw [← σ.height_smul_of_ne_zero2 a hg]
  replace ha := smul_ne_zero hg ha
  generalize g • a = a at h0 h1 h2 ha
  obtain ⟨N, hN, ht⟩ := σ.transfer a b' _ h0
  obtain ⟨f, hf, hc⟩ := hc
  have rj := eventually_all.2 fun β => σ.eventually_rep_pow (j β) r
  have m := σ.scaled_ultralimit_le_of_eventually ((ht.and (hf.and (rj.and ((σ.eventually_rep_ne_zero_of_ne_zero ha).and e2)))).mono fun i ⟨ht, hf, rj, ha, e2⟩ =>
    (absolute_height_le_of_local_bounds (b := fun j => σ.rep (b' j) i) ha hf r M N hN (by simpa only [rj] using ht.1)
      (by simpa only [rj] using ht.2)).trans (add_le_add_left (ENNReal.ofReal_add_le.trans (add_le_add_left
        (ENNReal.ofReal_add_le.trans_eq (congrArg₂ (· + ·) ((congrArg _ e2).trans (ENNReal.ofReal_mul n.cast_nonneg))
          (ENNReal.ofReal_mul r.cast_nonneg))) _)) _))
  rw [scaled_ultralimit_add2, scaled_ultralimit_add2, scaled_ultralimit_add2, scaled_ultralimit_add2, σ.scaled_ultralimit_const_mul (natCast_ne_top _), σ.scaled_ultralimit_const_mul (natCast_ne_top _),
    σ.scaled_ultralimit_const_mul ofReal_ne_top, σ.scaled_ultralimit_const_mul ofReal_ne_top, σ.scaled_ultralimit_const_eq_zero ofReal_ne_top, add_zero, ← ultralimit_eq_scaled_ultralimit_of_real, ← ultralimit_eq_scaled_ultralimit_of_real, ← ultralimit_eq_scaled_ultralimit_of_real,
    ofReal_natCast, ofReal_natCast] at m
  refine (add_le_add_right (mul_le_mul_right (σ.placeMass_le_of_cover _ fun q hq => ?_) _) _).trans (m.trans (add_le_add
    (add_le_add_right (mul_le_mul_right hc _) _) (mul_le_mul_right (σ.le_placeMass_of_cover _ fun q hq => by_contra fun e => ?_) _)))
  · obtain ⟨β, h⟩ := h2 q hq
    filter_upwards [(σ.maxValuation_le_mul_iff q _ _ _).1 h, σ.represents_real_smul (j β ^ r) (σ.uniformizer7 q ^ (r + M)), rj, σ.eventually_rep_pow (σ.uniformizer7 q) (r + M),
      σ.eventually_rep_uniformizer q] with i h e1 e2 hMulLe63 hEvalEq58
    exact ⟨β, by rwa [e1, e2, hMulLe63, hEvalEq58] at h⟩
  · obtain ⟨β, hu, h⟩ := h1 q e
    obtain ⟨i, h, hq, e2, hu⟩ := (((σ.maxValuation_le_mul_iff q _ _ _).1 h).and (hq.and (rj.and
      (eventually_all.2 fun k => (σ.placeSubring_valuation_iff q _).1.1 (hu k))))).exists
    exact hq ⟨β, hu, by rwa [e2] at h⟩
end
theorem eval_zero_eq_one (a : ι → σ.Q) (i : ι) (M : ℕ) (h : a i ≠ 0) : M * σ.placeMass {q | (σ.placeSubring2 q).valuation (a i) ≤
    (σ.placeSubring2 q).valuation (σ.uniformizer7 q) ^ M * maxValuation2 (σ.placeSubring2 q) a} ≤ σ.indicatorWeight a := by
  have l : ∀ O : ValuationSubring σ.Q, O.valuation (a i) ≤ maxValuation2 O a := fun O =>
    Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
  have v : ∀ O : ValuationSubring σ.Q, maxValuation2 O (fun _ : Unit => (1 : σ.Q)) = 1 := fun O => by simp [maxValuation2]
  simpa [ultralimit_height_const] using σ.height_add_mass_le_of_place_bounds (a := fun _ : Unit => 1) a (fun e => one_ne_zero (congrFun e ())) σ.hasUltraPlaceBound_trivial 0 M 1 h
    _ ∅ (fun O _ => ⟨(), by simpa [v] using l O⟩) (fun q _ => ⟨(), by simpa [v] using l _⟩)
    fun q (hq : q ∈ {q | (σ.placeSubring2 q).valuation (a i) ≤ (σ.placeSubring2 q).valuation (σ.uniformizer7 q) ^ M * maxValuation2 (σ.placeSubring2 q) a}) =>
      ⟨(), by simpa [v] using hq⟩

structure PlaceSystem : Type 1 where
  P : Type
  O : P → ValuationSubring σ.Q
  ϖ : P → σ.Q
  UniformResiduesBelowDepth : P → IntermediateField Qbar σ.Q
  mass : Set P → ℝ≥0∞
  algebraMap_mem_center : ∀ q, Over Qbar (O q)
  uniformizerNeZero : ∀ q, ϖ q ≠ 0
  uniformizerValLtOne : ∀ q, (O q).valuation (ϖ q) < 1
  discrete : ∀ q, ∀ a ∈ UniformResiduesBelowDepth q, (O q).valuation a < 1 → (O q).valuation a ≤ (O q).valuation (ϖ q)
  integral_root : ∀ q (χ : Polynomial σ.Q) (a), χ.Monic → (∀ i, χ.coeff i ∈ UniformResiduesBelowDepth q ∧ χ.coeff i ∈ O q) → χ.eval a = 0 →
    (O q).valuation (χ.derivative.eval a) = 1 → a ∈ UniformResiduesBelowDepth q
  empty : mass ∅ = 0
  mono : ∀ s s', s ⊆ s' → mass s ≤ mass s'
  union : ∀ s s', mass (s ∪ s') ≤ mass s + mass s'
  massBound : ∀ a, mass {q | a ∉ UniformResiduesBelowDepth q} ≤ σ.scaledBadPlaceMass a
  mass_bound : ∀ a D, σ.HasDegreeBound2 a D → σ.scaledBadPlaceMass a ≤ D * mass {q | a ∉ UniformResiduesBelowDepth q}
  zero : ∀ (ι : Type) [Fintype ι] (a : ι → σ.Q) (i : ι) (M : ℕ), a i ≠ 0 →
    M * mass {q | (O q).valuation (a i) ≤ (O q).valuation (ϖ q) ^ M * maxValuation2 (O q) a} ≤ σ.indicatorWeight a
  reductionDefect : ∀ (S : Scheme2 Qbar) (x) (n : σ.I → ℕ) (D) (q), S.HasDenseRange x → S.IsPrimeDivisor D → S.IsExceptional D →
    ∃ P ∈ D, (O q).valuation (aeval (σ.iteratePoint S x n) P) = 1
  prim : ∀ (S : Scheme2 Qbar) (x) (n : σ.I → ℕ) (q), S.HasDenseRange x → maxValuation2 (O q) (σ.iteratePoint S x n) = 1

def canonicalPlaceSystem : σ.PlaceSystem where
  P := σ.asymptoticallyBoundedPoints
  O := σ.placeSubring2
  ϖ := σ.uniformizer7
  UniformResiduesBelowDepth := σ.localSubfield
  mass := σ.placeMass
  algebraMap_mem_center := σ.placeSubring_over
  uniformizerNeZero q := (σ.uniformizer_properties q).1
  uniformizerValLtOne q := (σ.uniformizer_properties q).2.1
  discrete q := (σ.uniformizer_properties q).2.2
  integral_root := σ.mem_localSubfield_of_simple_root
  empty := σ.placeMass_empty
  mono := σ.placeMass_mono
  union := σ.placeMass_union_le
  massBound a := (σ.placeMass_not_mem_localSubfield a).le
  mass_bound a D h := by rw [σ.placeMass_not_mem_localSubfield a]; exact le_mul_of_one_le_left' (by exact_mod_cast h.scaled_adjoint_product_nonneg)
  zero _ _ a i M h := σ.eval_zero_eq_one a i M h
  reductionDefect := σ.exists_mem_valuation_eq_one
  prim := σ.maxValuation_ultraOrbit_eq_one

theorem placeMass_iUnion_le (s : ι → Set σ.asymptoticallyBoundedPoints) (c : ℝ≥0∞) (h : ∀ i, σ.placeMass (s i) ≤ c) : σ.placeMass (⋃ i, s i) ≤ Fintype.card ι * c := by
  classical
  have : ∀ t : Finset ι, σ.placeMass (⋃ i ∈ t, s i) ≤ t.card * c := fun t => by
    induction t using Finset.induction_on with
    | empty => simp [placeMass_empty]
    | insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (σ.placeMass_union_le _ _).trans (add_le_add (h i) ih)
  simpa using this Finset.univ
theorem placeMass_exists_not_mem_eq_zero (s : ι → σ.Q) (h : ∀ i, σ.Small2 (s i)) : σ.placeMass {q | ∃ i, s i ∉ σ.localSubfield q} = 0 := by
  rw [Set.setOf_exists]
  simpa using σ.placeMass_iUnion_le _ 0 fun i => ((σ.placeMass_not_mem_localSubfield (s i)).trans (h i).2.1).le
theorem placeMass_nonmax_coord_le (s : ι → σ.Q) (h : ∀ a ∈ embed2 s, σ.Small2 a) (h0 : ∀ i, s i ≠ 0) :
    σ.placeMass {q | ∃ i, (σ.placeSubring2 q).valuation (s i) ≠ maxValuation2 (σ.placeSubring2 q) s} ≤ Fintype.card ι * σ.indicatorWeight s := by
  rw [Set.setOf_exists]
  refine σ.placeMass_iUnion_le _ _ fun i => ?_
  have h1 := σ.eval_zero_eq_one s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.placeMass _), ← σ.placeMass_exists_not_mem_eq_zero (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.placeMass_mono _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.placeMass_union_le _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.placeSubring2 q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.placeSubring2 q).valuation).2 (h0 j))
  have := (σ.uniformizer_properties q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.placeSubring2 q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.placeSubring2 q).valuation (σ.uniformizer7 q))] at this
theorem placeMass_outside_localSubfield_zero (s : ι → σ.Q) (h : ∀ i, σ.Small2 (s i)) : σ.placeMass {q | ∃ i, s i ∉ σ.localSubfield q} = 0 := σ.placeMass_exists_not_mem_eq_zero s h
end InfiniteDepthScaling

end
end BoundContext
