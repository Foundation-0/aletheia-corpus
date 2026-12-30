import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.E (IVar Off mvF)
open AbcNumberFields.E.Scale (app Sep)

namespace StandardRepLawsHold

theorem linearIndependent_shear {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : Sep top bot) (t : B → K) {v : σ → V}
    (hv : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := hv g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have hne : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', hne] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem shearO_neg {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : Sep top bot) (c : B → R) (w : σ → 𝒜 → R) :
    shearO top bot (-c) (shearO top bot c w) = w := by
  funext α l
  have hb : ∀ β, shearO top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [shearO, hsep.2 _ β]
  simp only [shearO] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem frameAt_shearO {A : Host} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.FieldPair)
    {top bot : B → σ} (hsep : Sep top bot) (c : B → A.O) {w : σ → 𝒜 → A.O} (h : FrameAt P w) :
    FrameAt P (shearO top bot c w) := by
  unfold FrameAt IsFrame at h ⊢
  convert linearIndependent_shear hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, shearO, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem frameAt_shearO_iff {A : Host} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.FieldPair) {top bot : B → σ} (hsep : Sep top bot) (c : B → A.O) (w : σ → 𝒜 → A.O) :
    FrameAt P (shearO top bot c w) ↔ FrameAt P w := by
  refine ⟨fun h => ?_, frameAt_shearO P hsep c⟩
  simpa [shearO_neg hsep c w] using frameAt_shearO P hsep (-c) h

theorem off_inv {𝒜 : Type} {Z : 𝒜 → IVar} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : GG} {π : ℝ}
    (hoff : Off (mvF g Z) (app φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : Off (mvF g⁻¹ Z) (app ψ Z) π := by
  let e : NameSampleSpace ≃ᵐ NameSampleSpace :=
    { toEquiv := g.1, measurable_toFun := measurable_g g, measurable_invFun := measurable_g g⁻¹ }
  have hP : UniformNameMeasure.map e = UniformNameMeasure := prob_map_group_eq g
  unfold Off JetTheory.pr at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, mvF g Z α ω ≠ app φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have hv : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [mvF, app, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [hv, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem repAt_mono {A : Host} {n : ℕ} (S : Window A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.FieldPair} {Z : 𝒜 → IVar} {w : σ → 𝒜 → A.O} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.RepAt P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.RepAt P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem repAt_zero {A : Host} {n : ℕ} (S : Window A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.FieldPair} (hP : P ∈ S.W) (Z : 𝒜 → IVar) {w : σ → 𝒜 → A.O} (hw : FrameAt P w)
    (p : ℝ) : S.RepAt P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).jets.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := Host.reduceFiltration_smul P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [HCone.zero_smul'] at hr hξ
  have hpt : S.pt w 0 P E = 0 := hξ
  rw [hr, hpt, dist_self]

end StandardRepLawsHold

open StandardRepLawsHold in
theorem stdRepMovesOf_holds : StandardRepLawsOf := by
  intro most transfer point move shaped mild A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := mild K hN
  have hM := most K.S
  have hπ : 0 < K.π := hN.prob.1
  have hlost : K.S.lost ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.Q_ge] : 1 ≤ K.Q))
    nlinarith [hN.lost.1, hN.lost.2.1]
  have hμ : 0 ≤ K.μ := hN.lost.1.trans hlost
  have htr : K.S.tr ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.Q_ge] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, slim := ?_, zero := ?_,
      shear := ?_, shaped := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => repAt_mono K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff hpull h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff hpull
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ hpull h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (off_inv hoff hψ) hpull
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have h60 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.Q_ge]) (by norm_num)
    have hlo : K.S.Low y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans h60))
    have hlo' : K.S.Low y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans h60))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo hlo').2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact repAt_mono K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.slim y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.RepAt P Z w 0 0 0 (i * K.π))
      fun P hP => repAt_zero K.S hP Z (hw P) _
    simpa [Window.IsRep] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : FrameAt P w := (frameAt_shearO_iff P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).shear top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨frameAt_shearO P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).shear top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (shaped K.S Z).rep w a y e _ _ h.2

end AbcNumberFields.DegreeFree.Layer.Bounded
