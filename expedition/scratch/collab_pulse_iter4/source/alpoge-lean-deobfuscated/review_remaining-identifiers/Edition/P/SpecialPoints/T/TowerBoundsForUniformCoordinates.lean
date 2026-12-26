/- Reading edition
Establishes monotonicity and power estimates for exponential towers and combines
coordinate bounds with an Ackermann estimate to obtain uniform bounds.
-/

import P.SpecialPoints.A.AutomorphicReductionInputs
import P.SpecialPoints.C.CoordinateBoundsFromProjectiveRelations
import P.SpecialPoints.A.AckermannIterationScaleCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.F.TowerBounds
open PureShimura2 PureShimura2.Datum2
variable {a b k t x κ : ℕ}

theorem exponent_le_slotDegree (k x : ℕ) : x ≤ slotDegree k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem slotDegree_add (j k x : ℕ) : slotDegree (j + k) x = slotDegree k (slotDegree j x) := k.rec rfl fun _ h => congrArg (2 ^ ·) h
theorem slot_degree_mono_arg (k : ℕ) (l : a ≤ b) : slotDegree k a ≤ slotDegree k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem slot_degree_mono (l : k ≤ t) (h : a ≤ b) : slotDegree k a ≤ slotDegree t b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (slot_degree_mono_arg k h).trans ((exponent_le_slotDegree j _).trans_eq (slotDegree_add ..).symm)
theorem pow_le_slot_degree_two (h : 4 ≤ t) (l : k ≤ t) : t ^ k ≤ slotDegree 2 t := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans ((pow_mul ..).ge.trans
    (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ l).trans ?_)))
  clear l
  change _ ≤ 2 ^ t
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t u v => rw [pow_succ]; nlinarith
theorem mul_pow_le_sampleDomain (n δ e : ℕ) (h : 16 ≤ b) (l : 8 * b ≤ κ) (l' : a < κ) :
    (a + 1) * (slotDegree 3 b * (countingSlotDegree n b (a * δ + 1) (16 * b * e) + 1)) ^ 8 ≤ SampleDomain n κ δ e := by
  unfold countingSlotDegree SampleDomain
  have u : a * δ + 1 + 16 * b * e + b ≤ (δ + e + κ) ^ 3 := by
    have := Nat.mul_le_mul_right δ l'.le
    have := Nat.mul_le_mul_right e l
    have : 2 * (δ + e + κ) ^ 2 ≤ (δ + e + κ) ^ 3 := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have k : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have v := (slot_degree_mono (le_refl (n ^ 2 + 60)) (u.trans (pow_le_slot_degree_two (by omega) (by omega)))).trans_eq (slotDegree_add ..).symm
  have w : slotDegree 3 b ≤ slotDegree (2 + (n ^ 2 + 60)) x := slot_degree_mono (by omega) (by omega)
  have z := exponent_le_slotDegree (2 + (n ^ 2 + 60)) x
  refine le_trans ?_ (((pow_le_slot_degree_two (k := 25) (by omega) (by omega)).trans_eq (slotDegree_add (2 + (n ^ 2 + 60)) 2 x).symm).trans (slot_degree_mono (by omega) le_rfl))
  generalize slotDegree (2 + (n ^ 2 + 60)) x = y at *
  exact (Nat.mul_le_mul (by omega : _ ≤ y) (Nat.pow_le_pow_left (Nat.mul_le_mul w ((Nat.succ_le_succ v).trans
    (by nlinarith : y + 1 ≤ y * y))) 8)).trans_eq (by ring)
variable {n r M : ℕ} {L : LieLattice2 n} {J : Fin n → ℝ} {θ : Fin r → Frame2 L J → ℂ} {ζ : ℂ}
theorem imported_model_mono (h : ImportedModel L J θ M a ζ) (l : a ≤ b) : ImportedModel L J θ M b ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, SizeAtMost2 a P → SizeAtMost2 b P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem uniform_coordinate_bounds_mono {C} (h : UniformCoordinateBounds L J θ M ζ C a) (p : 0 < a) (l : a ≤ b) : UniformCoordinateBounds L J θ M ζ C b := fun Γ u v V w =>
  ⟨(h Γ u v V w).1, fun δ d e K e0 k z c => let ⟨a1, a2, a3⟩ := (h Γ u v V w).2 δ d e K e0 k z c
    ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
      rw [← Nat.cast_mul]
      rcases (C δ 1 * d).eq_zero_or_pos with y | y
      · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
      · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩⟩
theorem fin (sp : SpecialStructureSpec) (fr : OptimalFinitenessFromThetaBounds) {S : Scheme2} {D : Datum2} {θ : Fin r → Frame2 D.L D.y₀ → ℂ} (M0 : 0 < M) (hCubeMul : 3 ∣ M)
    (z : (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ}) (normExponent : ImportedModel D.L D.y₀ θ M t ζ) (w : AuxiliaryBounds D ((S.C D).θ M) θ ζ a)
    (d : GaussianFiltrationData D M ((S.C D).θ M) b (countingSlotDegree D.n b)) (c : polyTorsionLevelBound D M ((S.C D).θ M) b) (h : 16 ≤ b) (q : (S.C D).r M ≤ b) (l : 8 * b ≤ κ)
    (l' : a < κ) : UniformCoordinateBounds D.L D.y₀ θ M ζ (SampleDomain D.n κ) κ := by
  refine uniform_coordinate_bounds_mono (uniform_bounds_of_coordinate_transfer w (fr D M _ _ _ M0 hCubeMul ((S.C D).base M M0 hCubeMul).1 ζ b _ ?_ (sp S D M M0 hCubeMul ζ z) d c h
    ((Fintype.card_fin _).trans_le q)) fun δ e => mul_pow_le_sampleDomain _ δ e h l l') (by omega) l
  obtain ⟨P, p0, -, p⟩ := normExponent.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

theorem assemble_uniform_coordinate_bounds : nonuniformReduction := fun sp fr hcLe2 hFinMod ⟨S, h⟩ hSpecProp n L J M _ m _ M0 hCubeMul _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 hCubeMul
  have s₀ := sp S D M M0 hCubeMul _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', normExponent, t⟩ := hFinMod D M _ _ _ M0 hCubeMul B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨b₀, c⟩ := hcLe2 S h D M M0 hCubeMul
  obtain ⟨b₁, d⟩ := hSpecProp D (S.C D) M M0 hCubeMul
  obtain ⟨b, hb⟩ : ∃ b, 16 + b₀ + b₁ + R + a + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  exact ⟨8 * b, r, θ, ζ, imported_model_mono normExponent (by omega), fin sp fr M0 hCubeMul z' normExponent t (d b (by omega)) (c b (by omega)) (by omega) (by omega)
    le_rfl (by omega)⟩

theorem hCeilLe {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (h : ∀ R, ScaleAtLeast65536 R → F R ≤ ack 18 R) (s : ℕ) : 8 * F (F (s + 65536)) ≤ ackermannBound2 s := by
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have hContainsSLShift : ScaleAtLeast65536 (F (s + 65536)) := b.trans (PureShimuraBounds2.J.le_ground_apply g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := PureShimuraBounds2.J.iteration_count_le_ack (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (Setup6.segmentProfile (j := 0) (hContainsSLShift.trans (PureShimuraBounds2.J.le_ground_apply g _)) (le_trans (by decide) (hContainsSLShift.trans (PureShimuraBounds2.J.le_ground_apply g _))) le_rfl).trans
    ((ack_mono_left _ (show 6 ≤ 18 by decide)).trans ((k ((h _ hContainsSLShift).trans (k ((h _ b).trans (k u))))).trans (PureShimuraBounds2.J.ack_monotone_arg 20 (by omega))))
theorem adjoin_eq_top_of_tower_generators : AutomorphicZilberPinkReduction := fun sp fr mv F ok hOkAux => by
  suffices h : everyAtom fun {n} L J M s => ∃ (r : ℕ) (θ : Fin r → Frame2 L J → ℂ), ∃ ζ, ImportedModel L J θ M (ackermannBound2 s) ζ ∧
      UniformCoordinateBounds L J θ M ζ (SampleDomain n (ackermannBound2 (ackermannBound2 s))) (ackermannBound2 (ackermannBound2 s)) from
    ⟨h, fun n L J M s a b c d e => let ⟨r, θ, ζ, u, _⟩ := h n L J M s a b c d e; ⟨r, θ, ζ, u⟩⟩
  intro n L J M s m hmProp M0 hCubeMul l
  have g := ok.inducedMap.1.toMonotoneWithAckermannLowerBound
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have r := PureShimuraBounds2.J.le_ground_apply g
  have hBoundMono : ∀ {x}, s ≤ x → Small2 L x := fun o => ⟨hmProp.1.trans o, fun a j k => (hmProp.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', hFirstCond, hSecondCond⟩ := ok.hyPos n L _ b (hBoundMono le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ hFirstCond⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : isBoundedDatum D (F (s + 65536)) := ⟨b.trans (r _), hBoundMono (le_self_add.trans (r _)), hSecondCond⟩
  have l : logT M (F (s + 65536)) := ⟨M0, hCubeMul, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, hSCover⟩ := exists_choice_with_source ok.hFinMod
  obtain ⟨a, a1, q, θ, ζ, z, normExponent, t⟩ := hOkAux D _ M _ sd (hSCover D) l
  have k := hCeilLe g ok.inducedMap.2 s
  have k' := le_ackermann_bound (ackermannBound2 s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := (mv _ _ J m _ hFirstCond).2 M (ackermannBound2 s) q θ ζ _ _ (imported_model_mono normExponent (by omega)) (fin sp fr M0 hCubeMul z normExponent t (ok.chartData2 D _ M _ sd (hSCover D) l)
    (ok.hcLe2 D _ M _ sd (hSCover D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.inducedMap.1.hAtZero3 _)) (k.trans k') (by omega))
  exact ⟨q, θ', ζ, u⟩

end PureShimuraBounds2.F.TowerBounds
