import ZilberPink.Siegel.HeightBound.Endomorphisms.TensorTrace
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem map_mem_of_mem_realSpan {𝔩 : Lie g} (f : Mat g ℝ →ₗ[ℝ] Mat g ℝ) (U : Submodule ℝ (Mat g ℝ)) (h : ∀ A ∈ 𝔩, f (toR A) ∈ U) :
    ∀ Y ∈ rs 𝔩, f Y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem commutator_mem_of_mem_realSpan {𝔩 : Lie g} {x : Mat g ℝ} {U : Submodule ℝ (Mat g ℝ)} (h : ∀ A ∈ 𝔩, x * toR A - toR A * x ∈ U) :
    ∀ Y ∈ rs 𝔩, x * Y - Y * x ∈ U := map_mem_of_mem_realSpan (LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x) U h
theorem realSpan_adjoint_mem {α : Sp g} {𝔩 𝔩' : Lie g} (h : ∀ A ∈ 𝔩, AdR ℚ α A ∈ 𝔩') : ∀ Y ∈ rs 𝔩, AdR ℝ α Y ∈ rs 𝔩' :=
  map_mem_of_mem_realSpan (LinearMap.mulRight ℝ (spR ℝ α⁻¹) ∘ₗ LinearMap.mulLeft ℝ (spR ℝ α)) _ fun A hA => by
    have := ratMatrixToReal_mem_realSpan (h A hA)
    have e : ∀ β : Sp g, toR (spR ℚ β) = spR ℝ β := fun β => toR_toQ_eq_map_intCast β.1
    rwa [AdR, ratMatrixToReal_mul, ratMatrixToReal_mul, e, e] at this
theorem isSymplecticLie_commutator₂ {R : Type} [CommRing R] {x y : Mat g R} (h : IsSymplecticLie x) (k : IsSymplecticLie y) : IsSymplecticLie (x * y - y * x) := by
  simp only [IsSymplecticLie, transpose_sub, transpose_mul] at h k ⊢
  linear_combination (norm := noncomm_ring) yᵀ * h - k * x - xᵀ * k + h * y
theorem jac {𝔫 K : Lie g} {x : Mat g ℚ}
    (pf : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A})
    (h : ∀ a ∈ 𝔫, x * a - a * x ∈ K.normalizer) (le : 𝔫 ≤ K) : ∀ y ∈ 𝔫, x * y - y * x ∈ K := fun y hy =>
  (Submodule.span_le (p := K.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x))).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := sub_mem ((LieSubalgebra.mem_normalizer_iff _ _).1 (h a ha) b (le hb))
      ((LieSubalgebra.mem_normalizer_iff _ _).1 (h b hb) a (le ha))
    change x * _ - _ * x ∈ K
    convert this using 1
    simp only [Ring.lie_def]; noncomm_ring) (pf y hy)

theorem core (l1 : L1) (l2 : L2) (l3 : L3) (l4 : L4) (l12 : LieTransportOfStructure) {G : Type} [Group G] {ρ : Bool → G →* Sp g} {𝒯}
    (F : Fam ρ 𝒯) (𝔪 : Lie g) {s} (hs : s ∈ 𝒯) (hm : cx (s false) ∈ rs 𝔪) : ∃ 𝔫 : Lie g,
    (∀ Y, Y ∈ rs 𝔫 ↔ IsSymplecticLie Y ∧ ∀ γ, AdR ℝ (ρ false γ) Y ∈ rs 𝔪) ∧ ∀ t ∈ 𝒯, Nor 𝔫 (t false) := by
  have ex : ∀ γ, ∃ 𝔩 : Lie g, ∀ Y, Y ∈ rs 𝔩 ↔ AdR ℝ (ρ false γ) Y ∈ rs 𝔪 := fun γ => by
    obtain ⟨𝔩, h⟩ := (l12 g _ ((l2 g).2.1 (ρ false γ)⁻¹).1).1 𝔪
    refine ⟨𝔩, fun Y => ⟨realSpan_adjoint_mem (fun A hA => (mem_iff_adjointAction_mem_of_conjugate h _).2 (by rwa [adjointAction_inv_adjointAction])) Y, fun hY => ?_⟩⟩
    have := realSpan_adjoint_mem (fun A hA => (mem_iff_adjointAction_mem_of_conjugate h A).1 hA) _ hY
    rwa [adjointAction_inv_adjointAction] at this
  choose f hf using ex
  obtain ⟨𝔰, s1, s2⟩ := (l4 g).2.1
  have mem : ∀ Y, Y ∈ rs (sInf (insert 𝔰 (Set.range f))) ↔ IsSymplecticLie Y ∧ ∀ γ, AdR ℝ (ρ false γ) Y ∈ rs 𝔪 := fun Y => by
    rw [(l4 g).1]
    simp only [Submodule.mem_iInf, Set.forall_mem_insert, Set.forall_mem_range, s2, hf]
  refine ⟨_, mem, fun t ht => ⟨F.mem t ht _, fun A hA => (s1 A).1 ((SetLike.le_def.1 (sInf_le (Set.mem_insert _ _))) hA), fun A hA => ?_⟩⟩
  generalize sInf (insert 𝔰 (Set.range f)) = 𝔫 at *
  obtain ⟨Z, z1, z2⟩ := F.split false
  have st : ∀ γ, ∀ x ∈ rs 𝔫, AdR ℝ (ρ false γ) x ∈ rs 𝔫 := fun γ x hx =>
    (mem _).2 ⟨isSymplecticLie_AdR _ _ ((mem x).1 hx).1, fun δ => by rw [← adjointAction_mul, ← map_mul]; exact ((mem x).1 hx).2 _⟩
  have le : ∀ x ∈ rs 𝔫, x ∈ rs 𝔪 := fun x hx => by
    have := ((mem x).1 hx).2 1
    rwa [map_one, adjointAction_one] at this
  have e : ∀ x, Z * x - x * Z = (cx (s false) * x - x * cx (s false)) -
      ((cx (s false) - Z) * x - x * (cx (s false) - Z)) := fun x => by noncomm_ring
  have hx := ratMatrixToReal_mem_realSpan hA
  have hZ : Z * toR A - toR A * Z ∈ rs 𝔫 := (mem _).2 ⟨by
    rw [e]
    exact isSymplecticLie_sub₂ (isSymplecticLie_commutator₂ ((l1 g).1 _ (F.mem s hs _)).2.1 ((mem _).1 hx).1) ((mem _).1 (z2 _ st s hs _ hx)).1,
    fun γ => by
    rw [adjointAction_map_sub, adjointAction_map_mul, adjointAction_map_mul, z1, e]
    exact sub_mem (((l3 g).2.2 𝔪).2.2.1 _ hm _ (le _ (st γ _ hx))) (le _ (z2 _ st s hs _ (st γ _ hx)))⟩
  convert add_mem hZ (z2 _ st t ht _ hx) using 1
  noncomm_ring

theorem end_main (l1 : L1) (l2 : L2) (l3 : L3) (l4 : L4) (l9 : L9) (l10 : TightHullExists) (l11 : SpecialDomainsAdmissible) (l12 : LieTransportOfStructure) (idl : IdealDenominatorBound) :
    NormaliserIdealBound := fun g => by
  obtain ⟨c, idl⟩ := idl g
  refine ⟨c, fun G _ ρ 𝒯 𝔥 𝔥' N F s hs τ hτ ha ⟨x, x1, x2, x3⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, nor⟩ := core l1 l2 l3 l4 l12 F 𝔥.normalizer hs (realSpan_mono₂ 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, k1, k2, k3, k4⟩ := (l10 g 𝔫 _).1 (nor s hs)
  have pf := ((l10 g 𝔨 _).2 k2).2.1
  have hJ := ((l1 g).1 _ hn.1).1
  have an : ∀ Y, Y ∈ anti (s false) ↔ cx (s false) * Y + Y * cx (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ mt (s false) := k2.2 _ fun Y ⟨y1, y2⟩ => by
    have y3 := ((mem Y).1 (realSpan_mono₂ k1 y1)).2 1
    rw [map_one, adjointAction_one] at y3
    have y4 := commutator_mem_of_mem_realSpan (((l4 g).2.2.1 𝔥 Y).1 y3) _ ha.1.2.2
    have y5 := commutator_mem_of_mem_realSpan (x := cx (s false)) (U := rs (mt (s false))) (fun A hA => by
      have := commutator_mem_of_mem_realSpan (x := toR A) (U := rs (mt (s false))) (fun B hB => by
        have := ratMatrixToReal_mem_realSpan (ha.2 A hA B hB)
        rwa [ratMatrixToReal_sub, ratMatrixToReal_mul, ratMatrixToReal_mul] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ y4
    have y6 := (an Y).1 y2
    refine ((rs (mt (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert y5 using 1
    linear_combination (norm := noncomm_ring) hJ * Y + 3 * Y * hJ - 2 * y6 * cx (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (l11 g _).2.1 𝔥' ha'.1
  have m2 : 𝔨 ≤ 𝔥' := m1.trans (((l4 g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have m3 : mt (τ false) ≤ 𝔫.normalizer :=
    ((l4 g).2.2.2.2 _ ha'.1.1).2 _ (((l4 g).2.2.1 𝔫 _).2 (nor τ hτ).2.2)
  obtain ⟨N', n1, n2⟩ := idl 𝔥' 𝔨 _ N hn k2.1 m2 (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (jac pf (fun a h => k4 (jac pf (fun a h => m3 (ha'.2 y hy a (m2 h))) k1 a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => x3 ?_, k2, m1, n2, by exact_mod_cast n1⟩
  have := (((l9 g 𝔫 _ (nor s hs)).2.2.2.1 𝔨 k2.1).1.1 k3.symm.subset)
    ⟨commutator_mem_of_mem_realSpan (nor s hs).2.2 x ((mem x).2 ⟨x1, x2⟩), (an _).2 (by linear_combination (norm := noncomm_ring) hJ * x - x * hJ)⟩
  have z := map_mem_of_mem_realSpan (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm

theorem end_of : NormaliserIdealBoundOfParts := fun l1 l2 l3 l4 _ l9 l10 l11 l12 idl => end_main l1 l2 l3 l4 l9 l10 l11 l12 idl

end SiegelZilberPink.SiegelHeightBound.G
