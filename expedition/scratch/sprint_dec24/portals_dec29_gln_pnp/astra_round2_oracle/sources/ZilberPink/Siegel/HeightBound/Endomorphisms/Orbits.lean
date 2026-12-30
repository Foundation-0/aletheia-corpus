import ZilberPink.Siegel.HeightBound.Endomorphisms.Conjugation
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def tensorOrbit {G : Type} [Group G] (σ σ' : G →* Sp g) (A : Set G) (y : MatrixTensorSquare₂ g ℤ) : Set (MatrixTensorSquare₂ g ℤ) :=
  (fun γ => AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹) '' (Submonoid.closure A : Set G)
theorem adjointTensor_mul_mem_tensorOrbit {G : Type} [Group G] {σ σ' : G →* Sp g} {A : Set G} {y : MatrixTensorSquare₂ g ℤ} {γ : G}
    (h : γ ∈ Submonoid.closure A) : ∀ z ∈ tensorOrbit σ σ' A y, AdjointTensor (σ γ) * z * AdjointTensor (σ' γ)⁻¹ ∈ tensorOrbit σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, adjointTensor_mul, mul_assoc]
theorem mem_tensorOrbit_self {G : Type} [Group G] {σ σ' : G →* Sp g} {A : Set G} {y : MatrixTensorSquare₂ g ℤ} : y ∈ tensorOrbit σ σ' A y :=
  ⟨1, one_mem _, by simp [adjointTensor_one]⟩
theorem le_pow_succ_of_two_le {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)

theorem rr (spn : OrbitSpanShortBasis) (cg : TensorCommutatorBound) (g : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* Sp g) (A : Set G)
    (y : MatrixTensorSquare₂ g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → Bd B y → GeneratorsBounded σ A B → GeneratorsBounded σ' A B → Nor 𝔥 τ → IsProj 𝔥 N v →
    (N : ℝ) ≤ B → Stab (AdTensorDifference (cx τ) (cx τ)) (tensorOrbit σ σ' A y) → (∀ z ∈ realSpanTensor (tensorOrbit σ σ' A y), z * tR v = tR v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ tensorOrbit σ σ' A y, DvdEntries l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, spn⟩ := spn g
  obtain ⟨c₂, cg⟩ := cg g
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := spn G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => AdjointTensor (σ (w i)) * y * AdjointTensor (σ' (w i))⁻¹) ⊆ tensorOrbit σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : realSpanTensor (Set.range fun i => AdjointTensor (σ (w i)) * y * AdjointTensor (σ' (w i))⁻¹) = realSpanTensor (tensorOrbit σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (map_mem_of_mem_realSpanTensor LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (le_pow_succ_of_two_le hB _)) (hN.trans (le_pow_succ_of_two_le hB _))
    (fun i => bd_mono (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

theorem adTensor_adjointAction (γ : Sp g) (x : Mat g ℝ) : adT (AdR ℝ γ x) = tR (AdjointTensor γ) * adT x * tR (AdjointTensor γ⁻¹) := by
  rw [tR_Ad, mul_assoc, tensorToReal_adjointTensor_mul_inv, mul_one]
theorem isSymplecticLie_map_intCast {x : Mat g ℤ} (h : IsSymplecticLie x) : IsSymplecticLie (x.map (Int.cast : ℤ → ℝ)) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h
  have hJ : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [map_add, map_mul, map_mul, hJ, map_zero] at h
  exact h
theorem conj_sub {G : Type} [Group G] (σ : G →* Sp g) (γ T : G) :
    AdjointTensor (σ γ) * adT ((σ T).1 - 1) * AdjointTensor (σ γ)⁻¹ = adT ((σ (γ * T * γ⁻¹)).1 - 1) := by
  rw [adjointTensor_conj_adTensor, mul_sub, sub_mul, mul_one, symplectic_val_mul_inv, map_mul, map_mul, map_inv]; rfl
theorem cast_sub (γ : Sp g) : (γ.1 - 1).map (Int.cast : ℤ → ℝ) = spR ℝ γ - 1 := by
  have := map_sub (Int.castRingHom ℝ).mapMatrix γ.1 1
  rw [map_one] at this; exact this

theorem r2 : R2_of := fun l1 _ spn t3 cg g => by
  obtain ⟨c, rr⟩ := rr spn cg g
  obtain ⟨_, -, t3⟩ := t3 g
  refine ⟨c, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := tensorOrbit (ρ false) (ρ false) A (adT ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (realSpanTensor Λ).comap (adL ℝ), AdR ℝ (ρ false γ) x ∈ (realSpanTensor Λ).comap (adL ℝ) := fun γ x hx => by
    change adT (_ : Mat g ℝ) ∈ realSpanTensor Λ
    rw [adTensor_adjointAction]; exact mul_mul_mem_realSpanTensor (adjointTensor_mul_mem_tensorOrbit (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (map_mem_of_mem_realSpanTensor _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, isSymplecticLie_map_intCast h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, m2, m3⟩ => ⟨m, m1, m2, fun l hl => m3 l ?_⟩
  · obtain ⟨Z, z1, z2⟩ := F.split false
    have m := tensorToReal_mem_realSpanTensor hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [conj_sub, tensorToReal_adTensor, cast_sub] at m ⊢
    have := z2 _ hU s hs _ m
    have e := z1 (γ * T * γ⁻¹)
    have e' := symplecticCast_inv_mul (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [adTensorDifference_apply, ← adTensor_commutator]
    change adT (_ : Mat g ℝ) ∈ realSpanTensor Λ at this
    convert this using 2
    unfold AdR at e
    generalize spR ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize spR ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (t3 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change adT (_ : Mat g ℝ) ∈ realSpanTensor Λ
    rw [← tensorToReal_adTensor]; exact tensorToReal_mem_realSpanTensor mem_tensorOrbit_self
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := isSymplecticLie_map_intCast h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := tr_pos a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * qf (s false) * xᵀᵀ * 1 = 0 := by
        unfold IsSymplecticLie at k
        rw [transpose_transpose, qf]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * cx (s false) * h2'
          - k * cx (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [conj_sub] using hl γ

def cmS (l : ℕ) (v : MatrixTensorSquare₂ g ℤ) : Subgroup (Sp g) where
  carrier := {δ | DvdEntries l (AdjointTensor δ * v - v * AdjointTensor δ)}
  one_mem' := fun a b => by simp [adjointTensor_one]
  mul_mem' {a b} ha hb := by
    change DvdEntries l _
    convert dvdEntries_add (dvdEntries_mul_left (AdjointTensor a) hb) (dvdEntries_mul_right ha (AdjointTensor b)) using 1
    rw [adjointTensor_mul]; noncomm_ring
  inv_mem' {a} ha := by
    change DvdEntries l _
    convert dvdEntries_neg (dvdEntries_mul_right (dvdEntries_mul_left (AdjointTensor a⁻¹) ha) (AdjointTensor a⁻¹)) using 1
    linear_combination (norm := noncomm_ring) adjointTensor_inv_mul a * v * AdjointTensor a⁻¹ - AdjointTensor a⁻¹ * v * adjointTensor_mul_inv a

section
variable {G : Type} [Group G] (ρ : Bool → G →* Sp g) (A : Set G)
def pairGenerators : Set (Sp g × Sp g) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
def pairOrbit : Set (MatrixTensorSquare₂ g ℤ) := tensorOrbit (MonoidHom.fst (Sp g) (Sp g)) (MonoidHom.snd _ _) (pairGenerators ρ A) 1
variable {ρ A}
theorem adjointTensor_mul_mem_pairOrbit (gen : Submonoid.closure A = ⊤) (j : Bool) (γ : G) :
    ∀ y ∈ pairOrbit ρ A, AdjointTensor (ρ j γ) * y * AdjointTensor (ρ false γ)⁻¹ ∈ pairOrbit ρ A := by
  have : Submonoid.closure A ≤ (Submonoid.closure (pairGenerators ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  have h : (ρ j γ, ρ false γ) ∈ Submonoid.closure (pairGenerators ρ A) := this (gen ▸ Submonoid.mem_top γ)
  have := adjointTensor_mul_mem_tensorOrbit (σ := MonoidHom.fst (Sp g) (Sp g)) (σ' := MonoidHom.snd _ _) (y := 1) h
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at this
  exact this
theorem pairOrbit_induction {P : MatrixTensorSquare₂ g ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ pairOrbit ρ A, P y → P (AdjointTensor (ρ j a) * y * AdjointTensor (ρ false a)⁻¹)) : ∀ y ∈ pairOrbit ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa only [map_one, inv_one, adjointTensor_one, mul_one] using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, adjointTensor_mul,
      mul_assoc] at this ⊢
    exact this
theorem dvdEntries_commutator_of_mem_pairOrbit {l : ℕ} {v v' : MatrixTensorSquare₂ g ℤ}
    (hl : ∀ γ, DvdEntries l (AdjointTensor (ρ true γ * (ρ false γ)⁻¹) * v - v' * AdjointTensor (ρ true γ * (ρ false γ)⁻¹))) :
    ∀ y ∈ pairOrbit ρ A, DvdEntries l (y * v - v * y) := by
  have h1 := hl 1
  simp only [map_one, inv_one, mul_one, adjointTensor_one, one_mul] at h1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ cmS l v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · have := dvdEntries_sub (hl γ) (dvdEntries_mul_right h1 (AdjointTensor (ρ true γ * (ρ false γ)⁻¹)))
      rw [sub_mul, sub_sub, add_sub_cancel] at this
      exact this
  have k := pairOrbit_induction (ρ := ρ) (A := A) (P := fun y => ∃ δ, y = AdjointTensor δ ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ cmS l v)
    ⟨1, adjointTensor_one.symm, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, by rw [adjointTensor_mul, adjointTensor_mul], fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rw [map_one, inv_one, mul_one, one_mul] at this
  exact this
end

theorem r1 : R1_of := fun l1 _ spn t3 cg fc g => by
  obtain ⟨c, rr⟩ := rr spn cg g
  obtain ⟨_, -, t3⟩ := t3 g
  refine ⟨c, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := adjointTensor_mul_mem_pairOrbit (ρ := ρ) gen
  have sb : Stab (AdTensorDifference (cx b) (cx b)) (pairOrbit ρ A) := map_mem_of_mem_realSpanTensor _ _ (pairOrbit_induction
    (by rw [tR_one, adTensorDifference_apply, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((fc g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have ss : Stab (AdTensorDifference (cx (s false)) (cx (s false))) (pairOrbit ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (sb y hy)
    rwa [Dd_sub_sub, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : GeneratorsBounded (MonoidHom.fst (Sp g) (Sp g)) (pairGenerators ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : GeneratorsBounded (MonoidHom.snd (Sp g) (Sp g)) (pairGenerators ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (bd_mono bd_one (by linarith)) s1 s2 hn hp hN ss).imp
    (fun h => ⟨cx (s true) - cx (s false), isSymplecticLie_sub₂ ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (eq_of_complexStructure_commute l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, m2, m3⟩ => ⟨m, m1, m2, fun l v' hl => m3 l (dvdEntries_commutator_of_mem_pairOrbit hl)⟩
  · refine (t3 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [adTensor_adjointAction]
    refine mul_mul_mem_realSpanTensor (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (tensorToReal_mem_realSpanTensor mem_tensorOrbit_self)
    rwa [tR_one, adTensorDifference_apply, mul_one, one_mul, ← adTensor_sub, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e

end SiegelZilberPink.SiegelHeightBound.G
