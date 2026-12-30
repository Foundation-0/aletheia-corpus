import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z Module

noncomputable section

theorem proj_apply_mem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ cS J :=
  (Submodule.projectionOnto (cS J) V h x).2

theorem proj_eq_zero_iff {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V)
    (x : Fin 4 → ℂ) : proj h x = 0 ↔ x ∈ V :=
  Submodule.projection_apply_eq_zero_iff h

theorem proj_of_mem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V)
    {x : Fin 4 → ℂ} (hx : x ∈ cS J) : proj h x = x :=
  Submodule.projection_apply_of_mem_left h hx

theorem sub_proj_mem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V)
    (x : Fin 4 → ℂ) : x - proj h x ∈ V := by
  rw [← proj_eq_zero_iff h, map_sub, proj_of_mem h (proj_apply_mem h x), sub_self]

theorem proj_eq_of {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V)
    {x y : Fin 4 → ℂ} (hy : y ∈ cS J) (hxy : x - y ∈ V) : proj h x = y := by
  have h1 : proj h x - y ∈ cS J := (cS J).sub_mem (proj_apply_mem h x) hy
  have h2 : proj h x - y ∈ V := by
    have := V.sub_mem hxy (sub_proj_mem h x)
    rwa [show x - y - (x - proj h x) = proj h x - y by abel] at this
  have h3 : proj h x - y = 0 := by
    have hd := h.disjoint
    rw [Submodule.disjoint_def] at hd
    exact hd _ h1 h2
  exact sub_eq_zero.mp h3

theorem finrank_cS (J : Finset (Fin 4)) : finrank ℂ (cS J) = J.card := by
  classical
  let f : cS J →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun v i => (v : Fin 4 → ℂ) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w hvw
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ J
      · exact congrFun hvw ⟨i, hi⟩
      · rw [v.2 i hi, w.2 i hi]
    · intro g
      refine ⟨⟨fun i => if hi : i ∈ J then g ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩, ?_⟩
      funext i
      simp [f]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

theorem cS_empty : cS (∅ : Finset (Fin 4)) = ⊥ := by
  ext v
  simp only [Submodule.mem_bot]
  constructor
  · intro hv
    funext i
    exact hv i (Finset.notMem_empty i)
  · rintro rfl i _
    rfl

theorem exists_compl (V : Submodule ℂ (Fin 4 → ℂ)) :
    ∃ J : Finset (Fin 4), IsCompl (cS J) V := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin 4))).filter fun J => Disjoint (cS J) V
  have hS : S.Nonempty := ⟨∅, by simp [S, cS_empty]⟩
  obtain ⟨J, hJS, hJmax⟩ := Finset.exists_max_image S Finset.card hS
  have hJ : Disjoint (cS J) V := (Finset.mem_filter.mp hJS).2
  refine ⟨J, hJ, ?_⟩
  rw [codisjoint_iff]
  by_contra hne
  have : ∃ i : Fin 4, Pi.single i (1 : ℂ) ∉ cS J ⊔ V := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hne
    rw [eq_top_iff]
    intro x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (x i) (hall i)
    convert this using 1
    funext k
    by_cases hk : i = k
    · subst hk; simp
    · simp [Ne.symm hk, hk]
  obtain ⟨i, hi⟩ := this
  have hiJ : i ∉ J := by
    intro hiJ
    apply hi
    refine Submodule.mem_sup_left fun k hk => ?_
    have : k ≠ i := fun e => hk (e ▸ hiJ)
    simp [this]
  have hdis : Disjoint (cS (insert i J)) V := by
    rw [Submodule.disjoint_def]
    intro x hx hxV
    have hy : x - x i • Pi.single i (1 : ℂ) ∈ cS J := by
      intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · have : k ∉ insert i J := by simp [hki, hk]
        simp [hx k this, hki]
    by_cases hxi : x i = 0
    · have : x ∈ cS J := by
        have := hy
        rwa [hxi, zero_smul, sub_zero] at this
      exact (Submodule.disjoint_def.mp hJ) x this hxV
    · exfalso
      apply hi
      have : Pi.single i (1 : ℂ) = (x i)⁻¹ • (-(x - x i • Pi.single i (1 : ℂ)) + x) := by
        rw [neg_sub, sub_add_cancel, smul_smul, inv_mul_cancel₀ hxi, one_smul]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.mem_sup_right hxV))
      exact Submodule.mem_sup_left ((cS J).neg_mem hy)
  have hmem : insert i J ∈ S := by simp [S, hdis]
  have := hJmax _ hmem
  rw [Finset.card_insert_of_notMem hiJ] at this
  omega

theorem injective_toLin_Mw {l : ℂ} (Λ : Lat l) : Function.Injective (Matrix.toLin' Λ.Mw) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h2 := congrFun hu 2
  have h3 := congrFun hu 3
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Lat.Mw, Fin.sum_univ_two] at h2 h3
  funext k
  fin_cases k
  · exact h2
  · exact h3

theorem finrank_W {l : ℂ} (Λ : Lat l) : finrank ℂ Λ.GraphSubspace = 2 := by
  unfold Lat.GraphSubspace
  rw [LinearMap.finrank_range_of_inj (injective_toLin_Mw Λ)]
  simp

theorem sig_zero {l : ℂ} (Λ : Lat l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (cS J) V) (hWV : Λ.GraphSubspace ≤ V) : sig Λ h = 0 := by
  unfold sig
  have : Λ.GraphSubspace.map (proj h) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨w, hw, rfl⟩
    exact (proj_eq_zero_iff h w).mpr (hWV hw)
  rw [this, finrank_bot]

theorem sig_pos {l : ℂ} (Λ : Lat l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (cS J) V) (hWV : ¬ Λ.GraphSubspace ≤ V) : 1 ≤ sig Λ h := by
  unfold sig
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro hb
  apply hWV
  intro w hw
  rw [← proj_eq_zero_iff h]
  have : proj h w ∈ Λ.GraphSubspace.map (proj h) := ⟨w, hw, rfl⟩
  rw [hb] at this
  exact this

theorem sig_two {l : ℂ} (Λ : Lat l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (cS J) V) (hWV : Λ.GraphSubspace ⊓ V = ⊥) : sig Λ h = 2 := by
  unfold sig
  have hr : Λ.GraphSubspace.map (proj h) = LinearMap.range (proj h ∘ₗ Λ.GraphSubspace.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hi : Function.Injective (proj h ∘ₗ Λ.GraphSubspace.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : (w : Fin 4 → ℂ) ∈ V := (proj_eq_zero_iff h w).mp hw
    have h2 : (w : Fin 4 → ℂ) ∈ Λ.GraphSubspace ⊓ V := ⟨w.2, h1⟩
    rw [hWV, Submodule.mem_bot] at h2
    exact Subtype.ext h2
  rw [hr, LinearMap.finrank_range_of_inj hi, finrank_W]

theorem expo {l : ℂ} (Λ : Lat l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (cS J) V) (c R : ℕ) (hc1' : 1 ≤ c)
    (H : ∀ Γ : Finset (Fin 4 → ℂ), (∀ γ ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ CoordinateSublattice Λ J → γ = γ') → Γ.card * c ≤ R) :
    ∃ m : ℕ, 1 ≤ m ∧ m * c ≤ R ∧ ∀ la ∈ Λ.Lam, (m : ℂ) • proj h la ∈ CoordinateSublattice Λ J := by
  classical
  let P : AddSubgroup (Fin 4 → ℂ) := Λ.Lam.map (proj h).toAddMonoidHom
  let Q : AddSubgroup P := (CoordinateSublattice Λ J).addSubgroupOf P
  have hcard : ∀ s : Finset (P ⧸ Q), s.card * c ≤ R := by
    intro s
    let rep : P ⧸ Q → Fin 4 → ℂ := fun g => ((Quotient.out g : P) : Fin 4 → ℂ)
    have hinj : Function.Injective rep := by
      intro g g' hgg
      rw [← Quotient.out_eq g, ← Quotient.out_eq g']
      change (QuotientAddGroup.mk (Quotient.out g) : P ⧸ Q) = QuotientAddGroup.mk (Quotient.out g')
      rw [QuotientAddGroup.eq]
      have : ((Quotient.out g : P) : Fin 4 → ℂ) = ((Quotient.out g' : P) : Fin 4 → ℂ) := hgg
      have : -(Quotient.out g : P) + Quotient.out g' = 0 := by
        apply Subtype.ext
        simp [this]
      rw [this]
      exact Q.zero_mem
    have := H (s.image rep) ?_ ?_
    · rwa [Finset.card_image_of_injective _ hinj] at this
    · intro γ hγ
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨la, hla, he⟩ := (Quotient.out g : P).2
      exact ⟨la, hla, he⟩
    · intro γ hγ γ' hγ' hd
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hγ'
      congr 1
      rw [← Quotient.out_eq g, ← Quotient.out_eq g']
      change (QuotientAddGroup.mk (Quotient.out g) : P ⧸ Q) = QuotientAddGroup.mk (Quotient.out g')
      rw [QuotientAddGroup.eq]
      show ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) ∈ CoordinateSublattice Λ J
      have : ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) = -(rep g - rep g') := by
        simp [rep]; abel
      rw [this]
      exact (CoordinateSublattice Λ J).neg_mem hd
  have h0 : (0 : Fin 4 → ℂ) ∈ CoordinateSublattice Λ J := (CoordinateSublattice Λ J).zero_mem
  have hc1 : c ≤ R := by
    have := H {0} (fun γ hγ => ⟨0, Λ.Lam.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    simpa using this
  have hc : c ≠ 0 := by omega
  have hfin : Finite (P ⧸ Q) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (P ⧸ Q) (R + 1)
    have := hcard s
    rw [hs] at this
    have : (R + 1) * 1 ≤ (R + 1) * c := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hc)
    omega
  have hfin' := Fintype.ofFinite (P ⧸ Q)
  refine ⟨Nat.card (P ⧸ Q), Nat.card_pos, ?_, fun la hla => ?_⟩
  · have := hcard Finset.univ
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  · have hx : proj h la ∈ P := ⟨la, hla, rfl⟩
    have hz : (Nat.card (P ⧸ Q) • (QuotientAddGroup.mk ⟨proj h la, hx⟩ : P ⧸ Q)) = 0 :=
      card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hz
    have : ((Nat.card (P ⧸ Q) • (⟨proj h la, hx⟩ : P) : P) : Fin 4 → ℂ) ∈ CoordinateSublattice Λ J := hz
    rw [AddSubgroup.coe_nsmul] at this
    rwa [Nat.cast_smul_eq_nsmul]

end

end IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor
