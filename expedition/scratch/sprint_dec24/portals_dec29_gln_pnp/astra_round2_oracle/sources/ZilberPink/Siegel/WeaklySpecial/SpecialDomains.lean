import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.RealSpan
import ZilberPink.Siegel.WeaklySpecial.TraceProjector
import ZilberPink.Siegel.WeaklySpecial.TangentSlice
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma ratMatrixToReal_mem_realSpan_lie {𝔩 : Lie g} {A : Mat g ℚ} (hA : A ∈ 𝔩) : toR A ∈ rs 𝔩 :=
  Submodule.subset_span ⟨A, hA, rfl⟩

private lemma realSpan_mono {𝔩 𝔩' : Lie g} (h : 𝔩 ≤ 𝔩') : rs 𝔩 ≤ rs 𝔩' :=
  Submodule.span_mono (Set.image_mono h)

private lemma realSpan_inf (𝔞 𝔟 : Lie g) : rs (𝔞 ⊓ 𝔟) = rs 𝔞 ⊓ rs 𝔟 := by
  have h := (L4_holds g).1 {𝔞, 𝔟}
  rw [sInf_pair, iInf_pair] at h
  exact h

private lemma realSpan_bot : rs (⊥ : Lie g) = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot] at hA
  subst hA
  simp

private lemma le_of_realSpan_le {𝔞 𝔟 : Lie g} (h : rs 𝔞 ≤ rs 𝔟) : 𝔞 ≤ 𝔟 := fun A hA =>
  (((L3_holds g).2.2 𝔟).2.1 A).1 (h (ratMatrixToReal_mem_realSpan_lie hA))

private lemma isSymplecticLie_of_mem_realSpan_lie {𝔩 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔩) {Y : Mat g ℝ} (hY : Y ∈ rs 𝔩) :
    IsSymplecticLie Y := by
  obtain ⟨𝔰, h𝔰, hrs𝔰⟩ := (L4_holds g).2.1
  exact (hrs𝔰 Y).1 (realSpan_mono (fun A hA => (h𝔰 A).2 (h A hA)) hY)

private lemma inSymplecticLie_of_realSpan {𝔩 : Lie g} (h : ∀ Y ∈ rs 𝔩, IsSymplecticLie Y) : InSymplecticLieAlgebra₂ 𝔩 := by
  obtain ⟨𝔰, h𝔰, hrs𝔰⟩ := (L4_holds g).2.1
  intro A hA
  exact (h𝔰 A).1 ((((L3_holds g).2.2 𝔰).2.1 A).1 ((hrs𝔰 _).2 (h _ (ratMatrixToReal_mem_realSpan_lie hA))))

private lemma mem_anti_iff {τ : Pt g} {Y : Mat g ℝ} : Y ∈ anti τ ↔ cx τ * Y + Y * cx τ = 0 := by
  simp [anti, LinearMap.mem_ker]

private lemma mem_domain_iff {𝔥 : Lie g} {τ : Pt g} (hτ : τ ∈ siegel g) :
    τ ∈ domain 𝔥 ↔ cx τ ∈ rs 𝔥 := by
  have h := ((L1_holds g).1 τ hτ).2.2.2.2
  constructor
  · rintro ⟨-, J, hJ, hc⟩
    rwa [← (h J).1 hc]
  · intro hc
    exact ⟨hτ, cx τ, hc, (h _).2 rfl⟩

private lemma isNormalised_of_admissible {𝔥 : Lie g} {τ : Pt g} (h : Adm 𝔥 τ) : Nor 𝔥 τ :=
  ⟨h.1, h.2.1, fun _ hA => ((L3_holds g).2.2 𝔥).2.2.1 _ h.2.2 _ (ratMatrixToReal_mem_realSpan_lie hA)⟩

private lemma mem_realSpan_of_anti {𝔥 : Lie g} {J Y : Mat g ℝ} (hJ : J ∈ rs 𝔥) (hJJ : J * J = -1)
    (hY : Y ∈ rs 𝔥.normalizer) (hYJ : J * Y + Y * J = 0) : Y ∈ rs 𝔥 := by
  have hb : ∀ Z ∈ rs 𝔥, Y * Z - Z * Y ∈ rs 𝔥 := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact ((L4_holds g).2.2.1 𝔥 Y).1 hY A hA
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      simp [smul_sub]
  have h1 : J * Y = -(Y * J) := eq_neg_of_add_eq_zero_left hYJ
  have h2 : J * Y * J = Y := by
    rw [h1, neg_mul, mul_assoc, hJJ]
    simp
  have hm := ((L3_holds g).2.2 𝔥).2.2.1 J hJ _ (hb J hJ)
  have he : J * (Y * J - J * Y) - (Y * J - J * Y) * J = (4 : ℝ) • Y := by
    have : J * (Y * J - J * Y) - (Y * J - J * Y) * J =
        J * Y * J + J * Y * J - (J * J) * Y - Y * (J * J) := by noncomm_ring
    rw [this, h2, hJJ]
    simp only [neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    module
  rw [he] at hm
  have := Submodule.smul_mem _ (4⁻¹ : ℝ) hm
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

private lemma mem_domain_of_normalises {𝔥 : Lie g} {τ τ' : Pt g} (h : Adm 𝔥 τ) (h' : Nor 𝔥 τ') :
    τ' ∈ domain 𝔥 := by
  obtain ⟨𝔰, h𝔰, hrs𝔰⟩ := (L4_holds g).2.1
  have hτ := h.1
  have hτ' := h'.1
  have hle : 𝔥 ≤ 𝔥.normalizer ⊓ 𝔰 := fun A hA =>
    (LieSubalgebra.mem_inf _ _ _).2 ⟨LieSubalgebra.le_normalizer _ hA, (h𝔰 A).2 (h.2.1 A hA)⟩
  have hrs := realSpan_inf 𝔥.normalizer 𝔰
  have hadm : Adm (𝔥.normalizer ⊓ 𝔰) τ :=
    ⟨hτ, fun A hA => (h𝔰 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, realSpan_mono hle h.2.2⟩
  have hcx : cx τ' ∈ rs (𝔥.normalizer ⊓ 𝔰) := by
    rw [hrs]
    exact ⟨((L4_holds g).2.2.1 𝔥 _).2 h'.2.2, (hrs𝔰 _).2 ((L1_holds g).1 τ' hτ').2.1⟩
  have hsub : ws (𝔥.normalizer ⊓ 𝔰) τ ⊆ ws 𝔥 τ := by
    refine (((L9_holds g _ τ (isNormalised_of_admissible hadm)).2.2.2.1 𝔥 (isNormalised_of_admissible h)).1).2 ?_
    intro Y hY
    rw [Submodule.mem_inf, hrs, Submodule.mem_inf] at hY
    exact mem_realSpan_of_anti h.2.2 ((L1_holds g).1 τ hτ).1 hY.1.1 (mem_anti_iff.1 hY.2)
  obtain ⟨-, hd⟩ := hsub ⟨hτ', sub_mem hcx hadm.2.2⟩
  exact (mem_domain_iff hτ').2 (by simpa using add_mem hd h.2.2)

private lemma weaklySpecialDim_mono {𝔩 𝔩' : Lie g} (τ : Pt g) (h : 𝔩 ≤ 𝔩') : md 𝔩 τ ≤ md 𝔩' τ :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (realSpan_mono h)))

private lemma slice_eq_of_weaklySpecialDim_le {𝔩 𝔩' : Lie g} {τ : Pt g} (hl : Nor 𝔩 τ) (hl' : Nor 𝔩' τ)
    (hle : 𝔩 ≤ 𝔩') (hmd : md 𝔩' τ ≤ md 𝔩 τ) : slice 𝔩' τ = slice 𝔩 τ := by
  have h7 := L7_holds g τ hl.1
  have hsub : rs 𝔩 ⊓ anti τ ≤ rs 𝔩' ⊓ anti τ := inf_le_inf_right _ (realSpan_mono hle)
  have heq : rs 𝔩 ⊓ anti τ = rs 𝔩' ⊓ anti τ := by
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    rw [(h7.2.2.2 𝔩 hl).2.2.2, (h7.2.2.2 𝔩' hl').2.2.2]
    have := weaklySpecialDim_mono τ hle
    omega
  ext s
  rw [(h7.2.2.2 𝔩' hl').1, (h7.2.2.2 𝔩 hl).1]
  refine and_congr_right fun hs => ?_
  have ha := (h7.1 s hs).2
  constructor
  · intro h
    have : sliceRealPart τ s ∈ rs 𝔩 ⊓ anti τ := by
      rw [heq]
      exact ⟨h, ha⟩
    exact this.1
  · intro h
    exact (hsub ⟨h, ha⟩).1

private def normalizingSum (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) : Lie g :=
  { 𝔞.toSubmodule ⊔ 𝔩.toSubmodule with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a', ha', l', hl', rfl⟩ := Submodule.mem_sup.1 hy
      have hn := fun {b} (hb : b ∈ 𝔞) => (LieSubalgebra.mem_normalizer_iff _ _).1 (h hb)
      show _ ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule
      rw [lie_add, add_lie, add_lie]
      refine add_mem (add_mem (Submodule.mem_sup_left (𝔞.lie_mem ha ha')) ?_)
        (add_mem (Submodule.mem_sup_right (hn ha l' hl')) (Submodule.mem_sup_right
          (𝔩.lie_mem hl hl')))
      rw [← lie_skew]
      exact Submodule.mem_sup_right (neg_mem (hn ha' l hl)) }

private lemma mem_normalizingSum {𝔞 𝔩 : Lie g} {h : 𝔞 ≤ 𝔩.normalizer} {x : Mat g ℚ} :
    x ∈ normalizingSum 𝔞 𝔩 h ↔ x ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule :=
  Iff.rfl

private lemma realSpan_normalizingSum (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) :
    rs (normalizingSum 𝔞 𝔩 h) = rs 𝔞 ⊔ rs 𝔩 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 (mem_normalizingSum.1 hx)
    show toR (a + l) ∈ _
    rw [show toR (a + l) = toR a + toR l from Matrix.map_add _ Rat.cast_add _ _]
    exact add_mem (Submodule.mem_sup_left (ratMatrixToReal_mem_realSpan_lie ha))
      (Submodule.mem_sup_right (ratMatrixToReal_mem_realSpan_lie hl))
  · exact sup_le (realSpan_mono fun x hx => mem_normalizingSum.2 (Submodule.mem_sup_left hx))
      (realSpan_mono fun x hx => mem_normalizingSum.2 (Submodule.mem_sup_right hx))

private lemma sliceRealPart_sub (τ₀ s t : Pt g) : sliceRealPart τ₀ (s - t) = sliceRealPart τ₀ s - sliceRealPart τ₀ t := by
  ext i j
  simp [sliceRealPart, xi, Matrix.mul_sub, Matrix.sub_mul]
  ring

private lemma anti_average {J : Mat g ℝ} (hJJ : J * J = -1) (X : Mat g ℝ) :
    J * ((1 / 2 : ℝ) • (X + J * X * J)) + (1 / 2 : ℝ) • (X + J * X * J) * J = 0 ∧
      (J * X + X * J = 0 → (1 / 2 : ℝ) • (X + J * X * J) = X) := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have : J * (X + J * X * J) + (X + J * X * J) * J =
        J * X + (J * J) * X * J + X * J + J * X * (J * J) := by noncomm_ring
    rw [this, hJJ]
    simp
  · intro h
    have h1 : J * X = -(X * J) := eq_neg_of_add_eq_zero_left h
    rw [h1, neg_mul, mul_assoc, hJJ]
    simp only [mul_neg, mul_one, neg_neg]
    module

private lemma slice_eq_sup {𝔞 𝔩 𝔥 : Lie g} {τ : Pt g} (ha : Nor 𝔞 τ) (hl : Nor 𝔩 τ) (hh : Nor 𝔥 τ)
    (hs : rs 𝔥 = rs 𝔞 ⊔ rs 𝔩) : slice 𝔥 τ = slice 𝔞 τ ⊔ slice 𝔩 τ := by
  have hτ := ha.1
  have h7 := L7_holds g τ hτ
  have hJJ := ((L1_holds g).1 τ hτ).1
  apply le_antisymm
  · intro s hsl
    rw [(h7.2.2.2 𝔥 hh).1] at hsl
    obtain ⟨hsym, hY⟩ := hsl
    have hYa := mem_anti_iff.1 (h7.1 s hsym).2
    rw [hs] at hY
    obtain ⟨a, haa, b, hbb, hab⟩ := Submodule.mem_sup.1 hY
    set P : Mat g ℝ → Mat g ℝ := fun X => (1 / 2 : ℝ) • (X + cx τ * X * cx τ) with hP
    have hPa : P a ∈ rs 𝔞 := Submodule.smul_mem _ _ (add_mem haa ((L5_holds g 𝔞 τ ha).1 a haa))
    have hPb : P b ∈ rs 𝔩 := Submodule.smul_mem _ _ (add_mem hbb ((L5_holds g 𝔩 τ hl).1 b hbb))
    have hsum : P a + P b = sliceRealPart τ s := by
      rw [← (anti_average hJJ (sliceRealPart τ s)).2 hYa, ← hab]
      simp only [hP]
      rw [← smul_add]
      congr 1
      noncomm_ring
    obtain ⟨s₁, ⟨hs₁, hy₁⟩, -⟩ := h7.2.1 (P a) (mem_anti_iff.2 (anti_average hJJ a).1)
      (isSymplecticLie_of_mem_realSpan_lie ha.2.1 hPa)
    have h₁ : s₁ ∈ slice 𝔞 τ := ((h7.2.2.2 𝔞 ha).1 s₁).2 ⟨hs₁, hy₁ ▸ hPa⟩
    have h₂ : s - s₁ ∈ slice 𝔩 τ := by
      refine ((h7.2.2.2 𝔩 hl).1 _).2 ⟨hsym.sub hs₁, ?_⟩
      rw [sliceRealPart_sub, hy₁, ← hsum, add_sub_cancel_left]
      exact hPb
    simpa using Submodule.add_mem_sup h₁ h₂
  · refine sup_le ?_ ?_
    · intro s hsl
      rw [(h7.2.2.2 𝔞 ha).1] at hsl
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨hsl.1, Submodule.mem_sup_left hsl.2⟩
    · intro s hsl
      rw [(h7.2.2.2 𝔩 hl).1] at hsl
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨hsl.1, Submodule.mem_sup_right hsl.2⟩

private lemma finrank_symmetric (S : Submodule ℂ (Pt g)) (hS : ∀ s, s ∈ S ↔ s.IsSymm) :
    Module.finrank ℂ S = g * (g + 1) / 2 := by
  let φ : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Pt g :=
    { toFun := fun f => Matrix.of fun i j => f s(i, j)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hinj : Function.Injective φ := by
    intro f₁ f₂ h
    funext z
    induction z using Sym2.ind with
    | h i j => exact congr_fun₂ h i j
  have hrange : LinearMap.range φ = S := by
    ext s
    rw [hS]
    constructor
    · rintro ⟨f, rfl⟩
      exact Matrix.IsSymm.ext fun i j => by simp [φ, Sym2.eq_swap]
    · intro hs
      refine ⟨Sym2.lift ⟨fun i j => s i j, fun i j => (hs.apply i j).symm⟩, ?_⟩
      ext i j
      simp [φ]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem specialDomainsAdmissible_holds : SpecialDomainsAdmissible := by
  intro g τ
  obtain ⟨𝔰, h𝔰, hrs𝔰⟩ := (L4_holds g).2.1
  have hcxSp : ∀ τ' ∈ siegel g, cx τ' ∈ rs 𝔰 := fun τ' hτ' =>
    (hrs𝔰 _).2 ((L1_holds g).1 τ' hτ').2.1
  have hadm : ∀ {𝔥 : Lie g} {τ' : Pt g}, Adm 𝔥 τ → τ' ∈ domain 𝔥 → Adm 𝔥 τ' := fun h h' =>
    ⟨h'.1, h.2.1, (mem_domain_iff h'.1).1 h'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝔥 h𝔥
    have hτ : τ ∈ siegel g := h𝔥.1
    refine ⟨𝔥 ⊓ 𝔰, ⟨hτ, fun A hA => (h𝔰 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, ?_⟩, ?_⟩
    · rw [realSpan_inf]
      exact ⟨(mem_domain_iff hτ).1 h𝔥, hcxSp τ hτ⟩
    · ext τ'
      constructor
      · intro h
        have hτ' := h.1
        rw [mem_domain_iff hτ', realSpan_inf] at h
        exact (mem_domain_iff hτ').2 (Submodule.mem_inf.1 h).1
      · intro h
        have hτ' := h.1
        rw [mem_domain_iff hτ'] at h ⊢
        rw [realSpan_inf]
        exact ⟨h, hcxSp τ' hτ'⟩
  · intro 𝔥 h
    have hN := isNormalised_of_admissible h
    have hτ := h.1
    have hmt := (L4_holds g).2.2.2.2 τ hτ
    have hle : mt τ ≤ 𝔥 := hmt.2 𝔥 h.2.2
    refine ⟨hN, ?_, fun τ' => ⟨fun h' => isNormalised_of_admissible (hadm h h'), mem_domain_of_normalises h⟩,
      fun τ' => ⟨hadm h, fun h' => (mem_domain_iff h'.1).2 h'.2.2⟩, weaklySpecialDim_mono τ hle,
      fun hmd => slice_eq_of_weaklySpecialDim_le (isNormalised_of_admissible hmt.1) hN hle hmd⟩
    ext τ'
    constructor
    · intro h'
      exact ⟨h'.1, sub_mem ((mem_domain_iff h'.1).1 h') h.2.2⟩
    · intro h'
      exact (mem_domain_iff h'.1).2 (by simpa using add_mem h'.2 h.2.2)
  · intro 𝔩 hl
    have hτ := hl.1
    obtain ⟨hmtAdm, hmtMin⟩ := (L4_holds g).2.2.2.2 τ hτ
    have hnorm : mt τ ≤ 𝔩.normalizer := hmtMin _ (((L4_holds g).2.2.1 𝔩 (cx τ)).2 hl.2.2)
    have hrs := realSpan_normalizingSum (mt τ) 𝔩 hnorm
    have hAdm : Adm (normalizingSum (mt τ) 𝔩 hnorm) τ := by
      refine ⟨hτ, inSymplecticLie_of_realSpan fun Y hY => ?_, ?_⟩
      · rw [hrs] at hY
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hY
        have h1 := isSymplecticLie_of_mem_realSpan_lie hmtAdm.2.1 ha
        have h2 := isSymplecticLie_of_mem_realSpan_lie hl.2.1 hb
        unfold IsSymplecticLie at h1 h2 ⊢
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc _ = (aᵀ * J (Fin g) ℝ + J (Fin g) ℝ * a) + (bᵀ * J (Fin g) ℝ + J (Fin g) ℝ * b) := by
              abel
          _ = 0 := by rw [h1, h2, add_zero]
      · rw [hrs]
        exact Submodule.mem_sup_left hmtAdm.2.2
    have hN := isNormalised_of_admissible hAdm
    have h7 := L7_holds g τ hτ
    refine ⟨_, hAdm, fun τ' h' => ?_, le_of_realSpan_le (hrs ▸ le_sup_left), ?_⟩
    · refine (mem_domain_iff h'.1).2 ?_
      have := add_mem (le_of_eq hrs.symm (Submodule.mem_sup_right h'.2) :
        cx τ' - cx τ ∈ rs (normalizingSum (mt τ) 𝔩 hnorm)) hAdm.2.2
      simpa using this
    · have key := Submodule.finrank_sup_add_finrank_inf_eq (slice (mt τ) τ) (slice 𝔩 τ)
      rw [← slice_eq_sup (isNormalised_of_admissible hmtAdm) hl hN hrs, (h7.2.2.2 _ hN).2.2.1,
        (h7.2.2.2 _ (isNormalised_of_admissible hmtAdm)).2.2.1, (h7.2.2.2 _ hl).2.2.1, inf_comm] at key
      exact key
  · intro hτ
    have hNbot : Nor ⊥ τ := by
      refine ⟨hτ, fun A hA => ?_, fun A hA => ?_⟩ <;>
        rw [LieSubalgebra.mem_bot] at hA <;> subst hA
      · simp [IsSymplecticLie]
      · simp [toR]
    have hA𝔰 : Adm 𝔰 τ := ⟨hτ, fun A hA => (h𝔰 A).1 hA, hcxSp τ hτ⟩
    refine ⟨hNbot, ?_, 𝔰, hA𝔰, ?_, ?_⟩
    · ext τ'
      constructor
      · rintro ⟨hτ', hd⟩
        rw [realSpan_bot, Submodule.mem_bot, sub_eq_zero] at hd
        exact (L1_holds g).2.1 hτ' hτ hd
      · rintro rfl
        exact ⟨hτ, by simp⟩
    · ext τ'
      exact ⟨fun h => h.1, fun h => (mem_domain_iff h).2 (hcxSp τ' h)⟩
    · have h7 := L7_holds g τ hτ
      rw [← (h7.2.2.2 𝔰 (isNormalised_of_admissible hA𝔰)).2.2.1]
      refine finrank_symmetric _ fun s => ?_
      rw [(h7.2.2.2 𝔰 (isNormalised_of_admissible hA𝔰)).1]
      exact ⟨And.left, fun hs => ⟨hs, (hrs𝔰 _).2 (h7.1 s hs).1⟩⟩

end SiegelZilberPink
