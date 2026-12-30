module

public import AbcConjecture.Foundations.JetTheory.Projections
import AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.StairFunctions
import AbcConjecture.Foundations.Preliminaries.Filtrations.ParallelSets
import AbcConjecture.Foundations.Preliminaries.HadamardSpaces.CentralLevels
import AbcConjecture.Foundations.JetTheory.Rigidity.ProductCones
import AbcConjecture.Foundations.JetTheory.Rigidity.DifferenceLaw
import AbcConjecture.Foundations.JetTheory.Rigidity.TwoGradings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def dRay (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)
def Near (Ξ x y : M.F) : Prop := dRay Ξ x y = 0
def diffLaw (x y : M.F) : Measure ℝ := (Fil.law2 x y).map fun q => q.1 - q.2

theorem rig (V u u' : M.F) (h : ip V (u ⊞₂ u') = ip V u + ip V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := FiniteLengthSystem.dist_box_smul_of_inner_add h t
private theorem inner_degeneration_eq_of_dist_eq {N : FiniteLengthSystem.{0} K} {d : FiniteLengthSystem.Degen M N} {u u' : M.F}
    (e : dist (d.fil u) (d.fil u') = dist u u') : ip (d.fil u) (d.fil u') = ip u u' := by
  rw [ip, ip, e, d.nrm_fil, d.nrm_fil]
private theorem inner_degeneration_box_smul {N : FiniteLengthSystem.{0} K} {d : FiniteLengthSystem.Degen M N} {V : M.F} {V' : N.F} (gr : FiniteLengthSystem.IsGrAlong d V V')
    (u u' : M.F) (t : ℝ≥0) : ip (d.fil u) (d.fil (u' ⊞₂ t • V)) = ip (d.fil u) (d.fil u') + t * ip u V := by
  rw [gr.fil_box_smul, gr.opp.inner_box_smul_of_keeps (gr.keeps u') (gr.keeps u), gr.ip_eq]
private theorem inner_box_smul_self (u V : M.F) (s : ℝ≥0) : ip (u ⊞₂ s • V) V = ip u V + s * nrm V ^ 2 := by
  obtain ⟨N, d, V', gr⟩ := FiniteLengthSystem.exists_grAlong M V
  rw [← gr.ip_eq, coneInner_comm, inner_degeneration_box_smul gr, coneInner_comm, gr.ip_eq, coneInner_self]
private theorem inner_box_smul_box_smul {V u u' : M.F} (h : ip V (u ⊞₂ u') = ip V u + ip V u') (s t : ℝ≥0) :
    ip (u ⊞₂ s • V) (u' ⊞₂ t • V) = ip u u' + t * ip u V + s * ip u' V + s * t * nrm V ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N, d, V', gr⟩ := FiniteLengthSystem.exists_grAlong M V
    refine (d.inner_le_inner_degeneration₂ _ _).trans_eq ?_
    rw [inner_degeneration_box_smul gr, coneInner_comm, inner_degeneration_box_smul gr, coneInner_comm, inner_degeneration_eq_of_dist_eq (gr.rig h), inner_box_smul_self]
    ring
  · refine le_of_eq_of_le ?_ (Rigidity.inner_box_box u (s • V) u' (t • V))
    rw [coneInner_smul_right, coneInner_smul_left, coneInner_smul_smul, coneInner_self, coneInner_comm V u']
    ring
theorem rig_box (V u u' : M.F) (h : ip V (u ⊞₂ u') = ip V u + ip V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have sq : nrm ((u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V)) ^ 2 = nrm ((u ⊞₂ u') ⊞₂ (s + t) • V) ^ 2 := by
    simp only [nrm_box_sq, inner_box_smul_box_smul h, coneInner_smul_right, nrm_smul, coneInner_comm _ V, h, NNReal.coe_add]
    ring
  refine (eq_box ((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 sq).ge ?_).symm
  have h₁ := Rigidity.inner_box_box (u ⊞₂ u') ((s + t) • V) u (s • V)
  have h₂ := Rigidity.inner_box_box (u ⊞₂ u') ((s + t) • V) u' (t • V)
  have h₃ := coneInner_box_superadditive u u u'
  have h₄ := coneInner_box_superadditive u' u u'
  rw [coneInner_self, coneInner_comm _ (_ ⊞₂ _)] at h₃ h₄
  rw [coneInner_comm u' u] at h₄
  rw [sq]
  simp only [nrm_box_sq, coneInner_smul_right, coneInner_smul_left, coneInner_self, nrm_smul, coneInner_comm _ V, h, NNReal.coe_add] at h₁ h₂ ⊢
  linarith
theorem rig_diffLaw (V u u' : M.F) (h : ip V (u ⊞₂ u') = ip V u + ip V u') :
    diffLaw (u ⊞₂ V) (u' ⊞₂ V) = diffLaw u u' := by
  obtain ⟨N, d, V', gr⟩ := FiniteLengthSystem.exists_grAlong M V
  have law : ∀ x y : M.F, dist (d.fil x) (d.fil y) = dist x y → Fil.law2 x y = Fil.law2 (d.fil x) (d.fil y) :=
    fun x y e => (Fil.law2_mapVal_of_inner _ _ _ (inner_degeneration_eq_of_dist_eq e).le).symm
  have box : ∀ x, d.fil (x ⊞₂ V) = d.fil x ⊞₂ d.fil V := fun x => d.fil_box (gr.ip_eq x)
  have e : dist (d.fil (u ⊞₂ V)) (d.fil (u' ⊞₂ V)) = dist (u ⊞₂ V) (u' ⊞₂ V) := by
    rw [box, box, gr.opp.dist_box (gr.keeps u) (gr.keeps u'), gr.rig h, ← rig V u u' h 1, one_smul]
  rw [diffLaw, diffLaw, law _ _ e, law _ _ (gr.rig h), box, box]
  exact Rigidity.map_sub_jointLaw_box gr.opp (gr.keeps u) (gr.keeps u')
theorem box_smul_smul (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  Fil.box_ray_assoc x V s t
theorem prod_cones {𝒦 𝒦' : Set M.F} (h𝒦 : IsCone 𝒦) (h𝒦' : IsCone 𝒦') (h : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦', ip x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ 𝒦') (hy' : y' ∈ 𝒦') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨Rigidity.prod_dist h𝒦 h𝒦' h hx hx' hy hy', Rigidity.inner_box_box_of_orthogonal h𝒦 h𝒦' h hx hx' hy hy', Rigidity.prod_box h𝒦 h𝒦' h hx hx' hy hy'⟩
private theorem inner_smul_box_smul_eq_add (x x' : M.F) (a c : ℝ≥0) :
    ip x' (a • x ⊞₂ c • x) = ip x' (a • x) + ip x' (c • x) := by
  simp only [smul_box_smul, coneInner_smul_right, NNReal.coe_add, add_mul]
private theorem pair_box (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [rig_box x' _ _ (inner_smul_box_smul_eq_add x x' a c), smul_box_smul]
theorem flat_pair (x x' : M.F) : FlatCone {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} where
  zero := ⟨0, 0, by simp⟩
  smul := by
    rintro c _ ⟨a, b, rfl⟩
    exact ⟨c * a, c * b, by rw [smul_box, mul_smul, mul_smul]⟩
  box := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, pair_box x x' a b c d⟩
  add := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [pair_box, inner_box_smul_box_smul (inner_smul_box_smul_eq_add x x' _ _), coneInner_smul_left, coneInner_smul_right, NNReal.coe_add]
    ring
theorem inner_smul_box_smul_eq_zero {u x x' : M.F} (h : ip u x = 0) (h' : ip u x' = 0) (h'' : ip u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) :
    ip u (a • x ⊞₂ b • x') = 0 := by
  have nonneg : ∀ c d : ℝ≥0, 0 ≤ ip u (c • x ⊞₂ d • x') := fun c d => by
    simpa [coneInner_smul_right, h, h'] using coneInner_box_superadditive u (c • x) (d • x')
  have sum := coneInner_box_superadditive u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [pair_box, add_comm b a, ← smul_box, coneInner_smul_right] at sum
  linarith [nonneg a b, nonneg b a, mul_nonpos_of_nonneg_of_nonpos (a + b).coe_nonneg h'']

theorem dRay_eq {N : FiniteLengthSystem.{0} K} {d : FiniteLengthSystem.Degen M N} {Ξ : M.F} {Ξ' : N.F} (h : FiniteLengthSystem.IsGrAlong d Ξ Ξ') (x y : M.F) :
    dRay Ξ x y = dist (d.fil x) (d.fil y) := (h.dist_eq_iInf x y).symm
private theorem dRay_le_dist (Ξ x y : M.F) (t : ℝ≥0) : dRay Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t
theorem tendsto_dRay (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (dRay Ξ x y)) :=
  tendsto_atTop_ciInf (antitone_dist_ray Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
theorem dRay_nonneg (Ξ x y : M.F) : 0 ≤ dRay Ξ x y := le_ciInf fun _ => dist_nonneg
theorem dRay_le (Ξ x y : M.F) : dRay Ξ x y ≤ dist x y := by simpa using dRay_le_dist Ξ x y 0
theorem dRay_comm (Ξ x y : M.F) : dRay Ξ x y = dRay Ξ y x := iInf_congr fun _ => dist_comm _ _
theorem dRay_triangle (Ξ x y z : M.F) : dRay Ξ x z ≤ dRay Ξ x y + dRay Ξ y z := by
  obtain ⟨N, d, Ξ', gr⟩ := FiniteLengthSystem.exists_grAlong M Ξ
  simp only [dRay_eq gr, dist_triangle]
theorem dRay_smul (Ξ x y : M.F) (c : ℝ≥0) : dRay Ξ (c • x) (c • y) = c * dRay Ξ x y := by
  obtain ⟨N, d, Ξ', gr⟩ := FiniteLengthSystem.exists_grAlong M Ξ
  simp only [dRay_eq gr, d.fil_smul, HCone.dist_smul]
theorem near_of_eq {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : Near Ξ x y :=
  le_antisymm ((dRay_le_dist Ξ x y t).trans_eq (dist_eq_zero.2 h)) (dRay_nonneg Ξ x y)
private theorem near_iff_fil {N : FiniteLengthSystem.{0} K} {d : FiniteLengthSystem.Degen M N} {Ξ : M.F} {Ξ' : N.F} (gr : FiniteLengthSystem.IsGrAlong d Ξ Ξ')
    {x y : M.F} : Near Ξ x y ↔ d.fil x = d.fil y := by rw [Near, dRay_eq gr, dist_eq_zero]
theorem Near.law {Ξ x y : M.F} (h : Near Ξ x y) : x.law = y.law ∧ nrm x = nrm y ∧ ip Ξ x = ip Ξ y := by
  obtain ⟨N, d, Ξ', gr⟩ := FiniteLengthSystem.exists_grAlong M Ξ
  have e := (near_iff_fil gr).1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.law_fil, e, d.law_fil]
  · rw [← d.nrm_fil, e, d.nrm_fil]
  · rw [coneInner_comm, ← gr.ip_eq, e, gr.ip_eq, coneInner_comm]
theorem near_zero {x y : M.F} : Near 0 x y ↔ x = y := by simp [Near, dRay]
section Kept
variable {Ξ Ξ' : M.F} (hΞ : Fil.Opp Ξ Ξ')
include hΞ
theorem dRay_kept {y y' : M.F} (hy : Fil.Keeps Ξ Ξ' y) (hy' : Fil.Keeps Ξ Ξ' y') : dRay Ξ y y' = dist y y' := by
  simp only [dRay, (hΞ.smul _).dist_box (hΞ.smul_keeps hy _) (hΞ.smul_keeps hy' _), ciInf_const]
private theorem inner_degeneration_eq_of_keeps {N : FiniteLengthSystem.{0} K} {d : FiniteLengthSystem.Degen M N} {V' : N.F} (gr : FiniteLengthSystem.IsGrAlong d Ξ V') {y y' : M.F}
    (hy : Fil.Keeps Ξ Ξ' y) (hy' : Fil.Keeps Ξ Ξ' y') : ip (d.fil y) (d.fil y') = ip y y' :=
  inner_degeneration_eq_of_dist_eq ((dRay_eq gr y y').symm.trans (dRay_kept hΞ hy hy'))
theorem inner_le_inner_add_dRay_mul_norm {x y u : M.F} (hy : Fil.Keeps Ξ Ξ' y) (hu : Fil.Keeps Ξ Ξ' u) :
    ip x u ≤ ip y u + dRay Ξ x y * nrm u := by
  obtain ⟨N, d, V', gr⟩ := FiniteLengthSystem.exists_grAlong M Ξ
  have lip := product_sub_product_le (d.fil u) (d.fil x) (d.fil y)
  rw [inner_degeneration_eq_of_keeps hΞ gr hu hy, d.nrm_fil, ← dRay_eq gr, coneInner_comm u y] at lip
  linarith [d.inner_le_inner_degeneration₂ u x, coneInner_comm u x]
theorem near_inner_le_and_near_box {x x' y y' : M.F} (hy : Fil.Keeps Ξ Ξ' y) (hy' : Fil.Keeps Ξ Ξ' y') (h : Near Ξ x y) (h' : Near Ξ x' y') :
    ip x x' ≤ ip y y' ∧ (ip y y' ≤ ip x x' → Near Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V', gr⟩ := FiniteLengthSystem.exists_grAlong M Ξ
  rw [near_iff_fil gr] at h h' ⊢
  have kept := inner_degeneration_eq_of_keeps hΞ gr hy hy'
  have e : ip (d.fil x) (d.fil x') = ip y y' := by rw [h, h', kept]
  refine ⟨(d.inner_le_inner_degeneration₂ x x').trans_eq e, fun le => ?_⟩
  rw [d.fil_box (le_antisymm (e.trans_le le) (d.inner_le_inner_degeneration₂ x x')), d.fil_box kept, h, h']
theorem nrm_bar_dRay {x y : ℕ → M.F} (hy : ∀ i, Fil.Keeps Ξ Ξ' (y i)) (h : ∀ i, Near Ξ (x i) (y i)) (N : ℕ) :
    nrm (bar x N) ^ 2 + dRay Ξ (bar x N) (bar y N) ^ 2 ≤ nrm (bar y N) ^ 2 := by
  obtain ⟨N', d, V', gr⟩ := FiniteLengthSystem.exists_grAlong M Ξ
  have e : ∀ i, d.fil (x i) = d.fil (y i) := fun i => (near_iff_fil gr).1 (h i)
  have map : d.fil (bar y N) = bar (fun i => d.fil (y i)) N :=
    map_bar_on hΞ.cconv_keeps (fun u hu u' hu' => (dRay_eq gr u u').symm.trans (dRay_kept hΞ hu hu')) hy N
  have pos : (0 : ℝ) < N + 1 := by positivity
  have var := bary_spec (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.fil (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.fil (bar x N))
  have lip : ∑ i ∈ Finset.range (N + 1), dist (d.fil (bar x N)) (d.fil (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (bar x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← dRay_eq gr]
    exact pow_le_pow_left₀ (dRay_nonneg _ _ _) (dRay_le _ _ _) 2
  have hx := (bar_spec x N).2.1
  have hy' := (bar_spec (fun i => d.fil (y i)) N).2.1
  simp only [← e, d.nrm_fil] at hy'
  simp only [e] at hy'
  rw [← bar, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hy', ← map, ← dRay_eq gr,
    d.nrm_fil] at var
  linarith [div_le_div_of_nonneg_right lip pos.le]
end Kept
theorem near_box_end {Ξ V V₁ V₂ x x' : M.F} (h : Near Ξ x x') (o₁ : Fil.Opp V V₁) (o₂ : Fil.Opp V V₂)
    (k₁ : Fil.Keeps V V₁ x) (k₁' : Fil.Keeps V V₁ Ξ) (k₂ : Fil.Keeps V V₂ x') (k₂' : Fil.Keeps V V₂ Ξ) :
    Near (Ξ ⊞₂ V) x x' := by
  refine le_antisymm (le_of_le_of_eq (le_ciInf fun t => (dRay_le_dist _ x x' t).trans ?_) h) (dRay_nonneg _ _ _)
  rw [smul_box, ← (o₁.smul t).box_assoc (o₁.smul_keeps k₁ t) (o₁.smul_keeps (o₁.keeps_smul k₁' t) t),
    ← (o₂.smul t).box_assoc (o₂.smul_keeps k₂ t) (o₂.smul_keeps (o₂.keeps_smul k₂' t) t)]
  simpa using dist_box (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem two_gradings {a b b' : M.F} (h : Fil.Opp a b) (h' : Fil.Opp a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, Fil.Keeps a b (x i) ∧ Fil.Keeps a b' (x i))
    (hy : ∀ k, Fil.Keeps a b (y k) ∧ Fil.Keeps a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    FiniteLengthSystem.lg (M := M) ((⨆ i, PP.Sub.col (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, PP.Sub.col (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    FiniteLengthSystem.lg (M := M) ((⨆ i, PP.Sub.col (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, PP.Sub.col (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  Rigidity.two_gradings h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end AbcFoundations.JetTheory
