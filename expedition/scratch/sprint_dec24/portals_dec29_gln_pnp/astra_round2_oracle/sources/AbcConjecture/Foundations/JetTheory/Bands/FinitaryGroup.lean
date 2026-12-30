module

public import AbcConjecture.Foundations.HadamardValuedLattices
import AbcConjecture.Foundations.JetTheory.Bands.FrameAlgebra.LinearAlgebra
import AbcConjecture.Foundations.JetTheory.Bands.FrameAlgebra.ProjectiveLine

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable (p : ℕ) [Fact p.Prime]
abbrev Vec := ℕ →₀ ZMod p
abbrev Form := Module.Dual (ZMod p) (Vec p)
def e (n : ℕ) : Vec p := Finsupp.single n 1
def eStar (n : ℕ) : Form p := Finsupp.lapply n
theorem eventually_mul_fixes_basis {g h : Vec p ≃ₗ[ZMod p] Vec p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h₁ h₂
  simp [LinearEquiv.mul_apply, h₁, h₂]
theorem eventually_inv_fixes_basis {g : Vec p ≃ₗ[ZMod p] Vec p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
def FinitaryGL : Subgroup (Vec p ≃ₗ[ZMod p] Vec p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := eventually_mul_fixes_basis p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := eventually_inv_fixes_basis p
def FinForm (φ : Form p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev coact (g : FinitaryGL p) (φ : Form p) : Form p := φ ∘ₗ g.1.symm.toLinearMap
def vecAt : OnePoint (ZMod p) → Vec p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def formAt : OnePoint (ZMod p) → Form p
  | OnePoint.infty => eStar p 0
  | (s : ZMod p) => s • eStar p 0 - eStar p 1

private theorem ext_e {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : Vec p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem FinitaryGL.ext_e {g h : FinitaryGL p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (AbcFoundations.JetTheory.ext_e H))

private theorem eStar_apply (n : ℕ) (v : Vec p) : eStar p n v = v n := rfl

private theorem coact_apply (g : FinitaryGL p) (φ : Form p) (v : Vec p) : coact g φ v = φ (g.1.symm v) := rfl

private theorem coact_eq_iff {g : FinitaryGL p} {φ ψ : Form p} : coact g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [coact_apply, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [coact_apply, ← h, LinearEquiv.apply_symm_apply]

private theorem coact_eq_of_e {g : FinitaryGL p} {φ ψ : Form p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    coact g φ = ψ :=
  coact_eq_iff.2 (LinearMap.congr_fun (ext_e (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))

private theorem coact_mul (g h : FinitaryGL p) (φ : Form p) : coact (g * h) φ = coact g (coact h φ) := rfl

private theorem eventually_apply_eq_zero (v : Vec p) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn

theorem e_ne_zero (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem eStar_e (i j : ℕ) : eStar p i (e p j) = if i = j then 1 else 0 := by
  simp [eStar, e, Finsupp.single_apply, eq_comm]
theorem finForm_eStar (n : ℕ) : FinForm p (eStar p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
theorem FinForm.coact {φ : Form p} (h : FinForm p φ) (g : FinitaryGL p) : FinForm p (coact g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (coact_eq_iff.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, eventually_inv_fixes_basis p g.2] with n h₁ h₂
  rw [coact_apply, show g.1.symm (e p n) = e p n from h₂, h₁]
theorem FinForm.smul {φ : Form p} (h : FinForm p φ) {c : ZMod p} (hc : c ≠ 0) : FinForm p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, _root_.smul_zero]

private def planeInc : (Fin 2 → ZMod p) →ₗ[ZMod p] Vec p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def planeProjection : Vec p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![eStar p 1, eStar p 0]

private theorem planeInc_apply (x : Fin 2 → ZMod p) : planeInc x = x 1 • e p 0 + x 0 • e p 1 := rfl

private theorem planeProjection_inc (x : Fin 2 → ZMod p) : planeProjection (planeInc x) = x := by
  ext i
  fin_cases i <;> simp [planeProjection, planeInc_apply]

private theorem planeProjection_e {n : ℕ} (hn : 2 ≤ n) : planeProjection (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [planeProjection] <;> omega

private theorem eStar_planeInc {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : eStar p n (planeInc x) = 0 := by
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  simp [planeInc_apply, h₀, h₁]

private theorem vecAt_eq (s : OnePoint (ZMod p)) : vecAt s = planeInc (FrameAlgebra.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [planeInc_apply]
  · rename_i s
    change e p 0 + s • e p 1 = _
    simp [planeInc_apply]

private theorem formAt_apply (s : OnePoint (ZMod p)) (v : Vec p) :
    formAt s v = FrameAlgebra.wedge (FrameAlgebra.rep s) (planeProjection v) := by
  induction s using OnePoint.rec
  · change eStar p 0 v = _
    simp [planeProjection, FrameAlgebra.wedge]
  · rename_i s
    change (s • eStar p 0 - eStar p 1) v = _
    simp [planeProjection, FrameAlgebra.wedge]

private theorem formAt_vecAt' {s t : OnePoint (ZMod p)} : formAt s (vecAt t) = 0 ↔ s = t := by
  rw [formAt_apply, vecAt_eq, planeProjection_inc, FrameAlgebra.wedge_rep_eq_zero]

private theorem exists_node_ne (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩

theorem vecAt_ne_zero (s : OnePoint (ZMod p)) : vecAt s ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_node_ne s
  exact fun h => ht (formAt_vecAt'.1 (by rw [h, map_zero]))
theorem finForm_formAt (s : OnePoint (ZMod p)) : FinForm p (formAt s) := by
  obtain ⟨t, ht⟩ := exists_node_ne s
  refine ⟨fun h => ht (formAt_vecAt'.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [formAt_apply, planeProjection_e hn, FrameAlgebra.wedge]
theorem formAt_vecAt {s t : OnePoint (ZMod p)} : formAt s (vecAt t) = 0 ↔ s = t := formAt_vecAt'
theorem FinitaryGL.coact_eStar (g : FinitaryGL p) : ∀ᶠ n in atTop, coact g (eStar p n) = eStar p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => eventually_apply_eq_zero _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn hNn
  refine coact_eq_of_e fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [eStar_apply, hn i (Finset.mem_range.2 hi), eStar_e, ite_eq_right (by omega)]
  · rw [hN i hi]

private theorem FinitaryGL.exists_exchange {n : ℕ} (v w : Fin n → Vec p) (φ ψ : Fin n → Form p)
    (hφ : ∀ i, FinForm p (φ i)) (hψ : ∀ i, FinForm p (ψ i))
    (hφv : ∀ i j, φ i (v j) = if i = j then 1 else 0) (hψw : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (hψv : ∀ i j, ψ i (v j) = 0) :
    ∃ g : FinitaryGL p, ∀ i, g.1 (v i) = w i ∧ AbcFoundations.JetTheory.coact g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := FrameAlgebra.exists_exchange v w φ ψ hφv hψw hφw hψv
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2

theorem FinitaryGL.exists_frame {n : ℕ} (v : Fin n → Vec p) (φ : Fin n → Form p) (hφ : ∀ i, FinForm p (φ i))
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : FinitaryGL p, ∀ i : Fin n, g.1 (e p i) = v i ∧ coact g (eStar p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => eventually_apply_eq_zero (v i))).and (eventually_ge_atTop n))
  have hnN : n ≤ N := (hN N le_rfl).2
  have hfar : ∀ i j : Fin n, eStar p (N + i) (e p (N + j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := FinitaryGL.exists_exchange (fun i : Fin n => e p i) (fun i => e p (N + i))
    (fun i => eStar p i) (fun i => eStar p (N + i)) (fun i => finForm_eStar _) (fun i => finForm_eStar _)
    (fun i j => by simp [Fin.ext_iff]) hfar
    (fun i j => by rw [eStar_e, ite_eq_right (by omega)]) (fun i j => by rw [eStar_e, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := FinitaryGL.exists_exchange (fun i : Fin n => e p (N + i)) v (fun i => eStar p (N + i)) φ
    (fun i => finForm_eStar _) hφ hfar h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [coact_mul, (hg₁ i).2, (hg₂ i).2]

private theorem exists_trunc (φ : Form p) (N : ℕ) : ∃ ψ : Form p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : Vec p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v hv => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ : φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := ext_e fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (hv n h)), ← hφ]

theorem exists_dual_forms {n : ℕ} (v : Fin n → Vec p) (hv : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → Form p, (∀ i, FinForm p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := FrameAlgebra.exists_forms v hv
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_apply_eq_zero (v i))
  choose ψ hfin hψ using fun i => exists_trunc (φ i) N
  have hdual : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using hdual i i, hfin i⟩, hdual⟩
theorem exists_dual_vecs {n : ℕ} (φ : Fin n → Form p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → Vec p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := FrameAlgebra.exists_vecs φ hφ
theorem FinitaryGL.exists_nodes {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : FinitaryGL p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ coact g (eStar p n) = eStar p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (vecAt c) = r • vecAt (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ coact g (formAt c) = r • formAt (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := FrameAlgebra.exists_triple h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := FrameAlgebra.exists_extendHom (planeProjection_inc (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA : ∀ v, ρ A v = v + planeInc (γ.val.mulVec (planeProjection v) - planeProjection v) := hρ A
  have hfix : ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, planeProjection_e hn]
  have hpr : ∀ v, planeProjection (ρ A v) = γ.val.mulVec (planeProjection v) := fun v => by
    rw [hA, map_add, planeProjection_inc, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, coact_eq_iff.2 fun v => ?_⟩, fun c => ?_⟩
  · change eStar p n (ρ A v) = _
    rw [hA, map_add, eStar_planeInc hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := FrameAlgebra.mulVec_rep γ c
  have hdet : γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r / γ.val.det, div_ne_zero hr hdet, coact_eq_iff.2 fun v => ?_⟩
  · change ρ A (vecAt c) = r • vecAt (γ • c)
    rw [hA, vecAt_eq, vecAt_eq, planeProjection_inc, map_sub, add_sub_cancel, hγ, _root_.map_smul]
  · change (r / γ.val.det) * formAt (γ • c) (ρ A v) = _
    have := FrameAlgebra.wedge_mulVec γ.val (FrameAlgebra.rep c) (planeProjection v)
    rw [hγ, FrameAlgebra.wedge_smul_left] at this
    rw [formAt_apply, formAt_apply, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ hdet]

theorem perm_mem (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ FinitaryGL p := by
  filter_upwards [h] with n hn
  simp [e, hn]
def finitaryPerm (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : FinitaryGL p := ⟨_, perm_mem σ h⟩
theorem swap_fin (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
def finitarySwap (p : ℕ) [Fact p.Prime] (i j : ℕ) : FinitaryGL p := finitaryPerm (Equiv.swap i j) (swap_fin i j)
@[simp] theorem finitaryPerm_basis (σ h n) : (finitaryPerm (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [finitaryPerm, e]
@[simp] theorem coact_finitaryPerm_dualBasis (σ h n) : coact (finitaryPerm (p := p) σ h) (eStar p n) = eStar p (σ n) :=
  coact_eq_of_e fun m => by simp

def upV (ι : ℕ ↪ ℕ) : Vec p →ₗ[ZMod p] Vec p := Finsupp.lmapDomain _ _ ι
def upF (ι : ℕ ↪ ℕ) (φ : Form p) : Form p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def shE : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem succEmbedding_apply (n : ℕ) : shE n = n + 1 := rfl
private def restrictCoords (ι : ℕ ↪ ℕ) : Vec p →ₗ[ZMod p] Vec p := Finsupp.lcomapDomain ι ι.injective

private theorem down_apply (ι : ℕ ↪ ℕ) (v : Vec p) (n : ℕ) : restrictCoords ι v n = v (ι n) := rfl

private theorem down_up (ι : ℕ ↪ ℕ) (v : Vec p) : restrictCoords ι (upV ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n

private theorem down_e (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : restrictCoords ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩

private theorem extendForm_apply (ι : ℕ ↪ ℕ) (φ : Form p) (v : Vec p) : upF ι φ v = φ (restrictCoords ι v) := rfl

private theorem extendForm_basis_of_notMem_range (ι : ℕ ↪ ℕ) (φ : Form p) {n : ℕ} (h : n ∉ Set.range ι) : upF ι φ (e p n) = 0 := by
  rw [extendForm_apply, down_e ι h, map_zero]

private theorem eStar_up (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : Vec p) : eStar p n (upV ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h

private theorem eventually_of_range (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩ : n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩

@[simp] theorem up_e (ι : ℕ ↪ ℕ) (n) : upV ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem extendForm_dualBasis (ι : ℕ ↪ ℕ) (n) : upF ι (eStar p n) = eStar p (ι n) :=
  LinearMap.ext fun v => down_apply ι v n
@[simp] theorem extendForm_extendVec (ι : ℕ ↪ ℕ) (φ : Form p) (v) : upF ι φ (upV ι v) = φ v := by
  rw [extendForm_apply, down_up]
theorem up_injective (ι : ℕ ↪ ℕ) : Function.Injective (upV (p := p) ι) :=
  Function.LeftInverse.injective (down_up ι)
theorem FinForm.upF {φ : Form p} (h : FinForm p φ) (ι : ℕ ↪ ℕ) : FinForm p (upF ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), eventually_of_range ι ?_ fun n hn => extendForm_basis_of_notMem_range ι φ hn⟩
  · rw [← extendForm_extendVec ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← up_e, extendForm_extendVec, hn]
theorem exists_reidx (ι : ℕ ↪ ℕ) : ∃ ρ : FinitaryGL p →* FinitaryGL p, ∀ g,
    (∀ v, (ρ g).1 (upV ι v) = upV ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := FrameAlgebra.exists_extendHom (down_up (p := p) ι)
  have hup : ∀ g v, ρ g (upV ι v) = upV ι (g v) := fun g v => by
    rw [hρ, down_up, map_sub, add_sub_cancel]
  have hout : ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, down_e ι hn]
  have hmem : ∀ g : FinitaryGL p, ρ g.1 ∈ FinitaryGL p := fun g => by
    refine eventually_of_range ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← up_e, hup, hn]
  exact ⟨(ρ.comp (FinitaryGL p).subtype).codRestrict _ hmem, fun g => ⟨hup g.1, hout g.1⟩⟩
def reidx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : FinitaryGL p →* FinitaryGL p := (exists_reidx ι).choose
theorem reidx_up (ι : ℕ ↪ ℕ) (g : FinitaryGL p) (v) : (reidx p ι g).1 (upV ι v) = upV ι (g.1 v) :=
  ((exists_reidx ι).choose_spec g).1 v
theorem reidx_e (ι : ℕ ↪ ℕ) (g : FinitaryGL p) {n} (h : n ∉ Set.range ι) : (reidx p ι g).1 (e p n) = e p n :=
  ((exists_reidx ι).choose_spec g).2 n h
theorem coact_reindex_extendForm (ι : ℕ ↪ ℕ) (g : FinitaryGL p) (φ) : coact (reidx p ι g) (upF ι φ) = upF ι (coact g φ) := by
  refine coact_eq_of_e fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← up_e, reidx_up, extendForm_extendVec, extendForm_extendVec, coact_apply, LinearEquiv.symm_apply_apply]
  · rw [reidx_e ι g h, extendForm_basis_of_notMem_range ι _ h, extendForm_basis_of_notMem_range ι _ h]
theorem reidx_eStar (ι : ℕ ↪ ℕ) (g : FinitaryGL p) {n} (h : n ∉ Set.range ι) :
    coact (reidx p ι g) (eStar p n) = eStar p n := by
  refine coact_eq_of_e fun m => ?_
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← up_e, reidx_up, eStar_up ι h, eStar_up ι h]
  · rw [reidx_e ι g hm]
private theorem reidx_eq {ι : ℕ ↪ ℕ} {g h : FinitaryGL p} (h₁ : ∀ n, h.1 (e p (ι n)) = upV ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : reidx p ι g = h := by
  refine FinitaryGL.ext_e fun n => ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← up_e, reidx_up]
  · rw [h₂ n hn, reidx_e ι g hn]
theorem reindex_finitarySwap (ι : ℕ ↪ ℕ) (i j) : reidx p ι (finitarySwap p i j) = finitarySwap p (ι i) (ι j) := by
  refine reidx_eq (fun n => ?_) fun n hn => ?_
  · rw [finitarySwap, finitarySwap, finitaryPerm_basis, finitaryPerm_basis, up_e, ι.injective.swap_apply]
  · rw [finitarySwap, finitaryPerm_basis, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]

private theorem notMem_range_succEmbedding {n : ℕ} : n ∉ Set.range shE ↔ n = 0 := by
  cases n <;> simp

private theorem up_down_sh {v : Vec p} (h : eStar p 0 v = 0) : upV shE (restrictCoords shE v) = v := by
  ext n
  cases n with
  | zero => exact (eStar_up shE (notMem_range_succEmbedding.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (down_up shE (restrictCoords shE v)) n

theorem mem_range_reidx_shadowBounds (g : FinitaryGL p) (h : g.1 (e p 0) = e p 0) (h' : coact g (eStar p 0) = eStar p 0) :
    ∃ g', reidx p shE g' = g := by
  have h0 : ∀ v, eStar p 0 (upV shE v) = 0 := eStar_up shE (notMem_range_succEmbedding.2 rfl)
  have hg : ∀ v, upV shE (restrictCoords shE (g.1 (upV shE v))) = g.1 (upV shE v) := fun v =>
    up_down_sh ((coact_eq_iff.1 h' _).trans (h0 v))
  have hg' : ∀ v, upV shE (restrictCoords shE (g.1.symm (upV shE v))) = g.1.symm (upV shE v) := fun v =>
    up_down_sh ((LinearMap.congr_fun h' _).trans (h0 v))
  let A : Vec p ≃ₗ[ZMod p] Vec p := LinearEquiv.ofLinearMap (restrictCoords shE ∘ₗ g.1.toLinearMap ∘ₗ upV shE)
    (restrictCoords shE ∘ₗ g.1.symm.toLinearMap ∘ₗ upV shE)
    (LinearMap.ext fun v => by simp [hg', down_up]) (LinearMap.ext fun v => by simp [hg, down_up])
  have hA : ∀ v, upV shE (A v) = g.1 (upV shE v) := hg
  refine ⟨⟨A, ?_⟩, reidx_eq (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact up_injective shE (by rw [hA, up_e, succEmbedding_apply, hn])
  · rw [← up_e, ← hA]
  · rw [notMem_range_succEmbedding.1 hn, h]

private theorem exists_perm (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, swap_fin (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]

private theorem perm_far {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ} (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h

private theorem finitaryPerm_eq_extendVec {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i) {v : Vec p}
    (hv : ∀ m ≥ n, v m = 0) : (finitaryPerm σ hfin).1 v = upV ι v := by
  have h : (finitaryPerm (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    ext_e fun m => (finitaryPerm_basis σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (hv m hnm)

theorem exists_approx (ι : ℕ ↪ ℕ) : ∃ c : ℕ → FinitaryGL p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = upV ι v) ∧
    (∀ φ, FinForm p φ → ∀ᶠ n in atTop, coact (c n) φ = upF ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = reidx p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ coact (c n) (eStar p (f n)) = eStar p m := by
  choose σ hfin hσ using exists_perm ι
  refine ⟨fun n => finitaryPerm (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (eventually_apply_eq_zero v)] with n hn
    exact finitaryPerm_eq_extendVec (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine coact_eq_of_e fun k => ?_
    rw [finitaryPerm_basis]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← up_e, extendForm_extendVec]
    rcases perm_far (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [extendForm_basis_of_notMem_range ι φ h, hn k hk]
    · rw [h, ← up_e, extendForm_extendVec, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (eventually_apply_eq_zero _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn hNn
    rw [mul_inv_eq_iff_eq_mul]
    refine FinitaryGL.ext_e fun k => ?_
    change (finitaryPerm (σ n) (hfin n)).1 (g.1 (e p k)) = (reidx p ι g).1 ((finitaryPerm (σ n) (hfin n)).1 (e p k))
    rw [finitaryPerm_basis]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← up_e, reidx_up]
      rcases lt_or_ge k N with hkN | hkN
      · exact finitaryPerm_eq_extendVec (hfin n) (hσ n) (hn k (Finset.mem_range.2 hkN))
      · rw [hN k hkN, finitaryPerm_basis, up_e, hσ n k hk]
    rw [hN k (hNn.trans hk), finitaryPerm_basis]
    rcases perm_far (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [reidx_e ι g h]
    · rw [h, ← up_e, reidx_up, hN j (hNn.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩

def toForm (u : Vec p) : Form p := Finsupp.linearCombination (ZMod p) u

private theorem toForm_apply_e (u : Vec p) (n : ℕ) : toForm u (e p n) = u n := by simp [toForm, e]

private theorem toForm_injective : Function.Injective (toForm (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← toForm_apply_e, h, toForm_apply_e]

private theorem toForm_zero : toForm (0 : Vec p) = 0 := ext_e fun n => toForm_apply_e 0 n

private theorem exists_toForm_eq {φ : Form p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, toForm u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, ext_e fun n => toForm_apply_e _ n⟩

theorem exists_toVec (φ : Form p) : ∃ u : Vec p, FinForm p φ → toForm u = φ := by
  by_cases h : FinForm p φ
  · exact (exists_toForm_eq h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
def toVec (φ : Form p) : Vec p := (exists_toVec φ).choose
theorem toForm_toVec {φ : Form p} (h : FinForm p φ) : toForm (toVec φ) = φ := (exists_toVec φ).choose_spec h
theorem finForm_toForm {u : Vec p} (h : u ≠ 0) : FinForm p (toForm u) :=
  ⟨fun h₀ => h (toForm_injective (h₀.trans toForm_zero.symm)),
    (eventually_apply_eq_zero u).mono fun n hn => (toForm_apply_e u n).trans hn⟩
theorem toVec_toForm {u : Vec p} (h : u ≠ 0) : toVec (toForm u) = u :=
  toForm_injective (toForm_toVec (finForm_toForm h))
theorem toVec_ne_zero {φ : Form p} (h : FinForm p φ) : toVec φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← toForm_toVec h, h₀, toForm_zero])
theorem toForm_add (u v : Vec p) : toForm (u + v) = toForm u + toForm v :=
  ext_e fun n => by simp [toForm_apply_e]
theorem toForm_smul (c : ZMod p) (u : Vec p) : toForm (c • u) = c • toForm u :=
  ext_e fun n => by simp [toForm_apply_e]
@[simp] theorem toForm_e (n) : toForm (e p n) = eStar p n :=
  ext_e fun m => by rw [toForm_apply_e, ← eStar_apply, eStar_e, eStar_e, if_congr eq_comm rfl rfl]

private def toFormL : Vec p →ₗ[ZMod p] Form p where
  toFun := toForm
  map_add' := toForm_add
  map_smul' := toForm_smul

theorem toForm_comm (u v : Vec p) : toForm u v = toForm v u := by
  have h : toFormL.flip v = toForm v := ext_e fun n => by
    change toForm (e p n) v = _
    rw [toForm_e, toForm_apply_e, eStar_apply]
  exact LinearMap.congr_fun h u
@[simp] theorem toVec_eStar (n) : toVec (eStar p n) = e p n := by
  rw [← toForm_e, toVec_toForm (e_ne_zero n)]
theorem toForm_up (ι : ℕ ↪ ℕ) (u : Vec p) : toForm (upV ι u) = upF ι (toForm u) := by
  refine ext_e fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [toForm_apply_e, ← down_apply, down_up, ← up_e, extendForm_extendVec, toForm_apply_e]
  · rw [toForm_apply_e, extendForm_basis_of_notMem_range ι _ h, ← eStar_apply, eStar_up ι h]

private theorem exists_contra (g : FinitaryGL p) :
    ∃ T : Vec p →ₗ[ZMod p] Vec p, ∀ v, toForm (T v) = coact g (toForm v) := by
  choose t ht using fun n => exists_toForm_eq ((finForm_eStar (p := p) n).coact g).2
  have h : toFormL ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ toFormL :=
    ext_e fun n => by
      change toForm (Finsupp.linearCombination (ZMod p) t (e p n)) = coact g (toForm (e p n))
      rw [toForm_e, ← ht, e, Finsupp.linearCombination_single, _root_.one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩

theorem exists_tau : ∃ τ : FinitaryGL p →* FinitaryGL p, ∀ g u, coact (τ g) (toForm u) = toForm (g.1 u) := by
  choose T hT using exists_contra (p := p)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    toForm_injective (by rw [hT, hT, hT, coact_mul])
  have hone : ∀ v, T 1 v = v := fun v => toForm_injective (hT 1 v)
  let E : FinitaryGL p → (Vec p ≃ₗ[ZMod p] Vec p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact hone v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact hone v))
  have hmem : ∀ g, E g ∈ FinitaryGL p := fun g => by
    filter_upwards [FinitaryGL.coact_eStar g] with n hn
    exact toForm_injective ((hT g _).trans (by rw [toForm_e, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => coact_eq_iff.2 fun v => ?_⟩
  change toForm (g.1 u) (T g v) = toForm u v
  rw [toForm_comm, hT, coact_apply, LinearEquiv.symm_apply_apply, toForm_comm]
def tau (p : ℕ) [Fact p.Prime] : FinitaryGL p →* FinitaryGL p := exists_tau.choose
theorem coact_tau (g : FinitaryGL p) (u) : coact (tau p g) (toForm u) = toForm (g.1 u) := exists_tau.choose_spec g u

private theorem toForm_tau (g : FinitaryGL p) (v : Vec p) : toForm ((tau p g).1 v) = coact g (toForm v) := by
  refine (coact_eq_iff.2 fun u => ?_).symm
  rw [toForm_comm, coact_eq_iff.1 (coact_tau g u), toForm_comm]

private theorem tau_eq {g h : FinitaryGL p} (H : ∀ n, coact g (eStar p n) = toForm (h.1 (e p n))) : tau p g = h :=
  FinitaryGL.ext_e fun n => toForm_injective (by rw [toForm_tau, toForm_e, H])

theorem tau_tau (g : FinitaryGL p) : tau p (tau p g) = g := tau_eq fun n => by rw [← toForm_e, coact_tau]
theorem tau_toVec (g : FinitaryGL p) {φ} (h : FinForm p φ) : (tau p g).1 (toVec φ) = toVec (coact g φ) :=
  toForm_injective (by rw [toForm_tau, toForm_toVec h, toForm_toVec (h.coact g)])
theorem tau_reidx (ι : ℕ ↪ ℕ) (g : FinitaryGL p) : tau p (reidx p ι g) = reidx p ι (tau p g) := by
  refine tau_eq fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← up_e, reidx_up, toForm_up, toForm_tau, toForm_e, ← coact_reindex_extendForm, extendForm_dualBasis]
  · rw [reidx_eStar ι g h, reidx_e ι _ h, toForm_e]

end AbcFoundations.JetTheory
