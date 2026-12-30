module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Tripod
public import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.Independence
public import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.HalfLevels

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.TensorTripod
open HCone HarderNarasimhan PP FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem length_inf_of_indep {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    lg (S ⊓ T) = lg S * lg T := by
  have inj : ∀ x, act M.W (sel K fun _ : Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((act_sel_apply_eq_comp _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← length_map_of_injective₂ _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.mem_map_selection_iff.trans (Iff.trans ⟨?_, fun hx => ?_⟩ mem_tens.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩

theorem intLab_ind (U : M.Sub Unit) : IsIntegerLabel (Fil.ind U : M.F) 1 := by
  refine ⟨fun a => ?_, Fil.ind_step_of_nonpos U (by norm_num), Fil.ind_step_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Fil.ind_step, h₀, h₁]

theorem exists_ev_node (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    act M.W (evRow (pt v) 2) (act M.W (formMat (nodeMat v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [act_act, evRow_mul_formMat]
  cases v <;> simp [act_apply, evRow, nodeMat, pt]

theorem le_cond {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (evRow (pt v) 2) ≤ U) :
    X ≤ (directSumSub fun j : Fin 2 => (Fil.ind U).step ((1 : ℕ) - j)).map (formMat (nodeMat v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := exists_ev_node (M := M) v
  have unit := (formMat_det (g := nodeMat v) (by simp [det_nodeMat]) 2).isUnit
  have e : act M.W (formMat (nodeMat v) 2) (act M.W (formMat (nodeMat v) 2)⁻¹ x) = x := by
    rw [act_act, Matrix.mul_nonsing_inv _ unit, act_one]
  refine ⟨_, (mem_directSumSub _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [Fil.ind_step_one, Pi.smul_def, hc] using this
  · simp [Fil.ind_step_of_nonpos]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem map_le_hInf_step (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (evRow (pt v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (evRow (pt s) 2) ≤ (hInf p N (fun v => Fil.ind (Λ v)) s).step (N.card - 1) := by
  set D := ofNodes N (fun v => Fil.ind (Λ v)) 1
  have idx : D.idx (N.card - 1) = 2 := by
    have : D.RR = N.card := by simp [D, Data.RR, ofNodes]
    rw [Data.idx, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [hInf_int p N _ s fun v _ => intLab_ind (Λ v), hFin, Data.hnCurve_fiber_step, idx, D.labelWordSubbundle_fib 2 (pt_ne_zero s)]
  refine Sub.map_mono _ (le_trans (le_iInf fun v => ?_) (D.Gam_le_hFam le_rfl))
  simpa only [D, ofNodes, (intLab_ind _).intPart] using le_cond (h _ (N.equivFin.symm v).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def diagForms (M : FiniteLengthSystem.{0} K) : (plane M).Sub (Fin 2) :=
  (flat (M := M.toPP)).symm (Sub.col (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def line (M : FiniteLengthSystem.{0} K) (s : OnePoint K) : (plane M).Sub Unit := (diagForms M).map (evRow (pt s) 2)

def vec (s : OnePoint K) : Fin 2 → K := ![(pt s).2, (pt s).1]

theorem mem_line {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (line M s).1 ↔ ∃ w : M.W, x = fun _ k => vec s k • w := by
  have ev : ∀ (y : Fin 2 → Fin 2 → M.W) (w : M.W), ((fun q : Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1 : K) else 0) • w) →
      act (Fin 2 → M.W) (evRow (pt s) 2) y = fun _ k => vec s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [act_apply, evRow, vec]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.mem_col.1 (mem_flat_symm.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1 : K) else 0) • w, mem_flat_symm.2 (Sub.mem_col.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩

theorem vec_det {s s' : OnePoint K} (h : s ≠ s') : vec s 0 * vec s' 1 - vec s 1 * vec s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [vec, pt, sub_eq_zero, eq_comm]

theorem line_inf {s s' : OnePoint K} (h : s ≠ s') : line M s ⊓ line M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := mem_line.1 hx.1
  obtain ⟨w', e⟩ := mem_line.1 hx.2
  have : (vec s 0 * vec s' 1 - vec s 1 * vec s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (vec s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (vec_det h)).1 this
  exact Sub.mem_bot.2 (funext fun _ => funext fun _ => smul_zero _)

theorem length_line (hM : M.mass = 1) (s : OnePoint K) : lg (line M s) = 1 / 2 := by
  have e : flat (M := M.toPP) (κ := Fin 2) (line M s) = Sub.col (fun q => vec s q.2) ⊤ := Sub.ext fun x => by
    refine mem_flat.trans (mem_line.trans (Iff.trans ?_ Sub.mem_col.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (length_plane (line M s)).trans ?_
  rw [e, Sub.col, length_map_of_injective₂, ← FiniteLengthSystem.mass, hM]
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, vec s k ≠ 0 := by cases s <;> simp [vec, pt]
  exact funext fun _ => by simpa [act_apply, hk] using congrFun hx ((), k)

theorem mass_plane (hM : M.mass = 1) : (plane M).mass = 1 := by
  rw [FiniteLengthSystem.mass, ← (toPlane M).app_top, length_toPlane, ← FiniteLengthSystem.mass, hM]

theorem line_stable (f : Module.End K M.W) (s : OnePoint K) : (line M s).Stable (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_line.1 hx
  exact mem_line.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end AbcFoundations.JetTheory.TensorTripod
