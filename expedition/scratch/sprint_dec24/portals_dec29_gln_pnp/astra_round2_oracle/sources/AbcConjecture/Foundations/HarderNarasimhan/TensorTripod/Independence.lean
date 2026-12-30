module

public import AbcConjecture.Foundations.HarderNarasimhan.Additivity
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Power
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.TensorTripod
open HarderNarasimhan PP FiniteLengthSystem
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem exists_range_of_stable {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (act W t) ⊤ := by
  classical
  let B : Submodule K (μ → K) :=
    { carrier := {b | ∀ w : W, (fun i => b i • w) ∈ T}
      add_mem' := fun ha hb w => by simp only [Pi.add_apply, add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem' := fun w => by simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
      smul_mem' := fun c _ hb w => by simp only [Pi.smul_apply, smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g, hg⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e := (Module.finBasis K B).equivFun
  let t := LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left : ∀ b : B, g b = b := fun b => LinearMap.congr_fun hg b
  have fix : ∀ b ∈ B, (t * s).mulVec b = b := fun b hb => by
    simp [t, s, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, left ⟨b, hb⟩]
  refine ⟨_, t, s, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨act W s x, trivial, funext fun i => ?_⟩
    rw [act_act, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [act_apply, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show act W t y = ∑ ρ, fun i => t i ρ • y ρ from funext fun i => by simp [act_apply, Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)

theorem mem_tens {M : PP.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.tens T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr Sub.mem_pi (Sub.mem_comap.trans ?_)
  rw [act_pick Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.mem_pi

variable {M : FiniteLengthSystem.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def oneKron (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem act_oneKron (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => act M.W (oneKron ι t) z ((i, q.1), q.2)) = act M.W t fun j => z (i, j) := by
  classical
  funext q
  simp [act_apply, oneKron, Fintype.sum_prod_type, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem act_mem {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  rw [show (fun i => ∑ j, c j • z i j) = ∑ j, c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

theorem flat_tens (h : s * t = 1) (A : M.Sub ι) {T : (M.toPP.power κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((powerSub κ A).tens T) = (Sub.pi fun _ : ρ => A).map (oneKron ι t) := by
  have row : ∀ y : μ → κ → M.W, y ∈ T.1 ↔ ∃ z, act M.W t z = fun q => y q.1 q.2 := fun y => by
    rw [← flat.symm_apply_apply T, mem_flat_symm, hT]
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, trivial, e⟩⟩
  refine Sub.ext fun x => mem_flat.trans (mem_tens.trans ⟨fun ⟨col, rows⟩ => ?_, ?_⟩)
  · refine ⟨fun q => act M.W s (fun m => x ((q.1, m.1), m.2)) q.2, Sub.mem_pi.2 fun j => ?_, funext fun q => ?_⟩
    · exact act_mem (s j) fun m => mem_powerSub.1 (col m.1) m.2
    · obtain ⟨z, hz⟩ := (row _).1 (rows q.1.1)
      refine (congrFun (act_oneKron t _ q.1.1) (q.1.2, q.2)).trans ?_
      change act M.W t (act M.W s fun m => x ((q.1.1, m.1), m.2)) _ = _
      rw [← hz, act_act s, h, act_one, hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun m => mem_powerSub.2 fun k => ?_, fun i => (row _).2 ⟨_, (act_oneKron t z i).symm⟩⟩
    rw [show (fun i => act M.W (oneKron ι t) z ((i, m), k)) = fun i => ∑ j, t (m, k) j • z (i, j) from
      funext fun i => congrFun (act_oneKron t z i) (m, k)]
    exact act_mem _ (Sub.mem_pi.1 hz)

theorem length_pi_const (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    lg (M := M) (Sub.pi fun _ : ρ => A) = Fintype.card ρ * lg A := by
  simp [length_pi₂]

theorem length_map_of_injective₂ (t : Matrix μ ι K) (h : ∀ x, act M.W t x = 0 → x = 0) (A : M.Sub ι) :
    lg (M := M) (A.map t) = lg A := by
  have ker : A ⊓ Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [length_eq_map_add_ker t A, ker, length_bot₂, add_zero]

theorem length_flat_tensor (h : s * t = 1) (A : M.Sub ι) {T : (M.toPP.power κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    lg (M := M) (flat ((powerSub κ A).tens T)) = Fintype.card ρ * lg A := by
  rw [flat_tens h A hT, length_map_of_injective₂, length_pi_const]
  refine fun z hz => funext fun q => ?_
  have e : act M.W t (fun j => z (q.1, j)) = 0 := by rw [← act_oneKron, hz]; rfl
  have := congrArg (act M.W s) e
  rw [act_act, h, act_one, map_zero] at this
  exact congrFun this q.2

theorem length_map_top₂ (h : s * t = 1) : lg (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.mass := by
  rw [length_map_of_injective₂, length_top_eq]
  intro x hx
  rw [← act_one (R := K) x, ← h, act_mul, hx, map_zero]

def plane (M : FiniteLengthSystem.{0} K) : FiniteLengthSystem.{0} K := (M.power (Fin 2)).rescale (1 / 2) (by norm_num)

theorem length_plane (A : (M.toPP.power (Fin 2)).Sub ι) : lg (M := plane M) A = lg (M := M) (flat A) / 2 := by
  refine (length_rescale₂ (M.power (Fin 2)) _ _ A).trans ?_
  rw [length_power]
  push_cast
  ring

def toPlane (M : FiniteLengthSystem.{0} K) : M.toPP.Hom (plane M).toPP := toPower M.toPP (Fin 2)

theorem length_toPlane (A : M.Sub ι) : lg (M := plane M) ((toPlane M).app ι A) = lg A := by
  refine (length_plane (powerSub (Fin 2) A)).trans ?_
  rw [flat_powerSub, length_pi_const]
  simp

theorem indep_plane (hM : M.mass = 1) {𝒰 : Set ((plane M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.Stable (f.compLeft (Fin 2))) :
    Indep (Set.range ((toPlane M).app Unit)) 𝒰 := by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := word_lift (𝒱 := Set.univ) (toPlane M) (fun U hU => hU.imp fun _ e => ⟨trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := exists_range_of_stable (flat (M := M.toPP) (κ := Fin 2) T).1
    fun f x hx => hT.stable (h f) _ hx
  have e' : flat (M := M.toPP) (κ := Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [length_toPlane, length_plane T, e', length_map_top₂ hst, hM]
  refine (length_plane ((powerSub (Fin 2) A).tens T)).trans ?_
  rw [length_flat_tensor hst A e']
  ring
end AbcFoundations.JetTheory.TensorTripod
