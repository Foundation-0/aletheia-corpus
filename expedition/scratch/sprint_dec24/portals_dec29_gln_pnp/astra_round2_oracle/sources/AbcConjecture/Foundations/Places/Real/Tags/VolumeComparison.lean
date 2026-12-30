module

public import AbcConjecture.Foundations.Places.Real.Tags.WordSequences
public import AbcConjecture.Foundations.Places.VolumeMonotonicity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace RealTags
open Arith PP.Sub Matrix
variable {A : Arith} {σ : RScale} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : Degree A)
  {a : ℝ} {X X' : Sp A σ} {t : X.Mat ρ} {t' : X'.Mat ρ}

def vol (X : Sp A σ) (t : X.Mat ρ) (J : ℕ) : ℝ := d.ratVolume (X.S J) (t J)

def Full (X : Sp A σ) (t : X.Mat ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem LeAtRate.full (h : LeAtRate a X' t' X t) (full : Full X' t') : Full X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem length_top₂ (A : Arith) (ρ : Type) [Fintype ρ] : FiniteLengthSystem.lg (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FiniteLengthSystem.length_top_eq, A.mass, mul_one]

theorem LeAtRate.ole (h : LeAtRate a X' t' X t) (full : Full X' t') :
    LeUpToLittleO σ (vol d X' t') fun J => vol d X t J + Fintype.card ρ * a * σ.u J := by
  have full' := h.full full
  obtain ⟨g, n, h⟩ := h
  refine .of_mul (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, full', n ε hε, (X.slim.add X'.slim).eventually_margin_le hε] with J h full full' n mg
  have := d.mon (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (map_le_iff_le_comap.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [PP.Sub.mem_comap, PP.Sub.mem_bot, act_sub, act_mul, (h x hx).2, sub_self])
    (full.trans full'.symm)
  rw [full', length_top₂, Real.log_exp] at this
  unfold vol
  linarith

theorem LeAtRate.le_of_tendsto (h : LeAtRate a X' t' X t) (full : Full X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => vol d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => vol d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.ole d full).le_of_tendsto h' (by simpa only [add_div] using h''.add (tendsto_mul_div σ _))

theorem LeAtRate.vol_leUpToLittleO_of_leAtRate_zero (h : LeAtRate 0 X' t' X t) (full : Full X' t') : LeUpToLittleO σ (vol d X' t') (vol d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.ole d full

theorem leUpToLittleO_vol_fromBlocks {s : X'.Mat ρ'} (w : X'.Mat ρ) (full : Full X t) (full' : Full X' s) :
    LeUpToLittleO σ (fun J => vol d X t J + vol d X' s J) (vol d (X.plus X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, full', (X.slim.add X'.slim).eventually_margin_le hε] with J full full' mg
  have := d.tri (X.word J) (X'.word J) (w J) full full'
  unfold vol
  linarith

theorem ratVolume_reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.Word S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.ratVolume S' t' = d.ratVolume S t := by
  have key : ∀ z : ι → A.M.W, act A.M.W (bijectionMatrix ℚ e) z = fun k => z (e.symm k) :=
    act_pick e.symm _ (fun k => by simp [bijectionMatrix]) fun k i h => by simp [bijectionMatrix, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = perm e S := ext_mem fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.ratVolume_perm e (Equiv.refl ρ) hS]

theorem full_floor (φ : ℝ) : Full (Sp.top A σ ρ) (flo σ ρ φ) := .of_forall fun J => by
  classical
  rw [flo, map_smul_of_isUnit (npow_pos _ _).ne'.isUnit, PP.Sub.map_one]

theorem tendsto_vol_floor₂ (φ : ℝ) :
    Tendsto (fun J => vol d (Sp.top A σ ρ) (flo σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_log_npow σ (-φ)).const_mul _).congr fun J => ?_
  have pos := npow_pos (σ.u J) (-φ)
  rw [vol, flo, d.ratVolume_smul word_top _ pos.ne', d.ratVolume_one word_top, PP.Sub.map_one, length_top₂, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem LeAtRate.npow (t : X.Mat ρ) (ϑ ϑ' : ℝ) :
    LeAtRate (ϑ' - ϑ) X (fun J => Npow (σ.u J) ϑ' • t J) X fun J => Npow (σ.u J) ϑ • t J :=
  .of_smul ((hasScalarGrowth_npow σ ϑ').mul (hasScalarGrowth_npow_inv σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (npow_pos _ _).ne']

theorem leAtRate_floor_floor (φ φ' : ℝ) : LeAtRate (φ - φ') (Sp.top A σ ρ) (flo σ ρ φ') (Sp.top A σ ρ) (flo σ ρ φ) := by
  classical
  exact (LeAtRate.npow (X := Sp.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem Grow.leAtRate_floor_of_grow {c : ℝ} (h : Grow σ c t) : LeAtRate 0 X t (Sp.top A σ ρ) (flo σ ρ (-c)) := by
  refine ⟨_, (h.smul (hasScalarGrowth_npow_inv σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨mem_top _, ?_⟩⟩
  rw [act_floor₂, act_smul, smul_smul, mul_inv_cancel₀ (npow_pos _ _).ne', one_smul]

theorem tendsto_vol {φ φ' : ℝ} (h : LeAtRate 0 (Sp.top A σ ρ) (flo σ ρ φ) X t)
    (h' : LeAtRate 0 X t (Sp.top A σ ρ) (flo σ ρ φ')) :
    Tendsto (fun J => vol d X t J / σ.u J) σ.𝒰 (𝓝 (ulim σ.𝒰 fun J => vol d X t J / σ.u J)) :=
  tendsto_ultralimit_of_between (h.vol_leUpToLittleO_of_leAtRate_zero d (full_floor φ)) (h'.vol_leUpToLittleO_of_leAtRate_zero d (h.full (full_floor φ)))
    (tendsto_vol_floor₂ d φ) (tendsto_vol_floor₂ d φ')

end RealTags
end AbcFoundations
