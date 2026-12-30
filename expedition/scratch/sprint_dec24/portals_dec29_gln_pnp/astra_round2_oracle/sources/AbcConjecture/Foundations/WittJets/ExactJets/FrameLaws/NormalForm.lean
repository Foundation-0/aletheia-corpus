module
public import AbcConjecture.Foundations.WittJets.ExactJets.Level
public import AbcConjecture.Foundations.WittJets.ExactJets.Combinations
public import AbcConjecture.Foundations.Preliminaries.ConeSums.LevelShift

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory

theorem Cone.isCone {L : Type} [RkLat L] (gen : Set (Fil L)) : IsCone {y | Cone gen y} :=
  ⟨.zero, fun c _ hy => .smul c hy, fun _ hy _ hy' => .box hy hy'⟩

theorem Cone.mem {L : Type} [RkLat L] {gen 𝒦 : Set (Fil L)} (h : IsCone 𝒦) (sub : gen ⊆ 𝒦) {y : Fil L}
    (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} (S : Sys D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {g : FinitaryGLZModPow p m} {d : ℕ}

def Fits (g : FinitaryGLZModPow p m) (d : ℕ) : Prop := far g d = far 1 d ∧ (diag g fun _ : Fin d => m + 1) = low p m d

theorem eventually_fits (g : FinitaryGLZModPow p m) : ∀ᶠ d in atTop, Fits g d := (eventually_mv_low g).mono fun _ h => h.2

theorem Fits.lineModule_frame_le_low (fit : Fits g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) : ln (JetTheory.fr g l) j ≤ low p m d :=
  fit.2 ▸ (line_mono₂ _ hj).trans (le_iSup (fun l : Fin d => ln (JetTheory.fr g l) (m + 1)) l)

omit [Fact p.Prime] in
theorem Fits.mem_far (fit : Fits g d) {l : ℕ} (hl : d ≤ l) : eA l ∈ far g d :=
  fit.1 ▸ Submodule.subset_span ⟨l, hl, rfl⟩

namespace Sys

def jets (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧ y = S.G γ (m + 1) j (fm ι (JetTheory.fr g l))} x}

def forms (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.jets γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.oppositeZetaLow γ lam ι m d}

variable [W.IsDense] (ok : Ok p γ lam)
include ok

theorem zF_diag_mem_jets {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) : S.zF γ ι (diag g j) ∈ S.jets γ ι g d := by
  rw [S.zF_diag_eq_zD ok.pf hj]
  exact (Cone.isCone _).finsetBoxSum₂ fun l _ => .gen ⟨l, j l, hj l, rfl⟩

theorem flat_jets : FlatCone (S.jets γ ι g d) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_many (unif_frame (ι := ι) g d)
  refine flat.subcone (Cone.isCone _) fun x hx => Cone.mem flat.isCone ?_ hx
  rintro _ ⟨l, j, hj, rfl⟩
  exact mem l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩))

theorem normal_jets {z : W.M.F} (hz : z ∈ S.jets γ ι g d) : Normal z := by
  obtain ⟨a, rfl⟩ := S.cone_comb ok.pf (unif_frame (ι := ι) g d) hz
  exact S.normal_comb ok.pf (unif_frame g d) a

theorem keeps_jets (fit : Fits g d) {z : W.M.F} (hz : z ∈ S.jets γ ι g d) :
    Fil.Keeps (S.zF γ ι (low p m d)) (S.oppositeZetaLow γ lam ι m d) z := by
  have o := (S.opp_oppositeZetaLow (ι := ι) ok m d).1
  refine Cone.mem (𝒦 := {z | Fil.Keeps (S.zF γ ι (low p m d)) (S.oppositeZetaLow γ lam ι m d) z})
    ⟨o.keeps_iff_par.2 (par_zero _ _), fun c _ hx => o.keeps_smul hx c, fun _ hx _ hy => o.keeps_box hx hy⟩ ?_ hz
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.frameZeta_lineModule ok.pf (isUnimodularVector_frameVector g l) hj]
  exact S.keeps_oppositeZetaLow ok (fit.lineModule_frame_le_low l hj)

theorem flat_forms (fit : Fits g d) : FlatCone (S.forms γ lam ι g d) :=
  have o := (S.opp_oppositeZetaLow (ι := ι) ok m d).1.symm
  (S.flat_jets ok).shift o fun _ hz => o.keeps_iff_par.1 (S.keeps_jets ok fit hz).symm

theorem normal_forms (fit : Fits g d) {y : W.M.F} (hy : y ∈ S.forms γ lam ι g d) : Normal y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.zF γ ι (low p m d) ∈ S.jets γ ι g d := fit.2 ▸ S.zF_diag_mem_jets ok fun _ => le_rfl
  exact normal_box_opp (S.opp_oppositeZetaLow ok m d).1 (S.keeps_jets ok fit hz)
    (fun a c => S.normal_jets (ι := ι) (g := g) (d := d) ok (.box (.smul a hz) (.smul c top))) b

theorem eventually_zM_mem_forms_of_split {N : Sm p m} (h : Split g N) : ∀ᶠ d in atTop, S.zM γ lam ι N ∈ S.forms γ lam ι g d := by
  obtain ⟨d₀, j, hj, e⟩ := h
  filter_upwards [eventually_fits g, eventually_ge_atTop d₀] with d fit hd
  have bound : ∀ c ≤ m + 1, ∀ l : Fin d, (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := fun c hc l => by
    split_ifs
    exacts [hj _, hc]
  rcases e with rfl | rfl
  · refine ⟨_, S.zF_diag_mem_jets ok (bound 0 (Nat.zero_le _)), 0, ?_⟩
    rw [S.moduleZeta_eq_frameZeta_of_fg (fg_diag g j), ← diag_extend hd, HCone.zero_smul, box_zero]
  · refine ⟨_, S.zF_diag_mem_jets ok (bound _ le_rfl), 1, ?_⟩
    rw [diag_far_extend hd, S.zM_eq_zF_inf_low_box_negV ok fun l hl => Submodule.mem_sup_right (fit.mem_far hl), ← fit.2,
      diag_far_inf (bound _ le_rfl), one_smul]

theorem cone_mem_forms {y : W.M.F} (h : Cone (S.zM γ lam ι '' {N | Split g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.forms γ lam ι g d := by
  have flat := (eventually_fits g).mono fun d fit => S.flat_forms (ι := ι) ok fit
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.eventually_zM_mem_forms_of_split ok hN
  | zero => exact flat.mono fun _ h => h.zero
  | box _ _ ih ih' => filter_upwards [flat, ih, ih'] with d h hy hy' using h.box _ hy _ hy'
  | smul c _ ih => filter_upwards [flat, ih] with d h hy using h.smul c _ hy

end Sys
end AbcFoundations.WittJets
