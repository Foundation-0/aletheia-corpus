module

public import AbcConjecture.Foundations.JetTheory.Bands.FiberCuts.PreservingGradings
import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.StarFibers
import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.CommonCut
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FiberCuts
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
open Member FinFib FlatFamily
variable {ι : Type} (𝒢 : ι → Member a) {X : Member a}

structure IsCut {η ε : ℝ} (Φ : Fib X η) (Φ' : Fib X ε) (D : FiniteLengthSystem.Degen M M) : Prop where
  H₀ : Φ'.H₀ = D.fil Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).KeepsAt 0 x) → D.fil x = x
  stable : ∀ δ, Φ.Stable δ → Φ'.Stable δ
variable {𝒢}
namespace IsCut
variable {η η' ε : ℝ} {Φ : Fib X η} {Φ₁ : Fib X η'} {Φ' : Fib X ε} {D D' : FiniteLengthSystem.Degen M M}
theorem refl (Φ : Fib X η) : IsCut 𝒢 Φ Φ (EquivariantHom.refl a).degen.toDegen := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
theorem trans (h : IsCut 𝒢 Φ Φ₁ D) (h' : IsCut 𝒢 Φ₁ Φ' D') : IsCut 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, FiniteLengthSystem.Degen.comp_fil]
  fix x hx := by rw [FiniteLengthSystem.Degen.comp_fil, h.fix x hx, h'.fix x hx]
  stable δ hδ := h'.stable δ (h.stable δ hδ)
variable (h : IsCut 𝒢 Φ Φ' D)
include h
theorem inner_le_inner_fil_of_keepsAt {x : M.F} (hx : ∀ i, (𝒢 i).KeepsAt 0 x) (y : M.F) : ip y x ≤ ip (D.fil y) x := by
  simpa only [h.fix x hx] using inner_le_inner_degen D y x
theorem defect_le {x x' : M.F} (hx : ∀ i, (𝒢 i).KeepsAt 0 x ∧ (𝒢 i).KeepsAt 0 x') :
    defect x x' Φ'.H₀ ≤ defect x x' Φ.H₀ := by
  rw [defect, defect, h.H₀]
  linarith [h.inner_le_inner_fil_of_keepsAt (fun i => (hx i).1) Φ.H₀, h.inner_le_inner_fil_of_keepsAt (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, Compat X (𝒢 i)) (hV : defect X.V X.V' Φ.H₀ ≤ 0) : Φ'.sig = D.fil Φ.sig := by
  have V := h.fix X.V fun i => (keepsAt_V (hc i)).1
  have V' := h.fix X.V' fun i => (keepsAt_V (hc i)).2
  have kept := degen_keeps D (by rw [V, V']; exact X.opp_V) (X.opp_V.keeps_of_le (neg_nonpos.1 hV))
  rw [Fib.sig, Fib.sig, degen_box D (by rw [degen_smul, coneInner_smul_right, coneInner_smul_right, kept.2.2]), degen_smul, V',
    h.H₀]
end IsCut

variable [IsAlgClosed K] (hM : M.mass = 1) (hc : ∀ i, Compat X (𝒢 i))
include hM hc
theorem exists_cut_one (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : Fib X η,
    ∃ (Φ' : Fib X ε) (D : FiniteLengthSystem.Degen M M), IsCut 𝒢 Φ Φ' D ∧ defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := Fib.exists_cut hM X hε
  obtain ⟨κ, small, hκ⟩ := ((eventually_le (E := fun κ => 2 * κ * (nrm X.lineStar + ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  have mesh : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (mesh.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, hϱ⟩ := ((Fil.tendsto_dist_clip ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have fine := fine_cells hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := cell₃ p (𝒢 i).opp j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, stable⟩ := cut Φ c fine.inv fun n _ =>
    ⟨fine.keeps _ (keepsAt_zero (hc i) n).1, fine.keeps _ (keepsAt_zero (hc i) n).2⟩
  refine ⟨Φ', c.degen, ⟨hH _, fun x hx => degen_fil_eq c (fine.keeps x (hx i)), stable⟩, ?_⟩
  have kept : Fil.Keeps c.z c.z' Φ'.H₀ := by
    rw [Fib.H₀, hH]
    exact fun _ => c.keeps_grSub _
  refine (fine.defect_le kept).trans (le_trans ?_ small)
  gcongr
  · exact nrm_nonneg _
  · linarith
  · exact nrm_H₀_le Φ'
theorem exists_cuts (h : ∀ i k, Compat (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Φ : Fib X η, ∃ (Φ' : Fib X ε) (D : FiniteLengthSystem.Degen M M), IsCut 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .refl Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := exists_cut_one hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', cut', small'⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans cut', (Finset.forall_mem_cons _ _).2 ⟨small', fun k hk => ?_⟩⟩
    exact (cut'.defect_le fun m => keepsAt_zero (h k m) 0).trans (small k hk)

end AbcFoundations.JetTheory.FiberCuts
