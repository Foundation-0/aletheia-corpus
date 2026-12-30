module

public import AbcConjecture.Foundations.Heights.Transfer.Height
import AbcConjecture.Foundations.Heights.FinitePlaces.Laws
import AbcConjecture.Foundations.Heights.FinitePlaces.PrimeProduct
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone FinitePlaces
namespace Setup
variable {R : Regime} (S : Setup R)

section Link
variable (u : ℕ → ℕ)
private abbrev stages (i : ℕ) : Stage S.A := stage S.A (u i)

variable {S u}
private def Coords (q : ∀ i, PrimeProd S.A (u i)) (n : S.Pts) : Prop := ∀ i ℓ, (q i).coord ℓ = n i ℓ.1

private theorem Coords.weightedSqDist_eq_sq_dist {q q' : ∀ i, PrimeProd S.A (u i)} {n n' : S.Pts} (h : Coords q n) (h' : Coords q' n')
    (i : ℕ) : S.weightedDistSq u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [TameOperations.abs_one_div_mul, div_pow, PrimeProd.dist_sq, weightedDistSq, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', logWeight₂]
  ring

private theorem Coords.sum_log_mul_busemann_div_eq {q : ∀ i, PrimeProd S.A (u i)} {n : S.Pts} (h : Coords q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ supp (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      PrimeProd.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [PrimeProd.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, logWeight₂]
  ring

private theorem coords_base : Coords (S := S) (u := u) (fun _ => .base) fun _ _ => Chain.o := fun _ _ => rfl

private theorem Coords.bdPts {q : Pre S (S.stages u)} {n : S.Pts} (h : Coords q.val n)
    (vol : ∀ i ℓ, (S.A.pl ℓ).vol (n i ℓ) = 0) : S.BdPts u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨vol, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.weightedSqDist_eq_sq_dist coords_base]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem BdPts.exists_pre {n : S.Pts} (h : S.BdPts u n) : ∃ q : Pre S (S.stages u), Coords q.val n := by
  obtain ⟨vol, C, hC⟩ := h
  have coords : Coords (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => vol i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.weightedSqDist_eq_sq_dist coords_base] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def ptLim (n : S.Pts) : Lim S (S.stages u) :=
  if h : S.BdPts u n then MetricUltralimit₂.mk h.exists_pre.choose else MetricUltralimit₂.mk Pre.base

private theorem Coords.ptLim_eq {q : Pre S (S.stages u)} {n : S.Pts} (h : Coords q.val n) (hn : S.BdPts u n) :
    ptLim n = MetricUltralimit₂.mk q := by
  rw [ptLim, dite_eq_left hn]
  exact MetricUltralimit₂.mk_congr (.of_forall fun i => PrimeProd.ext fun ℓ => (hn.exists_pre.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem exists_coords (q : ∀ i, PrimeProd S.A (u i)) :
    ∃ n : S.Pts, Coords q n ∧ ∀ i ℓ, (S.A.pl ℓ).vol (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ supp (u i) then (q i).coord ⟨ℓ, h⟩ else Chain.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).vol_coord ⟨ℓ, h⟩, (S.A.pl ℓ).vol_o]

private theorem finLink_lim (H : ∀ᶠ i in (R.U : Filter ℕ), (S.stages u i).Laws) :
    FinLink u (limPlace H) ptLim where
  surj p := by
    obtain ⟨q, rfl⟩ := MetricUltralimit₂.mk_surjective p
    obtain ⟨n, h, vol⟩ := exists_coords q.val
    exact ⟨n, h.bdPts vol, h.ptLim_eq (h.bdPts vol)⟩
  dist_pt n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.exists_pre
    obtain ⟨q', h'⟩ := hn'.exists_pre
    rw [h.ptLim_eq hn, h'.ptLim_eq hn']
    exact ((MetricUltralimit₂.tendsto_dist q q').pow 2).congr fun i => (h.weightedSqDist_eq_sq_dist h' i).symm
  smul_pt g n hn := by
    obtain ⟨q, h⟩ := hn.exists_pre
    have h' : Coords (q.mv g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.bdPts fun i ℓ => (S.A.vol_smul ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.ptLim_eq hn, h'.ptLim_eq hn']
    exact smul_mk g q
  ν_pt x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : Coords (preNu H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).nu (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.bdPts fun i ℓ => ((S.A.pl ℓ).nu_ray_laws _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.ptLim_eq hn]
    exact (congrArg (nuL H) e).trans (nuLimit_mk H ⟨y, b⟩)
  busemann_pt x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.exists_pre
    rw [h.ptLim_eq hn]
    change Tendsto _ _ (𝓝 (busemannLimit x.1 (MetricUltralimit₂.mk q)))
    rw [e]
    exact (tendsto_busemannLimit H ⟨y, b⟩ q).congr fun i => (h.sum_log_mul_busemann_div_eq (y i) i).symm
end Link

theorem exists_finPlace (u : ℕ → ℕ) :
    ∃ v : S.LimPlace, ∃ pt : S.Pts → v.B, (LimitPlaceIndex.fin u).IsAdmissiblePlace R → v.Laws ∧ FinLink u v pt := by
  by_cases h : (LimitPlaceIndex.fin u).IsAdmissiblePlace R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.stages u i).Laws := h.1.mono fun i hi => stage_laws S.A hi
    exact ⟨limPlace H, ptLim, fun _ => ⟨limPlace_laws H, finLink_lim H⟩⟩
  · let : Hadamard PUnit := { exists_mid := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul GroupSeq PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, auxiliaryFunction₃ := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end Setup

end AbcFoundations.Heights
