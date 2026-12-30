module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleRank
import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.SeveralPoints
import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.SubbundlePullback

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

namespace Subbundle₂
variable (𝔟 𝔟' : Subbundle₂ M)
theorem const_jet (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).jet g q = directSumSub fun _ => S := BundleJets.const_jet hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem jet_seq_mono (q : ℕ) : Monotone fun e => ((𝔟.b e).comap (formMat g e)).map (trunc K q e) :=
  BundleJets.monotone_map_trunc (BundleJets.chart 𝔟 hg) q
theorem length_jet (q : ℕ) : FiniteLengthSystem.lg (𝔟.jet g q) = q * 𝔟.rk := BundleJets.length_jet_eq_mul_rank 𝔟 hg q
theorem jet_one : (𝔟.jet g 1).map (coord K 1 0) = 𝔟.fib (zeroPt g) := BundleJets.jet_one 𝔟 hg
theorem jet_trunc {q q' : ℕ} (h : q ≤ q') : (𝔟.jet g q').map (trunc K q q') = 𝔟.jet g q :=
  BundleJets.jetAtZero_map_trunc (BundleJets.chart 𝔟 hg) h
theorem jet_comap_pow (q i : ℕ) : (𝔟.jet g (q + i)).comap (mulBy (X ^ i) q (q + i)) = 𝔟.jet g q :=
  BundleJets.jetAtZero_comap_pow (BundleJets.chart 𝔟 hg) q i
theorem jet_mul (r : K[X]) (q : ℕ) : (𝔟.jet g q).map (mulBy r q q) ≤ 𝔟.jet g q :=
  BundleJets.jetAtZero_map_mulBy_le_self (BundleJets.chart 𝔟 hg) r q
end
theorem jet_mono {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟 ≤ 𝔟') (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.jet g q ≤ 𝔟'.jet g q :=
  iSup_mono fun e => PP.Sub.map_mono _ (PP.Sub.comap_mono _ (h e))
theorem tendsto_jets {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (apart : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => FiniteLengthSystem.lg (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap (jetMat (g v) (q v) _)) -
      FiniteLengthSystem.lg (𝔟.b e)) atTop (𝓝 (∑ v, FiniteLengthSystem.lg (M := M) (𝔟.jet (g v) (q v) ⊓ Λ v))) :=
  BundleJets.tendsto_jets 𝔟 q hg apart Λ

section
variable {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
  (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)
include hφ
theorem _root_.AbcFoundations.HarderNarasimhan.length_hom (ι : Type) [Fintype ι] (A : M.Sub ι) : FiniteLengthSystem.lg (M := N) (φ.app ι A) = FiniteLengthSystem.lg A :=
  BundleJets.length_hom_app φ hφ A
theorem hom_fib (p : K × K) : (𝔟.hom φ).fib p = φ.app Unit (𝔟.fib p) := by
  rw [fib, fib, BundleJets.app_iSup φ hφ]
  exact iSup_congr fun e => (φ.app_map _ _).symm
theorem hom_jet (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).jet g q = φ.app (Fin q) (𝔟.jet g q) := by
  rw [jet, jet, BundleJets.app_iSup φ hφ]
  exact iSup_congr fun e => by rw [φ.app_map, φ.app_comap]; rfl
theorem hom_rank_degree : (𝔟.hom φ).rk = 𝔟.rk ∧ ((𝔟.hom φ).FinDeg ↔ 𝔟.FinDeg) ∧ (𝔟.hom φ).dg = 𝔟.dg :=
  BundleJets.rank_degree_congr fun e => BundleJets.length_hom_app φ hφ (𝔟.b e)
end
theorem mobius_fib (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.subbundleMobius γ).fib p = 𝔟.fib (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => (PP.Sub.map_map _ _ _).trans (by rw [evRow_mul_formMat])
theorem mobius_jet (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.subbundleMobius γ).jet (g * γ) q = 𝔟.jet g q := by
  refine iSup_congr fun e => congrArg (PP.Sub.map _) ?_
  rw [formMat_mul, ← PP.Sub.comap_comap]
  exact congrArg (PP.Sub.comap _) (BundleJets.comap_map_of_det (formMat_det γ.det_ne_zero e) _)
theorem mobius_rank_finDeg_degree (γ : GL (Fin 2) K) :
    (𝔟.subbundleMobius γ).rk = 𝔟.rk ∧ ((𝔟.subbundleMobius γ).FinDeg ↔ 𝔟.FinDeg) ∧ (𝔟.subbundleMobius γ).dg = 𝔟.dg :=
  BundleJets.rank_degree_congr fun e => BundleJets.length_map_of_ker_eq_bot (BundleJets.ker_eq_bot_of_det (formMat_det γ.det_ne_zero e)) _
theorem pull_fib (Λ : Lev K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).fib p = 𝔟.fib (Λ.φ p.1, Λ.φ p.2) :=
  BundleJets.pull_fib 𝔟 Λ hp
theorem pull_rank_degree (Λ : Lev K) :
    (𝔟.pull Λ).rk = 𝔟.rk ∧ ((𝔟.pull Λ).FinDeg ↔ 𝔟.FinDeg) ∧ (𝔟.pull Λ).dg = Λ.q * 𝔟.dg :=
  ⟨BundleJets.pull_rk 𝔟 Λ, BundleJets.pull_finDeg 𝔟 Λ, BundleJets.degree_pull₂ 𝔟 Λ⟩
theorem pull_jet (Λ : Lev K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).jet (nodeMat s) n = Fam.pull Λ.q (𝔟.jet (nodeMat (Λ.up 1 s))) n := by
  rw [BundleJets.nodeMat_up, BundleJets.pull_jet 𝔟 Λ (by simp [det_nodeMat])]
end Subbundle₂
end HarderNarasimhan
end AbcFoundations
