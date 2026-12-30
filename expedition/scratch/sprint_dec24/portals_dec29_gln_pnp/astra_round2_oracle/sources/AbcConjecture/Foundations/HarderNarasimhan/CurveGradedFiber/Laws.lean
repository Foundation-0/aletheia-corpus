module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveGradedFiber.Extension
public import AbcConjecture.Foundations.HarderNarasimhan.LatticeMaps

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberCurve
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

theorem hom_gen {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (f : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) :
    Cv.hom φ hφ (Cv.gen Λ f 𝔟 h) = Cv.gen Λ f (𝔟.hom φ) ((𝔟.hom_rank_degree φ hφ).2.1.2 h) :=
  Cv.ext fun _ => (𝔟.hom_fib φ hφ _).symm

section Mob
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem exists_root_smul (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.root f (γ • s) = γ' • Λ.root f s := by
  let ψ : K →+* K := (Λ.φ.symm : K →+* K) ^ f
  have e : Λ.root f = OnePoint.map ψ := by rw [Lev.root, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩

theorem mobius_gen {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.root f (γ • s) = γ' • Λ.root f s) (𝔟 : Subbundle₂ M)
    (h : 𝔟.FinDeg) : Cv.mobiusOrderIso γ (Cv.gen Λ f 𝔟 h) = Cv.gen Λ f (𝔟.subbundleMobius γ') ((𝔟.mobius_rank_finDeg_degree γ').2.1.2 h) := Cv.ext fun s => by
  change 𝔟.fib (pt (Λ.root f (γ • s))) = (𝔟.subbundleMobius γ').fib (pt (Λ.root f s))
  obtain ⟨u, hu, e⟩ := pt_smul γ' (Λ.root f s)
  rw [𝔟.mobius_fib, e, 𝔟.fib_smul _ hu, hγ]
end Mob

omit [Infinite K] in
theorem pow_ne (i : ℕ) : Λ.q ^ i ≠ 0 := (pow_pos Λ.q_pos i).ne'

namespace IsGradedEval
variable {j : ℕ} {s : OnePoint K} {c c' : Cells M} {F F' : Cv Λ M →o M.Sub Unit} (hF : IsGradedEval j s c F)
include hF

theorem keeps (x : Cv Λ M) : Fil.KeepsSub c.z c.z' (F x) := by
  refine c.opp.keepsSub_lattice.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, near⟩ := dense_above j x ε hε
  refine ⟨_, ?_, (hF.d1_le _ _).trans_lt near⟩
  have kept := 𝔟.keeps_subbundleGradedFiber (det_ne (Λ.root (j + i) s)) (c.smul (Λ.q ^ i))
  rw [Fil.KeepsSub, smul_z, smul_z', coneInner_smul_right, coneInner_smul_right, ← mul_add, mul_eq_zero] at kept
  rw [hF.gen]
  exact kept.resolve_left (by exact_mod_cast pow_ne i)

theorem zero (hz : c.z = 0) (x : Cv Λ M) : F x = x.1 s := by
  refine ext_above j F.mono (Cv.ev s).mono hF.val (Cv.val_ev s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, gradedFiberAt, 𝔟.subbundleGradedFiber_zero (det_ne _) _ (by rw [smul_z, hz, HCone.smul_zero])]
  change _ = 𝔟.fib (pt (Λ.root (j + i) s))
  rcases zeroPt_nodeMat (Λ.root (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.fib_smul _ (neg_ne_zero.2 one_ne_zero)]

theorem succ : IsGradedEval (j + 1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact gradedFiberAt_congr _ (by rw [smul_smul_z, pow_add, pow_one, mul_comm]) (by rw [smul_smul_z', pow_add, pow_one, mul_comm])

theorem congr (m : ℤ) (hz : c'.z = c.z.addConst m) (hz' : c'.z' = c.z'.addConst (-m)) : IsGradedEval j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.subbundleGradedFiber_congr (det_ne _) _ (det_ne _) (one_smul K _).symm _ ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
  · rw [smul_z, smul_z, hz, smul_addConst (pow_ne i), Int.cast_mul, Int.cast_natCast]
  · rw [smul_z', smul_z', hz', smul_addConst (pow_ne i), Int.cast_mul, Int.cast_natCast, mul_neg]

theorem unique (hF' : IsGradedEval j s c F') (x : Cv Λ M) : F x = F' x :=
  ext_above j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x

theorem gradedEval_mobius [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : IsGradedEval j t c F') (e : s = γ • t) (x : Cv Λ M) :
    F' (Cv.mobiusOrderIso γ x) = F x := by
  refine ext_above j (F := fun x => F' (Cv.mobiusOrderIso γ x)) (F'.mono.comp (Cv.mobiusOrderIso γ).monotone) F.mono
    (fun x => (hF'.val _).trans (Cv.val_mobius γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := exists_root_smul (Λ := Λ) γ (j + i)
  rw [mobius_gen γ hγ, hF'.gen, hF.gen, e, gradedFiberAt, gradedFiberAt, gradedFiber_mobius, hγ]

theorem hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) {d : Cells N} {G : Cv Λ N →o N.Sub Unit}
    (hG : IsGradedEval j s d G) (hz : d.z = FiniteLengthSystem.mapFiltration₂ φ hφ c.z) (hz' : d.z' = FiniteLengthSystem.mapFiltration₂ φ hφ c.z') (x : Cv Λ M) :
    G (Cv.hom φ hφ x) = φ.app Unit (F x) := by
  refine ext_above j (L := N.Sub Unit) (F := fun x => G (Cv.hom φ hφ x)) (G := fun x => φ.app Unit (F x))
    (G.mono.comp (Cv.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (Cv.val_hom φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [hom_gen, hG.gen, hF.gen]
  refine 𝔟.subbundleGradedFiber_hom (det_ne _) _ φ hφ _ ?_ ?_
  · rw [smul_z, smul_z, hz, FiniteLengthSystem.mapFiltration₂, FiniteLengthSystem.mapFiltration₂, Fil.mapVal_smul]
  · rw [smul_z', smul_z', hz', FiniteLengthSystem.mapFiltration₂, FiniteLengthSystem.mapFiltration₂, Fil.mapVal_smul]

theorem d1_near (hF' : IsGradedEval j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, Splits A B (c.z.step a) ∧ Splits A B (c.z'.step a) ∧ Splits A B (c'.z.step a) ∧
      Splits A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : Cv Λ M) :
    ValLat.d1 (F x) (F' x) ≤ 4 * FiniteLengthSystem.lg B := by
  refine ValLat.le_of_dense (dense_above j) (f := fun x => ValLat.d1 (F x) (F' x))
    (fun x ε hε => ⟨ε / 2, half_pos hε, fun y near => ?_⟩) ?_ x
  · linarith [ValLat.d1_triangle (F x) (F y) (F' x), ValLat.d1_triangle (F y) (F' y) (F' x), hF.d1_le x y,
      hF'.d1_le y x, ValLat.d1_comm y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.dist_subbundleGradedFiber_le (det_ne _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [smul_z, smul_z', Fil.smul_step hq]
    exacts [hs _, he _]

end IsGradedEval

end HarderNarasimhan.GradedFiberCurve
end AbcFoundations
