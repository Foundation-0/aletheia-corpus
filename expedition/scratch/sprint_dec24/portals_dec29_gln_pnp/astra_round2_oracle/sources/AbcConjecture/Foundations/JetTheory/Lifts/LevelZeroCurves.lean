module

public import AbcConjecture.Foundations.JetTheory.Lifts.CurveLattice
import AbcConjecture.Foundations.HarderNarasimhan.HarderNarasimhanCurves
import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone HarderNarasimhan

variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K}

private theorem drop_finite (x y : Cv (Lev.one K) M) (T : Finset K) :
    Cv.dg (x ⊔ y) + Cv.dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (Cv.ev (s : OnePoint K) x ⊓ Cv.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤ Cv.dg x + Cv.dg y := by
  have h := Cv.drop x y (T.map ⟨_, OnePoint.coe_injective⟩)
  rwa [Finset.sum_map] at h

private def push (φ : M.toPP.Hom M.toPP) (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M) (φ.app Unit A) = FiniteLengthSystem.lg A) :
    BoundedLatticeHom (Cv (Lev.one K) M) (Cv (Lev.one K) M) where
  toFun := Cv.hom φ hφ
  map_sup' := Cv.hom_sup φ hφ
  map_inf' := Cv.hom_inf φ hφ
  map_top' := Cv.hom_top φ hφ
  map_bot' := RkLat.eq_bot_of_val (by rw [Cv.val_hom, RkLat.val_bot])

private theorem ev_toStrongCurve (c : Curve M) (s : K) (a : ℝ) :
    Cv.ev (s : OnePoint K) ((c.toStrongCurve (Lev.one K) 0).step a) = (c.fib (s, 1)).step a := rfl

private theorem degree_step_toStrongCurve_le (c : Curve M) :
    ∫⁻ a, Cv.dg ((c.toStrongCurve (Lev.one K) 0).step a) ≤ ENNReal.ofReal c.dg := by
  obtain ⟨fin, le⟩ := c.degree_toStrongCurve_le (Λ := Lev.one K) 0
  rw [Lev.one_Q, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem con_ind (s : OnePoint K) (U : M.Sub Unit) (x : Cv (Lev.one K) M) :
    Cv.con s (Fil.ind U) x = val (U ⊓ Cv.ev s x) := by
  rw [Cv.con_width s (a := 0) (Fil.ind_step_of_nonpos U le_rfl)
    (fun b hb => Fil.ind_step_of_one_lt U (by simpa using hb)), Fil.inner_indicator_indicator₂, inf_comm]
  rfl

private theorem degree_le_inner_harderNarasimhan {k : ℕ} (D : Data M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = Fil.ind (U v)) (hg : ∀ v, D.g v = nodeMat (c v : OnePoint K)) {x : Cv (Lev.one K) M}
    (hx : Cv.dg x ≠ ∞) : ∑ v, val (U v ⊓ Cv.ev (c v : OnePoint K) x) - (Cv.dg x).toReal ≤
      ip (Fil.ind x) (D.hn.toStrongCurve (Lev.one K) 0) := by
  classical
  let nd : Fin k → OnePoint K := fun v => c v
  have inj : Function.Injective nd := fun v w e => by
    by_contra ne
    exact D.apart ne (by rw [hg, hg, show (c v : OnePoint K) = c w from e, mul_comm])
  have zero : ∀ v, D.lin v (pt (nd v)) = 0 := fun v => by simp [Data.lin, hg, nd, nodeMat, pt]
  have H := D.isHarderNarasimhan_toStrongCurve (Lev.one K) (Finset.univ.map ⟨nd, inj⟩) (Function.extend nd D.z fun _ => 0) nd
    (fun v => by simp) zero (fun v => (inj.extend_apply _ _ v).symm)
  have h := H.le_ind hx
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, hz, con_ind] at h
  exact h

theorem exists_curveLat {K : Type} [Field K] [Infinite K] (M : FiniteLengthSystem.{0} K) (hM : M.mass = 1) :
    Nonempty (CurveLat M hM) :=
  ⟨{ S := Cv (Lev.one K) M
     mass_S := Cv.mass_eq.trans hM
     ev := fun s => Cv.ev (s : OnePoint K)
     val_ev := fun s => Cv.val_ev (s : OnePoint K)
     ev_top := fun s => Cv.top_ev (s : OnePoint K)
     cst := Cv.cstHom _ M
     ev_cst := fun _ _ => rfl
     dg := Cv.dg
     degree_const₃ := Cv.degree_const₃
     degreeLowerSemicontinuous := Cv.curveDegree_le_of_tendsto
     drop := drop_finite
     push := fun φ hφ =>
       ⟨push φ (hφ Unit), Cv.val_hom φ (hφ Unit), fun _ _ => rfl, Cv.degree_hom_le φ (hφ Unit)⟩
     hn := fun D => ⟨D.hn.toStrongCurve (Lev.one K) 0, ev_toStrongCurve D.hn, degree_step_toStrongCurve_le D.hn,
       fun U c hz hg _ hx => degree_le_inner_harderNarasimhan D U c hz hg hx⟩ }⟩

end AbcFoundations.JetTheory
