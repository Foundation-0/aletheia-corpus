import PCurvature.Hull.Unit.Code.Theta
import PCurvature.Hull.Unit.World.Near
import GaussianModel.Varieties.Pascal.Existence

noncomputable section

namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent GaussianVarieties GaussianVarieties.Pascal Filter

theorem exists_ground_of_arith {L₀ : Lin} [World L₀] (A₀ : Grand.Arith L₀) : ∃ _ : Ground, Ground.τ = A₀.τ := by
  obtain ⟨L, _, _, R, swaps, -⟩ := RankTwoForms.exists_realisation A₀.Θ.cover Set.countable_empty
  let A := Grand.Arith.map R.ext
  obtain ⟨Ω, closure⟩ := (theorem2 A.Θ).embeds
  have ⟨G, _, _, _, _, _, ⟨E⟩⟩ := closure.1
  obtain ⟨β, theta, flow, -⟩ := (theorem4 A.Θ).automorphisms E closure
  obtain ⟨j, map⟩ : ∃ j : Op (constants L).lin →+* Op L, ∀ y, (j y).graph = (constants L).incl y.graph := ⟨Op.mapHom _, Op.graph_map _⟩
  have (x : Qbar) : ∃ y, ∀ u, j y u = num A.W (fun _ => x) (fun _ => u) () := by
    obtain ⟨Γ, e⟩ := (constants L).exists_incl (Lin.Map.mor_zero_iff.1 ((anyFrame A.W (.N _)).mor_act (entries_smul (.const x))))
    obtain ⟨y, rfl⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨(constants L).incl.eq_iff.1 (by rw [Hom.map_map, e]; simp), (constants L).incl.eq_iff.1 (by rw [Hom.map_comap, e]; simp)⟩
    exact ⟨y, fun u => (Op.rel_graph (v := fun _ => u)).1 (by rw [map, e]; exact Lin.Map.rel_graph.2 rfl)⟩
  choose f h using this
  have graph x : (num A.W fun _ => x).graph = (constants L).incl (f x).graph := by rw [← map]; exact Lin.Sub.rel_ext (by simp [h, funext_iff, Unique.forall_iff])
  have inj {a b} (e : ∀ u, j a u = j b u) : a = b := Op.graph_inj.1 ((constants L).incl.eq_iff.1 (by rw [← map, ← map, DFunLike.ext _ _ e]))
  exact ⟨{
    L, Θ := A.Θ, Kbar := Ω, isClosure := closure, G, galExt := E, flow := β, flow_theta := theta, flow_spec := flow _ _
    scalars := .mk' ⟨⟨f, inj (by simp [h, num_one])⟩, fun x y => inj (by simp [h, num_mul (.const x) (.const y)])⟩ fun x y => inj (by simp [h, num_add (.const x) (.const y)])
    smul_scalars g x := Op.graph_inj.1 ((Op.graph_smul g).trans (On.fixed ((constants L).incl.on_iff.1 (graph x ▸ (anyFrame ..).on_scalar (.const x))) (by simp)))
    τ := A.τ, dvd := A.dvd, matrices := A.W, primes_eq := A.primes_eq, hard := inferInstance
    scalars_eq 𝔉 x := (congrArg _ (𝔉.scalar_eq _ (.const x))).trans (graph x)
    exists_curve := ⟨⟨R.base, swaps, ((R.base.hasZeros (Join.weilBound ℚ).zeta).out (Motives.GaloisCurveConstruction.arithmetic (Motives.GaloisCurveConstruction.toBase R))).binomial⟩, fun _ => rfl⟩ }, rfl⟩

theorem exists_ground (𝒰 : Ultrafilter ℕ) (h : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ (_ : Ground) (n : Ground.τ → ℕ), Tendsto n Ground.τ.𝒰 𝒰 ∧ (RankTwoForms.Planes.Width.N Ground.τ).Ratio n 1 := by
  obtain ⟨_, rfl, near⟩ := AnyUnit.exists_near 𝒰 h
  obtain ⟨L, _, A, e⟩ := Thin.exists_arith
  obtain ⟨G, e'⟩ := exists_ground_of_arith A
  refine ⟨G, ?_⟩
  rw [e', e]
  exact ⟨id, tendsto_id, near.mono_left h⟩

end PCurvatureTheory.Hull
