import GaussianModel.AllRanks.ShtukaField.Cone.ShtukaLeg

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {Z : L.Sub ι}

namespace Sht
variable (L n) [NeZero n]

theorem exists_leg₁ : ∃ σ : PartialFieldEmb (legField L n) (Sht (matrices L) n), ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z → HasValues (σ Z) fun _ => Z := by
  obtain ⟨σ, h⟩ := Tangent.IsLeg.exists_leg (L := L) (n := n) (s := fun _ => 0) (by simpa using Tangent.isLeg_one (n := n) (matrices L))
  exact ⟨σ, fun z => by simpa only [(closedFlow L).zero (legField_le_closure L n z)] using h z⟩

theorem exists_leg₂ : ∃ σ : PartialFieldEmb (legField L n) (Sht (matrices L) n), ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z →
    HasValues (σ Z) fun x => frob L (density x.g).log Z :=
  Tangent.IsLeg.exists_leg (by simpa only [Real.exp_log (density_pos _)] using Tangent.isLeg_density (n := n) (matrices L))

def leg₁ : PartialFieldEmb (legField L n) (Sht (matrices L) n) := (exists_leg₁ L n).choose

def leg₂ : PartialFieldEmb (legField L n) (Sht (matrices L) n) := (exists_leg₂ L n).choose

variable {L} (h : legField L n Z)
include h

theorem hasValues_leg₁ : HasValues (leg₁ L n Z) fun _ => Z := (exists_leg₁ L n).choose_spec h
theorem hasValues_leg₂ : HasValues (leg₂ L n Z) fun x => frob L (density x.g).log Z := (exists_leg₂ L n).choose_spec h

variable {n}

theorem emb_leg₁ (x : GenericPoint (matrices L) n) : x.emb (leg₁ L n Z) = udiag x.𝒰 L Z := by rw [(hasValues_leg₁ n h).emb_eq, ulim_const_eq_ultrapowerDiagonal]

theorem emb_leg₂ (x : GenericPoint (matrices L) n) : x.emb (leg₂ L n Z) = ulim x.𝒰 fun i => frob L (density (x.pt i).g).log Z := (hasValues_leg₂ n h).emb_eq x

theorem flow_leg₁ (ξ : ℝ) : flow _ n ξ (leg₁ L n Z) = leg₁ L n (frob L ξ Z) :=
  ext_emb fun x => ((hasValues_leg₁ n h).emb_flow x ξ).trans ((hasValues_leg₁ n (legField_frob h ξ)).emb_eq x).symm

theorem flow_leg₂ (ξ : ℝ) : flow _ n ξ (leg₂ L n Z) = leg₂ L n (frob L ξ Z) := ext_emb fun x => ((hasValues_leg₂ n h).emb_flow x ξ).trans <|
  .trans (by simp only [← (closedFlow L).add _ _ (legField_le_closure L n h), add_comm]) (emb_leg₂ (legField_frob h ξ) x).symm

theorem act_leg₁ (g : GL (Fin n) 𝔸) : act _ g (leg₁ L n Z) = leg₁ L n Z := by
  by_cases m : g ∈ linearGL n; swap; · rw [act_of_notMem m]; rfl
  exact ext_emb fun x => ((hasValues_leg₁ n h).emb_act x m).trans ((hasValues_leg₁ n h).emb_eq x).symm

theorem act_leg₂ {g} (m : g ∈ linearGL n) : act _ g (leg₂ L n Z) = leg₂ L n (frob L (absDet g).log Z) := ext_emb fun x => ((hasValues_leg₂ n h).emb_act x m).trans <|
  .trans (by simp only [← (closedFlow L).add _ _ (legField_le_closure L n h), density_mul, density_inv, Real.log_mul (absDet_pos g).ne' (density_pos _).ne', add_comm])
    (emb_leg₂ (legField_frob h _) x).symm

omit h


theorem leg₁_const (C : (Const L).Sub ι) : leg₁ L n ((constants L).incl C) = const _ n C :=
  ext_emb fun x => (emb_leg₁ (legField_const C) x).trans (x.isGeneric.emb_const C).symm

theorem leg₂_const (C : (Const L).Sub ι) : leg₂ L n ((constants L).incl C) = const _ n C := ext_emb fun x => (emb_leg₂ (legField_const C) x).trans <| by
  simp only [(closedFlow L).neutral _ ((constants L).incl_mem C), ulim_const_eq_ultrapowerDiagonal, IsGeneric.emb_const]; rfl

theorem legField_iff : legField L n Z ↔ ∃ X, ∀ x : GenericPoint (matrices L) n, x.emb X = udiag x.𝒰 L Z := by
  refine ⟨fun h => ⟨_, emb_leg₁ h⟩, fun ⟨X, e⟩ => (legField L n).closed.of_dist fun ε p => ?_⟩
  obtain ⟨Y, v, inv⟩ := exists_values X
  obtain ⟨x, int⟩ := GenericPoint.exists_int (W := matrices L) (n := n) (tendsto_shrink_stableRecedingFilter.comp tendsto_natCast_atTop_atTop)
  obtain ⟨i, d⟩ := ((tendsto_dist_ultralimit x.𝒰 (fun _ => Z) (Y <| x.pt ·)).eventually_lt_const (u := ε) (by rwa [← v.emb_eq, e, ulim_const_eq_ultrapowerDiagonal, dist_self])).exists
  obtain ⟨m, α, k⟩ := int i
  exact ⟨_, k ▸ FarPoint.legField_invariant (inv _) fun _ => ⟨_, rfl⟩, d⟩

end Sht
end Grand
