import GaussianModel.AllRanks.ModeratePlaces.Main
import GaussianModel.AllRanks.Values.Rank.Main
import GaussianModel.AllRanks.ShtukaField.ReflectionExchange
import GaussianModel.AllRanks.ShtukaField.Cone.CoverDegree
import GaussianModel.AllRanks.Chain.Structure
import GaussianModel.AllRanks.RestrictionOfScalars.Adeles
import GaussianModel.AllRanks.VarietyProperties.PolytopeFibres
import GaussianModel.AllRanks.VarietyProperties.Lattices
import GaussianModel.AllRanks.VarietyProperties.ModeratePlaces
import GaussianModel.AllRanks.VarietyProperties.ShtukaCover

noncomputable section

namespace Grand

open GaussianFoundations Maass Filter Topology 𝔸

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

namespace Sht

variable {I : Type*} {l : Filter I} {u u' : I → InvertibleMatrixClass (Sht (matrices L) n)} {φ ψ : Exponent n}

def IsUnitOf (l : Filter I) (u : I → InvertibleMatrixClass (Sht (matrices L) n)) (φ : Exponent n) : Prop := ∀ ⦃s : Sight n _⦄, s.IsFar → s.Agrees l u φ

namespace IsUnitOf

protected theorem one : IsUnitOf (L := L) (n := n) l (fun _ => 1) 0 := fun _ _ => .one

variable (h : IsUnitOf l u φ)
include h

theorem agree (k : IsUnitOf l u' φ) {s : Sight n _} (far : s.IsFar) : s.sizes.Agree l u u' := (h far).agree (k far)

protected theorem mul (k : IsUnitOf l u' ψ) : IsUnitOf l (fun i => u i * u' i) (φ + ψ) := fun _ f => (h f).mul (k f)

protected theorem inv : IsUnitOf l (fun i => (u i)⁻¹) (-φ) := fun _ f => (h f).inv

protected theorem flow (ξ : ℝ) : IsUnitOf l (fun i => InvertibleMatrixClass.emb (flow _ n ξ) (u i)) (ξ.exp • φ) := fun _ f => (Sight.agrees_comp.1 (h (f.flow ξ)) :)

protected theorem act {g} (m : g ∈ linearGL n) : IsUnitOf l (fun i => InvertibleMatrixClass.emb (act _ g) (u i)) (g • φ) := fun _ f =>
  (Sight.agrees_comp.1 (h (f.act ⟨g, m⟩)) :)

theorem of_disc (e : ∀ ⦃s : Sight n (Sht (matrices L) n)⦄, s.IsFar → disc (s.ρ φ) (s.ρ ψ) = 0) : IsUnitOf l u ψ := fun s f =>
  squeeze_zero (fun _ => disc_nonneg ..) (fun _ => (disc_triangle _ (s.ρ φ) _).trans_eq (by rw [e f, add_zero]; rfl)) (h f)

variable [NeZero n]

protected theorem multGL (a) : IsUnitOf l u (multGL n a • φ) := h.of_disc fun _ f => (disc_comm ..).trans (f.disc_mult a φ)

theorem even : IsUnitOf l u φ.exponentFieldMirror.exponentFieldMirror := h.of_disc fun s f => by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, ψ + ψ = φ := ⟨(2⁻¹ : ℝ) • φ, by module⟩
  have e : (ψ + ψ).exponentFieldMirror.exponentFieldMirror.val = Chain.shrink (-1 : ℚˣ) ψ.val + ψ.val := by
    ext x; simp only [Exponent.val_exponentFieldMirror, Test.fmirror_fmirror]; simp [Chain.shrink_apply]; ring
  rw [e, Exponent.val_add, s.ρ.add, s.ρ.add, disc_comm]
  refine le_antisymm ((disc_mul ..).trans ?_) (disc_nonneg ..)
  simpa only [Value.disc_shrink f, zero_add, map_one, one_smul] using (f.disc_mult 1 ψ).le

protected theorem mirror (m : Mirror (matrices L) n) (H : FarHeight (matrices L) n) {s} (e : s = H.sight ∨ s = H.sight.mirror m.symm) (ξ) {g} (lin : g ∈ linearGL n) :
    ((s.flow ξ).act g).Agrees l (fun i => InvertibleMatrixClass.emb m.emb (u i)) φ.exponentFieldMirror := by
  have key {u φ} (h : IsUnitOf l u φ) : s.Agrees l (fun i => InvertibleMatrixClass.emb m.emb (u i)) φ.exponentFieldMirror := by
    obtain rfl | rfl := e
    · exact (Sight.agrees_comp.1 (h (.first H m)) :)
    have e (v) : InvertibleMatrixClass.emb m.symm.emb (InvertibleMatrixClass.emb m.emb v) = InvertibleMatrixClass.emb (flow _ n 0) v := (InvertibleMatrixClass.emb_comp ..).symm.trans (Lower.emb_congr (by simp) v)
    simpa only [Sight.agrees_comp, e, Real.exp_zero, one_smul, Operator.fmirror_apply, Exponent.val_exponentFieldMirror] using h.even.flow 0 (.second H)
  rw [Sight.agrees_comp, Sight.agrees_comp]
  convert key ((h.act (inverseTransposeOverField_mem lin)).flow (ξ + (absDet g).log)) using 2 with i
  · simp only [← InvertibleMatrixClass.emb_comp]; exact Lower.emb_congr (fun A => m.flow_act_apply A ξ lin) _
  · simp [Test.fmirror_act, smul_smul, Real.exp_add, Real.exp_log (absDet_pos g), (absDet_pos g).ne']

end IsUnitOf

variable (L n) in
theorem exists_units [NeZero n] : ∃ l : Filter (Exponent n → InvertibleMatrixClass (Sht (matrices L) n)), l.NeBot ∧ ∀ φ, IsUnitOf l (· φ) φ :=
  (HasFarUnits.out (W := matrices L) (n := n)).exists_filter.imp fun _ h => ⟨h.1, fun φ s f => h.2 s f φ⟩

end Sht

namespace Setting

open Place

variable [NeZero n] (𝓖 : Setting L n)

theorem signed : (Place.numbers 𝓖).Signed :=
  Sign.signed (fieldRank_pos n) (hasPowers_numbers 𝓖 𝓖.hasPowers) (Sign.isSteady_of_seesChains (seesChains (Value.hasChains 𝓖)))

@[simps numbers] def shtukas (two : 2 ≤ frank n) : Shtukas n where
  numbers := Place.numbers 𝓖
  signed := 𝓖.signed
  places := seesChains (Value.hasChains 𝓖)
  act := numbers_act 𝓖 two
  exceptional := by
    obtain ⟨H, C, e, inj⟩ := exists_small (matrices L) n
    obtain ⟨X⟩ := H.nonempty_farChains e inj
    obtain ⟨𝓗, mem⟩ := Setting.exists_large two {.second H}
    obtain ⟨j, χ, mass, edge⟩ := 𝓗.leg
    obtain ⟨c, -, e⟩ := Setting.num_eq_smul two 𝓗 𝓖
    refine (seesChain (Value.hasChains 𝓗) X X.fixed (Finset.singleton_subset_iff.1 mem) mass edge).imp fun k h φ s => ?_
    obtain ⟨x, m, fixed, major, tube, sees⟩ := h φ s
    refine ⟨x, m, fixed, major, tube, fun E D p a near lim => sees E D p a near fun Z b Δ z q r => ?_⟩
    simpa only [Place.numbers, Numbers.comap_num, e, LinearMap.smul_apply, smul_eq_mul, mul_zero] using (lim Z b Δ z q r).const_mul c

end Setting

theorem exists_shtukas (F : Type) [Field F] [NumberField F] {k : ℕ} (two : 2 ≤ k) :
    letI := HasField.of F k (by omega); Nonempty (Shtukas (k * Module.finrank ℚ F)) :=
  letI := HasField.of F k (by omega); nonempty_shtukas two

end Grand
