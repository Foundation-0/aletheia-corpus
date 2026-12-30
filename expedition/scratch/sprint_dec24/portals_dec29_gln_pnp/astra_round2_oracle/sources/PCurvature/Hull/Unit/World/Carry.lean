import PCurvature.Hull.Unit.World.Charged
import PCurvature.Hull.Unit.World.Scales

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
variable [AnyUnit]

section
open Maass GaussianFoundations GaussianFoundations.Motives

class SeparatingWorlds : Prop where
  out : ∃ (L : Lin) (_ : World L) (_ : AllFields AnyUnit.scale L), (Neutral : Class L).HasSwaps ∧ HasReadings L ∧ HardSubspace₂.Separating (Neutral : Class L) ∧
    ∃ (B : GaussianFoundations.Statement.BitPermutationGraphs L) (C : ℝ), ∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ)

end

section
open Maass Maass.HardSubspace₂
namespace Charges
open Maass.HardSubspace₂.Charges GaussianFoundations GaussianFoundations.Motives.Split GaussianFoundations.TestsBoundedBy Filter Equiv
variable {L K : Lin} [World L] {F : Type} [Field F] [NumberField F]

theorem exists_transfer_bits (M : LargeMatrices F L) {C} (Q : ∀ T : Finset Site, Cube L T C) : ∃ (L' : Lin) (_ : World L'),
    (Neutral : Class L').HasSwaps ∧ Nonempty (GaussianFoundations.Statement.BitPermutationGraphs L') ∧ Nonempty (Transfer (onBlocks (L := L)) ∅ L') := by
  obtain ⟨K, _, _, _, H, B, ign, ignθ⟩ := exists_hidden_bits Q
  obtain ⟨act, graph⟩ := exists_ofEnd M.act M.mem_graph
  have size {a : Large F} {D} (h : SizeLe a.1 D) : Size (act a) (Finsupp.linearCombination ℝ M.div D) :=
    size_iff.2 (graph a ▸ ⟨M.bdl_graph a, (M.deg_graph h).ge⟩)
  choose mat tm using fun s => exists_link_hom H.toLink ((copyAt s).comp act) fun a =>
    (H.exists_to (size_copyAt (size (exists_size a).choose_spec) s)).imp fun _ => And.left
  let W : FirstWorld F K := {
    div := H.div ∘ M.div
    div_nonneg v := inf_eq_left.1 (by simpa [M.div_nonneg] using (H.div_inf 0 (M.div v)).symm)
    divisorDegree_div v := (H.divisorDegree_div _).trans (M.divisorDegree_div v)
    div_inf h := by simp only [Function.comp_apply, ← H.div_inf, M.div_inf h, map_zero]
    mat s := toEnd.comp (mat s)
    mat_congr s a b h := congrArg toEnd (H.eq (tm s a) (tm s b) (by
      simp [show act a = act b from Lin.Map.graph_injective (by ext; simp only [graph, M.mem_graph, M.act_congr h])]))
    mat_morphism s a D h := Finsupp.apply_linearCombination ℝ H.div M.div D ▸ mor_toEnd (hidden_size H (tm s a) (size_copyAt (size h) s))
    mat_mat a b h := (hidden_comm H (by simpa) (lies_copyAt (Finset.mem_singleton_self _) _) (lies_copyAt (Finset.mem_singleton_self _) _) (tm _ a) (tm _ b)).map toEnd
    index σ := toEnd (H.θ σ)
    index_one := congrArg toEnd H.θ_one
    index_mul h _ := congrArg toEnd (H.θ_mul _ h)
    index_morphism _ := mor_toEnd (H.size_θ _)
    index_mat {_ σ} s a _ := congrArg toEnd (H.conj (σ := σ) (tm s a) (tm (σ s) a))
    gate γ := toEnd (B.gate γ)
    gate_one := congrArg toEnd B.gate_one
    gate_mul h h' := congrArg toEnd (B.gate_mul h h')
    gate_morphism _ := mor_toEnd (B.size_gate_zero _)
    gate_mat s a _ := ((ign (tm s a)).gate _).map toEnd
    gate_index _ _ := ((ignθ _).gate _).map toEnd
    q := B.q, neutral_q := B.neutral, integrable_q := B.integrable, gate_q := B.gateApplyMem, move_q := B.move_q
    pair_q := ⟨1, one_pos, by simp [B.pair]⟩
    mat_q s a := (ign (tm s a)).q
    index_q ξ t _ := (ignθ _).q ξ t }
  have conj (σ : finitary) {a f g} (t : H.To a f) (u : H.To (fun p => a (p ∘ σ.1)) g) : SemiconjBy (W.θ σ).1 (toEnd f) (toEnd g) :=
    (SemiconjBy.mul_left (H.conj t u) ((ign t).gate _)).map toEnd
  let X : Extra W := {
    gen I x := ∃ f a D, Lies onBlocks I a ∧ (∀ p, Size (a p) D) ∧ H.To a f ∧ toEnd f = x
    mono le := fun ⟨f, a, D, l, r⟩ => ⟨f, a, D, ⟨l.mem.mono fun p m => On.mono m fun _ m => Set.image_mono le m, fun h => l.fixed fun s m => h s (le m)⟩, r⟩
    comm d := by rintro ⟨f, a, -, l, -, t, rfl⟩ ⟨g, b, -, m, -, u, rfl⟩; exact (hidden_comm H d l m t u).map toEnd
    old d := by
      rintro ⟨f, a, D, l, s, t, rfl⟩ h
      cases h with
      | mat b m => exact (hidden_comm H d l (lies_copyAt m _) t (tm _ b)).map toEnd
      | @index σ k =>
        obtain ⟨g, u, -⟩ := H.exists_to fun p => s (p ∘ σ)
        exact congrArg toEnd (H.conj t (H.eq u t (l.fixed fun s m => k s (Finset.disjoint_left.1 d m)) ▸ u)).symm
      | gate => exact ((ign t).gate _).symm.map toEnd
      | proj r => exact W.mul_proj r (isGraph_toEnd f) ((ign t).q _) ((ign t).q _)
    mor := fun ⟨_, _, _, _, s, t, e⟩ => ⟨_, e ▸ mor_toEnd (hidden_size H t s)⟩
    conj σ := fun ⟨_, _, D, l, s, t, e⟩ => let ⟨g, u, _⟩ := H.exists_to fun p => s (p ∘ σ.1)
      ⟨_, ⟨g, _, D, l.comp σ.1, fun p => s _, u, rfl⟩, e ▸ conj σ t u⟩ }
  obtain ⟨L', w, d, ρ, ⟨swaps, bits, -⟩, o, mor, perm⟩ := X.exists_world
  exact ⟨L', w, swaps, ⟨bits⟩, ⟨{
    To a g := ∃ f, ∃ m : toEnd f ∈ X.germ.ring, H.To a f ∧ ρ ⟨_, m⟩ = g
    one := ⟨1, one_mem _, H.one, ρ.map_one⟩
    mul := fun ⟨f, m, t, e⟩ ⟨g, n, u, k⟩ => ⟨f * g, mul_mem m n, H.mul t u, e ▸ k ▸ ρ.map_mul ⟨_, m⟩ ⟨_, n⟩⟩
    sub := fun ⟨f, m, t, e⟩ ⟨g, n, u, k⟩ => ⟨f - g, sub_mem m n, H.sub t u, e ▸ k ▸ ρ.map_sub ⟨_, m⟩ ⟨_, n⟩⟩
    eq := by rintro a b _ _ ⟨f, m, t, rfl⟩ ⟨g, n, u, rfl⟩ e; cases H.eq t u e; rfl
    div := d.div ∘ₗ H.div
    div_inf := by simp [H.div_inf, d.div_inf]
    divisorDegree_div := by simp [H.divisorDegree_div, d.divisorDegree_div]
    exists_to {I _ _} l s := let ⟨f, t, z⟩ := H.exists_to s
      have m : toEnd f ∈ X.germ.gen I := .inr ⟨f, _, _, l, s, t, rfl⟩
      ⟨_, ⟨f, X.germ.gen_mem m, t, rfl⟩, o _ _ m, mor _ _ (mor_toEnd z)⟩
    swap s t := by rintro ⟨f, m, x, rfl⟩ ⟨g, n, y, rfl⟩; exact perm s t _ _ (conj _ x y)
    test := False.elim }⟩⟩

end Charges
end

section
open Maass Maass.HardSubspace₂
namespace Charges
open Maass.HardSubspace₂.Charges GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Split Filter Topology
variable {L L' : Lin} [World L] [World L'] {c : ℝ} {j₀ : ℕ}

theorem MeetsAll.exists_gaussian {K : Type} [Field K] [NumberField K] (h : MeetsAll L c j₀) (𝓦 : Wide AnyUnit.scale K L) (one : 𝓦.unit = 1)
    (swaps : (Neutral : Class L).HasSwaps) {C} (Q : ∀ T : Finset Site, Cube L T C) :
    ∃ (L' : Lin) (_ : World L') (𝓦 : Wide AnyUnit.scale K L') (B : GaussianFoundations.Statement.BitPermutationGraphs L'), 𝓦.unit = 1 ∧ MeetsAll L' c j₀ ∧
      (∀ ξ, TestsBoundedBy.HasKurtosisBound (∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1) (B.q ξ)) ∧ (Neutral : Class L').HasSwaps ∧ HasReadings L' := by
  have s : Site := Classical.arbitrary _
  obtain ⟨L₁, _, swaps₁, ⟨B⟩, ⟨T⟩⟩ := exists_transfer_bits (Wide.large 𝓦 one s) Q
  obtain ⟨A⟩ := First.nonempty_carry T ⟨fun n => blocks (n, s), fun _ => by simp⟩ fun S f o => On.mono o (Set.image_subset_iff.2 fun n m =>
    show (blocks.symm (blocks (n, s))).1 ∈ S by simpa)
  obtain ⟨M, L', _, w, φ, A', B, k⟩ := First.exists_gaussian swaps₁ B
  have ex (a : Consts L) := T.exists_to (lies_copyAt (Finset.mem_singleton_self s) a.1) (size_copyAt (size_zero.2 a.2) s)
  obtain ⟨ρ, t⟩ := exists_link_hom T.toLink ((copyAt s).comp (Subring.subtype _)) fun a => (ex a).imp fun _ => And.left
  let π := (φ.onEnd Unit).comp ρ
  have this a : (On ({s} : Finset Site)).HasMap (π a) ∧ Size (π a) 0 := by
    obtain ⟨f, u, o, z⟩ := ex a
    cases T.eq u (t a) (.of_forall fun _ => rfl)
    exact ⟨let ⟨S, l, k, e⟩ := o; ⟨S, l, k, fun g h => by simpa [π] using (φ.map_perm g _).symm.trans congr(φ $(e g h))⟩, by simpa [π] using size_ext φ z⟩
  have tame a : First.Tame (π a) := ⟨_, _, this a⟩
  let ψ : Consts L →+* End L' := .mk' ⟨⟨fun a => A'.op (π a), by rw [map_one, A'.one]⟩, fun a b => by simp only [map_mul, A'.mul (tame a) (tame b)]⟩
    fun a b => (congrArg A'.op (map_add π a b)).trans (A'.add (tame a) (tame b))
  refine ⟨L', w, A'.wide ((First.Carry.ofExt φ).wide (A.wide 𝓦)), B, one, fun r l => ?_, k⟩
  obtain ⟨X, n, met⟩ := h r l
  obtain ⟨Y, n, e⟩ := exists_moved_eq swaps (ψ.codRestrict _ fun a => size_zero.1 (map_zero A'.div ▸ A'.size (tame a) (this a).2)) n
  exact ⟨Y, n, by simpa only [Request.IsSeparatingSubspace, e] using met⟩

open GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding Module in
theorem separatingWorlds_of_cubes [h : HasScales] (cubes : ∀ {𝒰} {L : ℕ → Lin} [∀ m, World (L m)] {c} {L' : Lin} [World L'], ModelUltralimit 𝒰 L c L' →
    (∀ m, (Neutral : Class (L m)).HasSwaps) → ∀ {C : ℝ}, (∀ m : ℕ, NearCube (Neutral : Class (L m)) m C (1 / (m + 1))) →
      ∃ C', ∀ (s : Type) [Fintype s] [DecidableEq s], Nonempty (Cube L' s C')) : SeparatingWorlds := by
  classical
  obtain ⟨c, p, C, j₀, h⟩ := h
  have : Nonempty Request := ⟨0, 0, 0, 0⟩
  obtain ⟨R, all⟩ := Set.countable_iff_exists_subset_range (α := Request) (s := .univ) |>.1 Set.countable_univ
  have (K : Type) [Field K] [NumberField K] : SomeWorld K fun L _ => MeetsAll L c j₀ ∧ ∃ C, ∀ T : Finset Site, Nonempty (Cube L T C) := by
    choose L _ W unit swaps near met using fun m : ℕ => h K ((Finset.range m).image R) m (1 / (m + 1)) (by positivity)
    obtain ⟨L', w, ⟨Λ⟩⟩ := HasLimits.out _ L (fun _ => 1) (Ultrafilter.of_le atTop) fun _ => one_pos
    obtain ⟨C, Q⟩ := cubes Λ swaps fun m => (near m).some
    refine ⟨L', w, .lim Λ W ⟨1, one_pos, by simp [unit]⟩, tendsto_nhds_unique (Wide.tendsto_unit_lim ..) (by simp [unit]), Λ.hasSwaps_neutral swaps,
      meetsAll_limit Λ fun r l => ?_, C, fun _ => Q _⟩
    obtain ⟨k, e⟩ := @all r trivial
    exact Λ.le_atTop ((eventually_gt_atTop k).mono fun m g => met m r (Finset.mem_image.2 ⟨k, by simpa, e⟩) l)
  have this n := let ⟨_, _, W, one, swaps, h, _, Q⟩ := this (layer n); MeetsAll.exists_gaussian h W one swaps fun T => (Q T).some
  choose L _ W B unit met kurt swaps read using this
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out _ L (fun n => finrank ℚ (layer n)) (Ultrafilter.of_le atTop) fun _ => mod_cast finrank_pos
  obtain ⟨𝔸, -⟩ := AllFields.exists_of_layers Λ W (by simp [unit])
  exact ⟨L', _, 𝔸, Λ.hasSwaps_neutral swaps, ChargedBitReadingsExist.limit Λ.toEquivariantLimit read,
    (meetsAll_limit Λ fun r l => .of_forall (met · r l)).separating p, limit_bits Λ B kurt⟩

end Charges
end

section
open Maass Maass.HardSubspace₂
namespace Charges
open Maass.HardSubspace₂.Charges

instance separatingWorlds [HasScales] : SeparatingWorlds := separatingWorlds_of_cubes exists_cubes

end Charges
end

end PCurvatureTheory.Hull.AnyWorld
