module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiniteLengthEndomorphisms
public import AbcConjecture.Foundations.HadamardValuedLattices.GeneratedSystems
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength
public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PP
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.mapEnd_mono (f : M.defEnd) {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  Submodule.map_mono h

def Sub.Stable (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem act_end (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    act M.W t (fun i => f (x i)) = fun k => f (act M.W t x k) := by
  funext k
  simp [act_apply]

theorem Word.stable {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.Stable f) {S : M.Sub ι}
    (hS : Word 𝒰 ι S) : S.Stable f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.mem_bot.1 hx, Sub.mem_bot]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.mem_sup.1 hx
    exact Sub.mem_sup.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, act_end f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.mem_comap, act_end]
    exact a _ hx

theorem Sub.split_iff_stable {e : M.defEnd} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.mapEnd e ⊤) ⊔ (S ⊓ Sub.mapEnd (1 - e) ⊤) ↔ S.Stable e.1 := by
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.mem_sup.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.mem_sup.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1 - e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end PP

namespace FiniteLengthSystem
open HCone PP
variable {R : Type} [CommRing R] {M N : FiniteLengthSystem.{u} R} {ι : Type} [Fintype ι]

theorem length_mapEnd_of_injective₂ {f : M.toPP.defEnd} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    lg (S.mapEnd f : M.Sub Unit) = lg S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G : M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.comap (sel R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _ : Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.mem_comap_selection_iff
  have left : G.map (sel R Sum.inl) = S := Sub.ext fun y => Sub.mem_map_selection_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (sel R Sum.inr) = S.mapEnd f := Sub.ext fun y => Sub.mem_map_selection_iff.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero : ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have kerl : G ⊓ Sub.comap (sel R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.mem_bot.1 (Sub.mem_comap_selection_iff.1 hx.2)) ())
  have kerr : G ⊓ Sub.comap (sel R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.mem_bot.1 (Sub.mem_comap_selection_iff.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := length_eq_map_add_ker (sel R Sum.inl) G
  have h₂ := length_eq_map_add_ker (sel R Sum.inr) G
  rw [left, kerl] at h₁
  rw [right, kerr] at h₂
  linarith

theorem exists_isometry_end {f : M.toPP.defEnd} (hf : Function.Bijective f.1) : ∃ φ : M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).Stable f.1 := by
  have top : Sub.mapEnd f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf : ∀ A B : M.Sub Unit, Sub.mapEnd f (A ⊓ B) = A.mapEnd f ⊓ B.mapEnd f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F : M.Sub Unit →o M.Sub Unit := ⟨Sub.mapEnd f, fun _ _ => Sub.mapEnd_mono f⟩
  refine ⟨Fil.mapVal F (length_mapEnd_of_injective₂ hf.1) top, Isometry.of_dist_eq (Fil.dist_mapVal F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine Fil.ext (funext fun a => eq_of_le_of_length_le₂ ?_ (length_mapEnd_of_injective₂ hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

section Cl
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem word_mem_cl {S : M.Sub ι} (h : Word 𝒰 ι S) : S ∈ M.WordClosure 𝒰 ι := fun ε hε => ⟨S, h, by rwa [ValLat.d1_self]⟩

theorem cl_lim {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.WordClosure 𝒰 ι, ValLat.d1 S T < ε) : S ∈ M.WordClosure 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [ValLat.d1_triangle S T B]⟩

theorem cl_mono (h : 𝒰 ⊆ 𝒰') : M.WordClosure 𝒰 ι ⊆ M.WordClosure 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩

variable {φ : M.toPP.Hom N.toPP} (hφ : ∀ S : M.Sub ι, lg (M := N) (φ.app ι S) = lg S)
include hφ

theorem d1_app_le (S T : M.Sub ι) : ValLat.d1 (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ ValLat.d1 S T :=
  ValLat.d1_map_le (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T

theorem app_mem_cl (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.WordClosure 𝒰 ι) : φ.app ι S ∈ N.WordClosure 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.word (fun U hU => .gen (h U hU)) hB.1, (d1_app_le hφ S B).trans_lt hB.2⟩
end Cl

theorem app_eq_of_mem_cl {𝒰 : Set (M.Sub Unit)} {φ : M.toPP.Hom M.toPP} (hφ : ∀ S : M.Sub ι, lg (φ.app ι S) = lg S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.WordClosure 𝒰 ι) : φ.app ι S = S := by
  refine ValLat.eq_of_d1 (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ValLat.d1_nonneg _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.eq_on_word (ψ := Hom.id _) h hB
  have h₁ := d1_app_le hφ S B
  have h₂ := ValLat.d1_triangle (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [ValLat.d1_comm B S] at h₂
  linarith

section Keeps
variable {x x' : M.F} (h : Fil.Opp x x') (hm : x.mean = 0)
include h hm

theorem exists_complementIdempotents : ∃ E : Set M.toPP.defEnd, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, Fil.KeepsSub x x' S ↔ ∀ e ∈ E, S.Stable e.1 := by
  choose e he h₁ h₂ using exists_idem h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [keeps_iff h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.split_iff_stable (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.split_iff_stable (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)

theorem keepsSub_of_mem_cl {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Fil.KeepsSub x x' U) {S : M.Sub Unit}
    (hS : S ∈ M.WordClosure 𝒰 Unit) : Fil.KeepsSub x x' S := by
  obtain ⟨E, -, hE⟩ := exists_complementIdempotents h hm
  refine (isClosed_par x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  refine ⟨Fil.ind B, (hE B).2 fun e he => hB.stable fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← Fil.dist_ind_sq] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end Keeps

theorem keeps_proj {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) {n n' m m' y : M.F}
    (h : Fil.Opp n n') (hn : n.mean = 0) (hm : Fil.Opp m m') (km : Fil.Keeps n n' m) (km' : Fil.Keeps n n' m')
    (ky : Fil.Keeps n n' y) : Fil.Keeps n n' (Hadamard.proj {z | Par m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := exists_complementIdempotents h hn
  refine fun a => (hE _).2 fun e he => ?_
  have ee : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f : M.toPP.defEnd := 1 + (α - 1) • e
  have hf : ∀ w, f.1 w = w + (α - 1) • e.1 w := fun _ => rfl
  have bij : Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w + (α⁻¹ - 1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, _root_.map_smul, ee] <;> match_scalars <;> field_simp <;> ring
  have stable : ∀ S : M.Sub Unit, S.Stable f.1 ↔ S.Stable e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α - 1) (hS x hx))⟩
    convert S.1.smul_mem (α - 1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := exists_isometry_end bij
  have kept : ∀ z, Fil.Keeps n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (stable _).2 ((hE _).1 (hz b) e he)
  have zero : φ 0 = 0 := kept 0 ((h.keeps_iff 0).2 (par_zero n n'))
  have cc := cconv_par hm
  have hp : Par m m' (Hadamard.proj {z | Par m m' z} y) := Hadamard.proj_mem cc y
  refine (stable _).1 ((fix _).1 (Hadamard.proj_unique cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, Par, ← kept m km, ← kept m' km', map_coneInner iso zero, map_coneInner iso zero, kept m km,
      kept m' km']
  · nth_rw 1 [← kept y ky]
    exact (iso.dist_eq _ _).le
end FiniteLengthSystem

end AbcFoundations
