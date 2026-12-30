import GaussianModel.Foundations.CodesAndCurves.Rigidity.AnyConstant
import GaussianModel.Foundations.CurveSquare.Smoothing.SlopeAdditivityPrice
import GaussianModel.Foundations.RiemannRoch.Basic

noncomputable section
namespace GaussianFoundations.Rigid
open Lin.Sub Rules Sheaf Filter
variable {L K : Lin} [World L] [World K] [Sheaves L] [Sheaves K] {ι κ : Type} [Finite ι] [Finite κ] {P : Class L} {φ : PartialRankEmbedding P K}

def Match (φ : PartialRankEmbedding P K) (F : L.Sheaf ι) (G : K.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), P X ∧ Bdl X ∧ (sheaf X).map f = F ∧ (sheaf (φ X)).map f = G

private theorem fibre_eq {α β : Type} [Finite α] [Finite β] {X : L.Sub α} {Y : L.Sub β} (b : Bdl X) (b' : Bdl Y) (f : Mat α ι) (f' : Mat β κ)
    (g : Mat ι κ) : (sheaf (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst))).map (f.comp .fst) = (sheaf X).map f ⊓ ((sheaf Y).map f').comap g := by
  rw [sheaf_inf (by in_class) (by in_class), sheaf_prod b b', sheaf_ker]
  ext x; simp only [Lin.Sub.mem_map, mem_inf, mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩

variable {F F' : L.Sheaf ι} {G G' : K.Sheaf ι}

namespace Match

theorem match_sheaf_of_bundle {X : L.Sub ι} (m : P X) (b : Bdl X) : Match φ (sheaf X) (sheaf (φ X)) := ⟨ι, ‹_›, X, 1, m, b, by simp⟩
theorem mem : Match φ F G → images P F := fun ⟨κ, _, X, f, m, b, e, _⟩ => ⟨κ, _, X, f, m, b, e⟩

protected theorem map (g : Mat ι κ) : Match φ F G → Match φ (F.map g) (G.map g) :=
  fun ⟨_, _, X, f, m, b, e, e'⟩ => ⟨_, _, X, g.comp f, m, b, by rw [← e, Lin.Sub.map_map], by rw [← e', Lin.Sub.map_map]⟩

variable (S : Scales φ 1)
include S

theorem fibre (g : Mat ι κ) {F' G'} : Match φ F G → Match φ F' G' → Match φ (F ⊓ Lin.Sub.comap g F') (G ⊓ Lin.Sub.comap g G') := by
  rintro ⟨_, _, X, f, m, b, rfl, rfl⟩ ⟨_, _, Y, f', m', b', rfl, rfl⟩
  refine ⟨_, _, _, _, by in_class, by in_class, fibre_eq b b' f f' g, ?_⟩
  rw [φ.map_inf (by in_class) (by in_class), φ.map_prod m m', φ.map_comap _ P.bot, φ.map_bot, fibre_eq (S.bdl m b) (S.bdl m' b')]

protected theorem inf (h : Match φ F G) (h' : Match φ F' G') : Match φ (F ⊓ F') (G ⊓ G') := by simpa using fibre S 1 h h'

protected theorem comap (h : Match φ F G) (g : Mat κ ι) : Match φ (F.comap g) (G.comap g) := by simpa using fibre S g (match_sheaf_of_bundle P.top Bdl.top) h

protected theorem sup (h : Match φ F G) (h' : Match φ F' G') : Match φ (F ⊔ F') (G ⊔ G') := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap S _).inf S (h'.comap S _)).map _

protected theorem move (g) : Match φ F G → Match φ (move g F) (move g G) := by
  rintro ⟨_, _, X, f, m, b, rfl, rfl⟩
  exact ⟨_, _, perm g X, f, S.copious.perm g m, by simpa, by simp [move_sheaf], by simp [move_sheaf, S.map_perm g m]⟩

theorem numbers (h : Match φ F G) : rk (sat G) = rk (sat F) ∧ height G = height F ∧ ∀ w, H0 ⊥ G w = H0 ⊥ F w := by
  obtain ⟨_, _, X, f, m, b, rfl, rfl⟩ := h
  have b' := S.bdl m b; have m' : P (X ⊓ ker f) := by in_class
  have s : IsSubbundlePair (X ⊓ ker f) X := ⟨by in_class, b, inf_le_left⟩
  have e : φ X ⊓ ker f = φ (X ⊓ ker f) := by rw [φ.map_inf m (by in_class), φ.map_comap _ P.bot, φ.map_bot]
  refine ⟨?_, ?_, fun w => ?_⟩
  · rw [Hom.map_map, Hom.map_map, sat_sheaf b, sat_sheaf b', ← φ.map_map f m, φ.rk_eq (P.map m)]
  · rw [height_map_sheaf f b, height_map_sheaf f b', e, S.ht_eq m b, S.ht_eq m' s.1, one_mul, one_mul]
  · rw [H0_map_sheaf f b, H0_map_sheaf f b', e]; simpa using S.h0_eq m' m s w

theorem le_iff (h : Match φ F G) (h' : Match φ F' G') : G ≤ G' ↔ F ≤ F' := by
  have k {L : Lin} [World L] [Sheaves L] (F F' : L.Sheaf ι) : F ≤ F' ↔ rk (sat F) ≤ rk (sat (F ⊓ F')) ∧ height (F ⊓ F') ≤ height F :=
    ⟨fun l => by rw [inf_eq_left.2 l]; simp, fun h => inf_eq_left.1 (eq_of_le inf_le_left (sat_eq_of_rk_le inf_le_left h.1).ge h.2)⟩
  have a := h.numbers S; have b := (h.inf S h').numbers S
  rw [k, k, a.1, a.2.1, b.1, b.2.1]

theorem unique (h : Match φ F G) (h' : Match φ F' G) : F = F' := ((h.le_iff S h').1 le_rfl).antisymm ((h'.le_iff S h).1 le_rfl)

end Match

namespace Scales
variable (S : Scales φ 1)
include S

section
variable [Places L] (s : HasManyDisjointDivisors (images P)) (dense : ∀ A : L.Sub Unit, P A → ∀ ε > 0, ∃ B, (P B ∧ Bdl B) ∧ dist A B < ε)
include s dense

theorem hp_le {A : L.Sub Unit} (m : P A) (b w : ℝ) : hp b (φ A) w ≤ hp b A w := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  wlog a : Bdl A generalizing A η
  · obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (half_pos hη) |b|
    obtain ⟨B, k, near⟩ := dense A m ε hε
    grw [hp_le_hp_add_mul_exc b _ (φ B), this k.1 _ (half_pos hη) k.2, hp_le_hp_add_mul_exc b B A, φ.exc_apply_apply m k.1]
    nlinarith [abs_nonneg b, dist_eq_excess_add_excess A B]
  refine Rules.hp_le fun X x => ?_
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη (2 + ht (φ A) + |w|)
  obtain ⟨I, ⟨_, _, Y, f, y, y', e⟩, r, hI, up⟩ := s.collect a b hε
  obtain ⟨J, k⟩ : ∃ J, Match φ I J := ⟨_, _, _, Y, f, y, y', e, rfl⟩
  obtain ⟨U, cU, oX, oA⟩ := Site.exists_large ((eventually_on X).and (eventually_on (φ A)))
  obtain ⟨V, cV, oJ⟩ := exists_lies J
  obtain ⟨g, dg⟩ := Site.exists_disjoint cV cU
  replace oJ := Lies.image oJ g
  obtain ⟨G, -, -, le, -, low⟩ := exists_induced (b := b) (ε := ε) x (S.bdl m a) (Lies.apart oJ (lies_sheaf oX) dg.symm)
    (Lies.apart oJ (lies_sheaf oA) dg.symm) (by simpa [(k.numbers S).1] using r) (by simpa [(k.numbers S).2.1] using hI)
  have := (le_H0 bot_le le w).trans (((((Match.match_sheaf_of_bundle m a).sup S (k.move S g)).numbers S).2.2 w).trans_le (up g w))
  simp only [height_bot, Lax.map_bot, rk_bot] at this; linarith [low w]

theorem subbundle_of_image_subbundle {C : Constants L} (l : C.toClass ≤ P) {A : L.Sub ι} (m : P A) (h : Bdl (φ A)) : Bdl A := by
  cases isEmpty_or_nonempty ι
  · rw [show A = ⊥ from le_bot_iff.1 fun x _ => Subsingleton.elim x 0]; exact Bdl.bot
  obtain ⟨Φ, p, c, i⟩ := exists_packing C.ample ι A
  refine bundle_of_bundle_pack p (C.bundle_of_constant c) i ?_
  replace h := map_pack φ (l c) m ▸ Bdl.pack (S.bdl (l c) (C.bundle_of_constant c)) h
  replace m := P.pack (l c) m
  generalize pack Φ A = A at *
  refine (subbundle_of_h0_bound (c := ht (φ A) + 1) (.of_forall fun w => ?_)).1
  obtain ⟨b, k⟩ := exists_hp_le A w one_pos
  linarith [S.hp_le s dense m b w, h0_le_hp b (φ A) w, φ.rk_eq m ▸ le_h0_bot h le_rfl w]

end

theorem sections {I : Type} {C : Constants L} {C' : Constants K} {A : I → L.Sub Unit} {A' : I → K.Sub Unit} (σ : Sections C A) (ψ : Emb L K)
    (lC : C.toClass ≤ P) (lP : P ≤ C.regular A) (same : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C X → φ X = ψ X)
    (const : ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), C' Y ↔ ∃ X, C X ∧ ψ X = Y)
    (reg : ∀ {ι : Type} [Finite ι] {Y : K.Sub ι}, C'.regular A' Y → Bdl Y → ∃ X, P X ∧ Bdl X ∧ φ X = Y) :
    ∃ σ' : Sections C' A', σ'.sites = σ.sites := by
  classical
  let B {ι : Type} [Finite ι] (G : K.Sheaf ι) : L.Sheaf ι := if h : ∃ F, Match φ F G then h.choose else ⊥
  have eq {ι : Type} [Finite ι] {F} {G : K.Sheaf ι} (h : Match φ F G) : B G = F :=
    (dite_eq_left_of_eq_true (eq_true ⟨F, h⟩)).trans (Match.unique S (Exists.choose_spec (p := (Match φ · G)) _) h)
  have mv {ι : Type} [Finite ι] g (G : K.Sheaf ι) : B (move g G) = move g (B G) := by
    by_cases h : ∃ F, Match φ F G
    · rw [eq h.choose_spec, eq (h.choose_spec.move S g)]
    have : ¬∃ F, Match φ F (move g G) := fun ⟨_, k⟩ => h ⟨_, by simpa using k.move S g⁻¹⟩
    simp only [B, h, this, dite_false, Lax.map_bot]
  clear_value B
  have dom {ι : Type} [Finite ι] {G : K.Sheaf ι} (h : C'.sheavesOff A' σ.sites G) : Match φ (B G) G ∧ σ.Dom (B G) := by
    obtain ⟨⟨_, _, Y, f, r, b', e⟩, T, l, c, fix⟩ := h
    obtain ⟨X, m, b, rfl⟩ := reg r b'
    have k : Match φ _ G := ⟨_, _, X, f, m, b, rfl, e⟩
    exact ⟨eq k ▸ k, ⟨_, _, X, f, lP m, b, (eq k).symm⟩, T, l, c, fun g h => by rw [← mv, fix g h]⟩
  have pm {ι : Type} [Finite ι] g {X : L.Sub ι} (c : C X) : ψ (perm g X) = perm g (ψ X) := by rw [← same c, ← same (C.perm g c), S.map_perm g (lC c)]
  have on {ι : Type} [Finite ι] {T} {X : L.Sub ι} (c : C X) : On T (ψ X) ↔ On T X := by simp only [On, ← pm _ c, Emb.eq_iff]
  exact ⟨{
    sites := σ.sites
    countable := σ.countable
    T k w := ψ (σ.T k w)
    Γ k G := ψ (σ.Γ k (B G))
    const_T k w := (const _).2 ⟨_, σ.const_T k w, rfl⟩
    on_T k w := (on (σ.const_T k w)).2 (σ.on_T k w)
    T_mono k _ _ l := ψ.le_iff.2 (σ.T_mono k l)
    rk_T p l := by rw [ψ.rk_eq, σ.rk_T p l]
    map_T h _ l := by rw [← σ.map_T h l, Hom.map_map]
    const_Γ k _ := (const _).2 ⟨_, σ.const_Γ .., rfl⟩
    Γ_move k g G h := by rw [mv, σ.Γ_move k _ h, pm g (σ.const_Γ ..)]
    Γ_inf k _ _ h h' := by rw [eq ((dom h).1.inf S (dom h').1), σ.Γ_inf k (dom h).2 (dom h').2, Hom.map_inf]
    Γ_comap k f _ h := by rw [eq ((dom h).1.comap S f), σ.Γ_comap k f (dom h).2, Hom.map_comap]
    Γ_const k Y c' o := by
      obtain ⟨X, c, rfl⟩ := (const _).1 c'
      rw [eq (same c ▸ Match.match_sheaf_of_bundle (lC c) (C.bundle_of_constant c)), σ.Γ_const k c ((on c).1 o), Lax.map_right]
    comap_widen h _ := by rw [← Hom.map_comap, σ.comap_widen]
    rk_inf_T h p l := by rw [← Lax.map_left, ← Hom.map_inf, Emb.rk_eq, σ.rk_inf_T (dom h).2 p l, ((dom h).1.numbers S).2.2]
    generation f _ _ _ G h p l l' := by
      simp only [← Lax.map_left, ← Hom.map_inf, ← Hom.map_map, Emb.excess_hom_eq, (((dom h).1.map f).numbers S).1, H1, (dom h).1.numbers S]
      simpa [H1] using σ.generation f (dom h).2 p l l' }, rfl⟩

end Scales
end GaussianFoundations.Rigid
