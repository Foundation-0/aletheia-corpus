import GaussianModel.Foundations.Sheaves.Reduction.Basic
import GaussianModel.Foundations.Slopes.Morphism

noncomputable section
namespace GaussianFoundations
open Lin.Sub Reduction
variable {L : Lin} [World L] [Reductions L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {U V : L.Div} {D : ι → L.Div} {E : κ → L.Div}
  {f f' : L.Map ι κ}

theorem Lin.Map.Mor.reduces (m : f.Mor D E) (dis : U ⊓ V = 0) (hD : ∀ i, -U ≤ D i) (hE : ∀ k, E k ≤ U) :
    Reduces (red V) f (act (red V) f) := reduces_of_deg (fun _ _ => rel_graph) m.bundle_graph₃ m.deg_eq dis hD hE

theorem Lin.Map.Mor.reduces_zero (m : f.Mor D E) (dis : U ⊓ V = 0) (hD : ∀ i, -U ≤ D i) (hE : ∀ k, E k ≤ U - V) (p : PosDiv V) :
    Reduces (red V) f fun _ => 0 := reduces_zero_of_deg (fun _ _ => rel_graph) m.bundle_graph₃ m.deg_eq dis hD hE p

namespace Reduction.Reduces
variable {u u' : (ι → (Red V).M) → κ → (Red V).M}

section
variable {g : (κ → L.M) → ι → L.M} {v} (r : Reduces (red V) f u) (s : Reduces (red V) g v) (e : ∀ x, g (f x) = x)
include r s e

private theorem unit : Keeps (red V) .snd f.graph ∧ ∀ X, X ∈ Set.Icc (f.graph.comap .inl) (f.graph.map .fst) := by
  have H {L : Lin} {R : L.Sub (ι ⊕ κ)} {u : (ι → L.M) → κ → L.M} (h : ∀ x y, R.Rel x y ↔ u x = y) (i : u.Injective) : R.comap .inl = ⊥ :=
    bot_unique fun x m => i (((h x 0).1 (by simpa [Lin.Sub.Rel] using m)).trans ((h 0 0).1 .zero).symm)
  have e' := (s.comp r).unique (by simpa only [e] using Reduces.id)
  have := rk_map_snd_add (red V f.graph)
  rw [H (r.rel_iff fun _ _ => Lin.Map.rel_graph) (Function.LeftInverse.injective (congrFun e')), rk_bot, add_zero, Spec.rk_eq] at this
  exact ⟨(rk_map_le ..).trans this.ge, by simp [H (fun _ _ => Lin.Map.rel_graph) (Function.LeftInverse.injective e)]⟩

theorem red_image (X : L.Sub ι) : red V (f.image X) = (red V f.graph).relImage (red V X) :=
  let ⟨k, h⟩ := unit r s e; (r.keeps fun _ _ => Lin.Map.rel_graph).relImage k (h X).1 (h X).2

theorem distAt_image (p : PosDiv V) (X Y : L.Sub ι) : distAt V (f.image X) (f.image Y) = distAt V X Y := by
  have ⟨k, h⟩ := unit r s e
  rw [distAt_eq p, distAt_eq p]; exact (r.keeps fun _ _ => Lin.Map.rel_graph).dist_relImage k (h X) (h Y)

end

theorem distAt_graph_le {g : (ι → L.M) → μ → L.M} {v} (r : Reduces (red V) f u) (r' : Reduces (red V) f' u') (s : Reduces (red V) g v)
    (e : ∀ x, v x = 0 → u x = u' x) (p : PosDiv V) : distAt V f.graph f'.graph ≤ 2 * Nat.card μ := by
  obtain ⟨S, -, s⟩ := s
  have a := r.rel_iff fun _ _ => Lin.Map.rel_graph
  have l : red V f.graph ⊓ ((red V S).relPreimage ⊥).comap .fst ≤ red V f.graph ⊓ red V f'.graph := by
    simp only [rel_le_iff, rel_inf, rel_comap_fst, mem_relPreimage, a, s, r'.rel_iff fun _ _ => Lin.Map.rel_graph, mem_bot]; grind
  have l := rk_mono l
  rw [Reduction.rk_inf_comap, graph_map_fst a, excess_of_ge₂ le_top, rk_top, relPreimage_bot, rk_inf_eq_dist, ← distAt_eq p] at l
  linarith [rk_map_snd_add (red V S), Reduction.rk_graph s, rk_le_card ((red V S).map .snd), Reduction.rk_graph a,
    Reduction.rk_graph (r'.rel_iff fun _ _ => Lin.Map.rel_graph)]

end Reduction.Reduces
end GaussianFoundations
