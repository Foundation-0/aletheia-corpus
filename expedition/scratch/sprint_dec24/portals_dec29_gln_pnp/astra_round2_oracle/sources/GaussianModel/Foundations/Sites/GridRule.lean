import GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations
open Finset Lin.Sub

section lattice
variable {α β γ P P' : Type*} [Lattice γ] [OrderBot γ] [RankLattice γ] [PartialOrder P] [PartialOrder P']

structure IsGrid (Q : P → γ) (w : P → ℝ) : Prop where
  antitone : Antitone Q
  rk_sup {U : Finset P} : IsUpperSet (U : Set P) → rk (U.sup Q) = ∑ p ∈ U, w p

namespace IsGrid
variable {Q : P → γ} {w : P → ℝ} (g : IsGrid Q w) {U V : Finset P}
include g

theorem sup_inter [DecidableEq P] (hU : IsUpperSet (U : Set P)) (hV : IsUpperSet (V : Set P)) : (U ∩ V).sup Q = U.sup Q ⊓ V.sup Q := by
  refine eq_of_le_of_rk_le (le_inf (sup_mono inter_subset_left) (sup_mono inter_subset_right)) ?_
  have := rk_sup_add_inf (U.sup Q) (V.sup Q)
  rw [← sup_union, g.rk_sup hU, g.rk_sup hV, g.rk_sup (by simpa using hU.union hV), ← sum_union_inter] at this
  rw [g.rk_sup (by simpa using hU.inter hV)]; linarith

theorem comp (e : P' ≃ P) (he : ∀ p q, e p ≤ e q ↔ p ≤ q) {Q' w'} (hQ : ∀ p, Q (e p) = Q' p) (hw : ∀ p, w (e p) = w' p) : IsGrid Q' w' where
  antitone p q h := by simpa only [hQ] using g.antitone ((he p q).2 h)
  rk_sup {U} hU := by
    simpa [Function.comp_def, hQ, hw] using g.rk_sup (U := U.map e.toEmbedding) fun p q l h =>
      mem_map_equiv.2 (hU ((he ..).1 (by simpa)) (mem_map_equiv.1 h))

variable [Fintype P]

theorem sup_ge [DecidableLE P] (p : P) : ({q | p ≤ q} : Finset P).sup Q = Q p :=
  le_antisymm (Finset.sup_le fun _ h => g.antitone (by simpa using h)) (le_sup (by simp))

theorem rk_eq [DecidableLE P] (p : P) : rk (Q p) = ∑ q with p ≤ q, w q := by
  rw [← g.sup_ge, g.rk_sup (by simp; exact isUpperSet_Ici p)]

theorem weight_eq [DecidableLT P] (p : P) : w p = rk (Q p) - rk (({q | p < q} : Finset P).sup Q) := by
  classical
  rw [g.rk_eq, g.rk_sup (by simp; exact isUpperSet_Ioi p), eq_sub_iff_add_eq, ← sum_insert (by simp)]
  congr 1; ext; simp [le_iff_eq_or_lt, eq_comm]

theorem nonneg (p : P) : 0 ≤ w p := by
  classical
  rw [g.weight_eq, sub_nonneg]; exact rk_mono (Finset.sup_le fun q h => g.antitone (mem_filter.1 h).2.le)

theorem inf_sup [DecidableLT P] (hU : IsUpperSet (U : Set P)) {p : P} (hp : p ∉ U) (h : ∀ q, p < q → q ∈ U) :
    Q p ⊓ U.sup Q = ({q | p < q} : Finset P).sup Q := by
  classical
  rw [← g.sup_ge, ← g.sup_inter (by simp; exact isUpperSet_Ici p) hU]; congr 1; ext q
  simpa using ⟨fun k => k.1.lt_of_ne fun e => hp (e ▸ k.2), fun l => ⟨l.le, h q l⟩⟩

end IsGrid

theorem isGrid_chain {P : Type*} [LinearOrder P] [Fintype P] {C : P → γ} {w : P → ℝ} (hC : Antitone C)
    (h : ∀ p, rk (C p) = ∑ q with p ≤ q, w q) : IsGrid C w := by
  refine ⟨hC, fun {U} hU => ?_⟩
  obtain rfl | n := U.eq_empty_or_nonempty
  · simp
  rw [le_antisymm (Finset.sup_le fun q m => hC (U.min'_le q m)) (le_sup (U.min'_mem n)), h]; congr 1; ext q
  rw [mem_filter_univ]; exact ⟨fun l => hU l (U.min'_mem n), U.min'_le q⟩

theorem isGrid_fin {C : ℕ → γ} {n : ℕ} (hC : Antitone C) (h : C n = ⊥) : IsGrid (fun i : Fin n => C i) fun i => rk (C i) - rk (C (i + 1)) := by
  refine isGrid_chain (fun _ _ l => hC l) fun p => ?_
  have := sum_Ico_sub (fun i => -rk (C i)) p.2.le
  rw [← Fin.map_valEmbedding_Ici, sum_map] at this
  simpa [h, filter_le_eq_Ici, neg_add_eq_sub] using this.symm

namespace IsProduct
variable [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] [Fintype P] [Fintype P']
  {I : α → β → Prop} {t : α → β → γ} (m : IsProduct I t) {Q : P → β} {w : P → ℝ} {F G : P → α} {U : Finset P}
include m

theorem rk_stairs {F : ℕ → α} {C : ℕ → β} (hF : Monotone F) (hC : Antitone C) (h : ∀ i j, I (F i) (C j)) (n : ℕ) :
    rk ((range (n + 1)).sup fun i => t (F i) (C i)) = ∑ i ∈ range n, rk (F i) * (rk (C i) - rk (C (i + 1))) + rk (F n) * rk (C n) := by
  induction n with
  | zero => simp [m.rk_eq, h]
  | succ n ih =>
    have e : t (F (n + 1)) (C (n + 1)) ⊓ (range (n + 1)).sup (fun i => t (F i) (C i)) = t (F n) (C (n + 1)) := by
      refine le_antisymm ((inf_le_inf_left _ (Finset.sup_le fun i l => m.mono (hF (mem_range_succ_iff.1 l)) le_top)).trans ?_)
        (le_inf (m.mono (hF n.le_succ) le_rfl) (le_sup_of_le (self_mem_range_succ n) (m.mono le_rfl (hC n.le_succ))))
      rw [m.inf]; exact m.mono inf_le_right inf_le_left
    rw [range_add_one, sup_insert, eq_sub_of_add_eq (rk_sup_add_inf ..), e, ih, sum_range_succ, m.rk_eq (h ..), m.rk_eq (h ..)]; ring

variable (g : IsGrid Q w)
include g

theorem rk_grid (hF : Monotone F) (h : ∀ p q, I (F p) (Q q)) (hU : IsUpperSet (U : Set P)) :
    rk (U.sup fun p => t (F p) (Q p)) = ∑ p ∈ U, rk (F p) * w p := by
  classical
  induction U using Finset.eraseInduction with | H U ih =>
  obtain rfl | n := U.eq_empty_or_nonempty
  · simp
  obtain ⟨p, hp⟩ := U.exists_minimal n
  have up : IsUpperSet (U.erase p : Set P) := by rw [coe_erase]; exact hU.erase fun q => hp.eq_of_le
  have mem q (l : p < q) : q ∈ U.erase p := mem_erase.2 ⟨l.ne', hU l.le hp.1⟩
  have e : t (F p) (Q p) ⊓ (U.erase p).sup (fun p => t (F p) (Q p)) = t (F p) (({q | p < q} : Finset P).sup Q) := by
    refine le_antisymm ((inf_le_inf_left _ (Finset.sup_le fun q l => m.mono le_top (le_sup l))).trans ?_) ?_
    · rw [m.inf, inf_top_eq, g.inf_sup up (by simp) mem]
    rw [m.flip.finsetSup fun q _ => h p q]
    refine Finset.sup_le fun q l => ?_
    rw [mem_filter_univ] at l
    exact le_inf (m.mono le_rfl (g.antitone l.le)) (le_sup_of_le (mem q l) (m.mono (hF l.le) le_rfl))
  rw [← insert_erase hp.1, sup_insert, sum_insert (by simp), eq_sub_of_add_eq (rk_sup_add_inf ..), e, ih p hp.1 up, m.rk_eq (h ..),
    m.rk_eq (m.flip.indep_finsetSup fun q _ => h p q), g.weight_eq p]; ring

omit g in
theorem grid_sup (h : ∀ p, I (F p) (Q p)) (k : ∀ p, I (G p) (Q p)) :
    (U.sup fun p => t (F p ⊔ G p) (Q p)) = (U.sup fun p => t (F p) (Q p)) ⊔ U.sup fun p => t (G p) (Q p) := by
  simp only [m.sup (h _) (k _)]; exact sup_sup

section
variable (hF : Monotone F) (hG : Monotone G) (h : ∀ p q, I (F p) (Q q)) (k : ∀ p q, I (G p) (Q q)) (hU : IsUpperSet (U : Set P))
include hF hG h k hU

theorem excess_grid : exc (U.sup fun p => t (F p) (Q p)) (U.sup fun p => t (G p) (Q p)) = ∑ p ∈ U, exc (F p) (G p) * w p := by
  rw [exc, ← m.grid_sup (fun _ => h ..) fun _ => k .., m.rk_grid g hG k hU,
    m.rk_grid g (F := fun p => F p ⊔ G p) (hF.sup hG) (fun _ _ => (m.left (h ..) (k ..)).1) hU]
  simp [exc, sub_mul]

theorem dist_grid : dist (U.sup fun p => t (F p) (Q p)) (U.sup fun p => t (G p) (Q p)) = ∑ p ∈ U, dist (F p) (G p) * w p := by
  simp only [dist_eq_excess_add_excess, m.excess_grid g hF hG h k hU, m.excess_grid g hG hF k h hU, add_mul, sum_add_distrib]

theorem grid_inf : (U.sup fun p => t (F p ⊓ G p) (Q p)) = (U.sup fun p => t (F p) (Q p)) ⊓ U.sup fun p => t (G p) (Q p) := by
  refine eq_of_le_of_rk_le (le_inf (sup_mono_fun fun _ _ => m.mono inf_le_left le_rfl) (sup_mono_fun fun _ _ => m.mono inf_le_right le_rfl)) ?_
  have := m.excess_grid g hF hG h k hU
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, m.rk_grid g hF h hU, sub_mul, sum_sub_distrib] at this
  rw [m.rk_grid g (F := fun p => F p ⊓ G p) (hF.inf hG) (fun _ _ => (m.left (h ..) (k ..)).2) hU]; linarith

end

theorem isGrid {A : P' → α} {v : P' → ℝ} (a : IsGrid A v) (h : ∀ p q, I (A p) (Q q)) :
    IsGrid (fun p : P' × P => t (A p.1) (Q p.2)) fun p => v p.1 * w p.2 := by
  classical
  refine ⟨fun _ _ l => m.mono (a.antitone l.1) (g.antitone l.2), fun {U} hU => ?_⟩
  have up {p p' q q'} (l : p ≤ p') (l' : q ≤ q') : (p, q) ∈ U → (p', q') ∈ U := hU ⟨l, l'⟩
  convert m.rk_grid g (U := univ) (F := fun q => ({p | (p, q) ∈ U} : Finset P').sup A)
    (fun _ _ l => sup_mono fun p => by simpa using up le_rfl l) (fun _ _ => m.indep_finsetSup fun _ _ => h ..) (by simp [isUpperSet_univ])
  · refine eq_of_forall_ge_iff fun x => ?_
    simpa [m.finsetSup, h] using forall_comm
  · rw [sum_finset_product_right U univ (fun q => {p | (p, q) ∈ U}) (by simp)]; congr! 1 with q
    rw [a.rk_sup fun _ _ l => by simpa using up l le_rfl, sum_mul]

end IsProduct
end lattice

variable {L : Lin} [Tensor L] {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → Type} [∀ a, PartialOrder (P a)] [∀ a, Fintype (P a)]
  {C : ∀ a, P a → L.Sub Unit} {w : ∀ a, P a → ℝ}

theorem isGrid_pi (g : ∀ a, IsGrid (C a) (w a)) (h : Pairwise fun a b => ∀ p q, Indep (C a p) (C b q)) :
    IsGrid (fun i : ∀ a, P a => univ.inf fun a => C a (i a)) fun i => ∏ a, w a (i a) := by
  suffices ∀ n (e : Fin n → σ), e.Injective →
      IsGrid (fun i : ∀ a, P (e a) => univ.inf fun a => C (e a) (i a)) fun i => ∏ a, w (e a) (i a) by
    let e := Fintype.equivFin σ
    refine (this _ _ e.symm.injective).comp (e.piCongrLeft' P) (fun p q => (e.symm.surjective.forall (p := fun a => p a ≤ q a)).symm)
      (fun i => ?_) fun i => e.symm.prod_comp fun a => w a (i a)
    ext x; simpa using (e.symm.surjective.forall (p := fun a => x ∈ C a (i a))).symm
  intro n e he
  induction n with
  | zero =>
    refine ⟨by simp [antitone_const], fun {U} _ => ?_⟩
    obtain rfl | n := U.eq_empty_or_nonempty
    · simp
    · simp [n.eq_univ]
  | succ n ih =>
    refine (isProduct_inf.isGrid (ih (fun a => e a.succ) (he.comp (Fin.succ_injective n))) (g (e 0)) fun p q => ?_).comp
      (Fin.consEquiv fun a => P (e a)).symm (fun p q => (Fin.forall_fin_succ (P := fun a => p a ≤ q a)).symm) (fun i => ?_) fun i => ?_
    · exact .symm ((Apart _).finsetInf fun a _ => h (he.ne a.succ_ne_zero) ..)
    · ext; simp [Fin.forall_fin_succ, Fin.tail]
    · simp [Fin.prod_univ_succ, Fin.tail]

theorem grid_coordinate [∀ a, OrderBot (P a)] [∀ a, DecidableLE (P a)] (h : ∀ a, C a ⊥ = ⊤) {a : σ} (hC : Antitone (C a)) (p : P a) :
    ({i | p ≤ i a} : Finset (∀ a, P a)).sup (fun i => univ.inf fun a => C a (i a)) = C a p := by
  refine le_antisymm (Finset.sup_le fun i l => (inf_le (mem_univ a)).trans (hC (by simpa using l)))
    (le_sup_of_le (b := Function.update ⊥ a p) (by simp) (Finset.le_inf fun b _ => ?_))
  obtain rfl | n := eq_or_ne b a <;> simp [*]

theorem isGrid_events {B : σ → L.Sub Unit} (h : Pairwise fun a b => Indep (B a) (B b)) :
    IsGrid (fun t : Finset σ => t.inf B) fun t => ∏ a, if a ∈ t then rk (B a) else 1 - rk (B a) := by
  refine (isGrid_pi (C := fun a (b : Bool) => if b then B a else ⊤) (w := fun a b => if b then rk (B a) else 1 - rk (B a))
    (fun a => isGrid_chain (by simp [Antitone, Bool.le_iff_imp]) (by simp only [sum_filter]; simp [Bool.le_iff_imp]))
    fun a b n => by simp [h n]).comp (P' := Finset σ) ⟨fun t a => a ∈ t, fun i => univ.filter (i ·), fun _ => by simp, fun _ => by simp⟩
    (by simp [Pi.le_def, Bool.le_iff_imp, subset_iff]) (fun t => by simp [inf_ite]) (by simp)

end GaussianFoundations
