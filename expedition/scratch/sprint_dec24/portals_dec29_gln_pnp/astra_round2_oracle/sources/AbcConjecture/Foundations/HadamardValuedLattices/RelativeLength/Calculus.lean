module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength
public import AbcConjecture.Foundations.HadamardValuedLattices.WordNormalForm
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace AbcFoundations.RelLength
universe u
open PP PP.Sub

variable {R : Type} [CommRing R] (M : PreLen.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_self (A : M.toPP.Sub ι) : M.rel A A = 0 := M.rel_of_le le_rfl

theorem rel_sup_left (A B : M.toPP.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.map_one, comap_one] using M.rel_map 1 A B

theorem rel_congr {A B B' : M.toPP.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf, h, M.rel_inf]

theorem rel_mono_left {A A' : M.toPP.Sub ι} (h : A ≤ A') (B : M.toPP.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := rel_congr M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (rel_sup_left M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.rel_inf _ _

theorem rel_anti_right (A : M.toPP.Sub ι) {B B' : M.toPP.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf A B, ← M.rel_inf A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_mono {A A' B B' : M.toPP.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (rel_mono_left M hA B).trans (rel_anti_right M A' hB)

theorem rel_triangle (A B C : M.toPP.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_anti_right M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf, M.rel_inf]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_mono_left M inf_le_right C)

theorem rel_inf_le (A B C : M.toPP.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (rel_congr M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (rel_mono_left M inf_le_left B)

theorem rel_sup_le (A B C : M.toPP.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (rel_mono_left M (sup_le_sup_left le_sup_right A) _).trans
    ((rel_sup_left M A (B ⊔ C)).trans_le (rel_anti_right M A le_sup_left))

theorem rel_sup_sup_le (A A' B B' : M.toPP.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle M _ (A' ⊔ B) _).trans (add_le_add (rel_sup_le M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_sup_le M _ _ _

theorem rel_inf_inf_le (A A' B B' : M.toPP.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle M _ (A' ⊓ B) _).trans (add_le_add (rel_inf_le M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_inf_le M _ _ _

theorem rel_map_left (t : Matrix κ ι R) (A : M.toPP.Sub ι) (B : M.toPP.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) := by rw [← M.rel_map, rel_sup_left]

theorem rel_map_le (t : Matrix κ ι R) (A B : M.toPP.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (rel_map_left M t A _).trans_le (rel_anti_right M A (le_comap_map t B))

theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toPP.Sub κ) : M.rel (A.comap t) (B.comap t) ≤ M.rel A B :=
  (rel_map_left M t _ B).ge.trans (rel_mono_left M (map_comap_le t A) B)

theorem rel_comap_equiv (e : κ ≃ ι) (A B : M.toPP.Sub κ) :
    M.rel (A.comap (sel R e)) (B.comap (sel R e)) = M.rel A B := by
  have top : (⊤ : M.toPP.Sub ι).map (sel R e) = ⊤ :=
    top_unique fun y _ => mem_map_selection_iff.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← rel_map_left, map_comap, top, top_inf_eq]

theorem map_pi {J : Type} [Fintype J] {N : PP.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.pi C).map (sel R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => mem_map_selection_iff.trans ⟨fun ⟨x, hx, e⟩ => e ▸ mem_pi.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, mem_pi.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem mem_pi_piecewise {J : Type} [Fintype J] [DecidableEq J] {N : PP.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.pi fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.pi A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [mem_pi, mem_pi, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem rel_pi_piecewise {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toPP.Sub ι) (s : Finset J) :
    M.rel (Sub.pi A) (Sub.pi fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using rel_self M _
  | insert j s hj ih =>
    have cut : (Sub.pi fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.pi fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).comap (sel R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [mem_inf, mem_pi_piecewise, mem_pi_piecewise, Finset.forall_mem_insert, mem_comap_selection_iff]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.pi fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.pi A :=
      fun x hx => (mem_pi_piecewise.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.rel_inf, ← rel_map_left, map_pi, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem rel_pi {J : Type} [Fintype J] (A B : J → M.toPP.Sub ι) :
    M.rel (Sub.pi A) (Sub.pi B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← rel_pi_piecewise, ← M.rel_inf, ← pi_inf]
  simp

theorem rel_rows (A B : M.toPP.Sub κ) : M.rel (A.rows ι) (B.rows ι) = Fintype.card ι * M.rel A B := by
  refine (rel_comap_equiv M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [rel_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_pow (ι : Type) [Fintype ι] (U V : M.toPP.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.toPP.Sub Unit, X.pow ι = (Sub.pi fun _ : ι => X).comap (sel R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [mem_pow, mem_comap_selection_iff, mem_pi]; rfl
  rw [pow, pow, rel_comap_equiv, rel_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_oplus_bot (A : M.toPP.Sub ι) (B : M.toPP.Sub κ) : M.rel (A.oplus B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.oplus B).map (sel R Sum.inl) = A := Sub.ext fun y => mem_map_selection_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.toPP.Sub ι).oplus B).map (sel R Sum.inr) = B := Sub.ext fun y => mem_map_selection_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.toPP.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.oplus B) ((⊥ : M.toPP.Sub ι).oplus B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, rel_map_left]
    refine rel_congr M ?_
    simp only [oplus_eq]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.toPP.Sub ι).oplus B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, rel_map_left]
    refine rel_congr M ?_
    rw [← oplus_bot, oplus_inf]
    simp only [oplus_eq, inf_idem, comap_inf, inf_assoc]
  rw [M.rel_add bot_le (oplus_mono bot_le le_rfl), h₁, h₂]

theorem rel_graph {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toPP.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.toPP.Sub ι}
    {A' B : M.toPP.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.comap (sel R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) mem_comap_selection_iff
  have left : G.map (sel R Sum.inl) = A := Sub.ext fun y => mem_map_selection_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (sel R Sum.inr) = A' := Sub.ext fun y => by
    rw [mem_map_selection_iff, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, rel_map_left, rel_map_left]
  refine rel_congr M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine mem_comap_selection_iff.trans (Iff.trans ?_ mem_comap_selection_iff.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem rel_mapMat_left (t : Matrix κ ι M.toPP.defEnd) (A : M.toPP.Sub ι) (B : M.toPP.Sub κ) :
    M.rel (A.mapMat t) B = M.rel A (B.comapMat t) := by
  obtain ⟨Γ, hΓ, mem⟩ := graph_mem t
  exact rel_graph M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem rel_mapEnd_left (f : M.toPP.defEnd) (A B : M.toPP.Sub ι) :
    M.rel (A.mapEnd f) B = M.rel A (B.comapEnd f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := graph_mem (Matrix.diagonal fun _ : ι => f)
  have diag : actEnd (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [actEnd_apply, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact rel_graph M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end AbcFoundations.RelLength
