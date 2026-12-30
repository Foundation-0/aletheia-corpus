module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength.Calculus
public import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace AbcFoundations.RelLength
universe u
open PP PP.Sub

section Len
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_top_bot : M.rel (⊤ : M.toPP.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toPP.Sub Unit) ⊥ := by
  rw [← rel_pow, pow_top, pow_bot]

theorem rel_top_ne_top : M.rel (⊤ : M.toPP.Sub ι) ⊥ ≠ ∞ := by
  rw [rel_top_bot]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_ne_top (A B : M.toPP.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_ne_top (rel_mono _ le_top bot_le)

theorem iSup_rel_ne_top (A B : ℕ → M.toPP.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_ne_top (iSup_le fun _ => rel_mono _ le_top bot_le)

abbrev len (A : M.toPP.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem len_eq_add (A B : M.toPP.Sub ι) : len A = (M.rel A B).toReal + len (A ⊓ B) := by
  rw [len, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.rel_inf,
    ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)]

theorem len_eq_add_of_le {A B : M.toPP.Sub ι} (h : B ≤ A) : len A = (M.rel A B).toReal + len B := by
  rw [len_eq_add A B, inf_eq_right.2 h]

theorem len_modular (A B : M.toPP.Sub ι) : len (A ⊔ B) + len (A ⊓ B) = len A + len B := by
  rw [len_eq_add_of_le (le_sup_right : B ≤ A ⊔ B), rel_sup_left, len_eq_add A B, add_right_comm]

theorem len_strictMono : StrictMono (len : M.toPP.Sub ι → ℝ) := fun A B h => by
  rw [len_eq_add_of_le h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (rel_ne_top _ _)

theorem len_up (A : ℕ → M.toPP.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => len (A n)) atTop (𝓝 (len B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (iSup_rel_ne_top _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (len B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (len_eq_add_of_le (M.strict (hB n)))

theorem len_down (A : ℕ → M.toPP.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => len (A n)) atTop (𝓝 (len B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (iSup_rel_ne_top _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (len B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (len_eq_add_of_le (M.strict (hB n))).symm

@[reducible] def valLat : ValLat (M.toPP.Sub ι) where
  val := len
  modular := len_modular
  strict := len_strictMono
  up A h _ := len_up A h
  down A h _ := len_down A h

theorem exists_isLUB (s : Set (M.toPP.Sub ι)) : ∃ B, IsLUB s B :=
  letI := valLat (M := M) (ι := ι)
  ValLat.exists_isLUB_of_bounded s

theorem exists_isGLB (s : Set (M.toPP.Sub ι)) : ∃ B, IsGLB s B :=
  letI := valLat (M := M) (ι := ι)
  ValLat.exists_isGLB_of_bounded s

theorem len_eq_image_add_ker {A K : M.toPP.Sub ι} {A' : M.toPP.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    len A = len A' + len (A ⊓ K) := by rw [len_eq_add A K, ← h]
end Len

theorem iSup_col {R : Type} [CommRing R] {M : PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.col (fun k => t k i) (U i)).1 =
      ((Sub.pi U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := mem_col.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, mem_pi.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [act_apply, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : act M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [act_apply, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (mem_col.2 ⟨_, mem_pi.1 hx i, rfl⟩)

section Joins
variable {L L' : Type*} [RkLat L] [RkLat L'] (f : BoundedLatticeHom L L') (hv : ∀ a, val (f a) = val a)
include hv

theorem map_iSup_of_val {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (ValLat.eq_of_le_of_val_le (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := RkLat.exists_finset_sup (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← hv (s.sup _), map_finset_sup] at hs
  rw [hv]
  exact hs.le.trans (add_le_add (ValLat.val_mono (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem map_iInf_of_val {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine ValLat.eq_of_le_of_val_le (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := RkLat.exists_finset_inf (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← hv (s.inf _), map_finset_inf] at hs
  rw [hv]
  exact (ValLat.val_mono (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end Joins

end AbcFoundations.RelLength
