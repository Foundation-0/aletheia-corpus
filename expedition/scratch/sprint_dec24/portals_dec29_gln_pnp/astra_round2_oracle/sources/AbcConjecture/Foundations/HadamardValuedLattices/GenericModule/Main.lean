module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiniteLengthLattices
public import AbcConjecture.Foundations.HadamardValuedLattices.GenericModule.RankInequality
public import AbcConjecture.Foundations.HadamardValuedLattices.GenericModule.PresentedSubmodules
public import AbcConjecture.Foundations.HadamardValuedLattices.GenericModule.RankNullity

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace AbcFoundations.GenericModule

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : TopRank R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def Pres.len (w : Pres R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem Pres.len_mono {w w' : Pres R T ι} (h : w.val (taggedSubmodule R) ≤ w'.val (taggedSubmodule R)) : w.len r ≤ w'.len r := by
  obtain ⟨y, hy⟩ := exists_generic w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := mem_sol.1 (h (mem_sol.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (act_zero y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.submod hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def sys : PP.{0} R :=
  PP.of (Gen R T) (fun ι => Set.range (Pres.val (taggedSubmodule R) : Pres R T ι → _)) (isDefinableSystem_presented taggedSubmodule_top)

def len (A : (sys R T).Sub ι) : ℝ := A.2.choose.len r

theorem len_eq (A : (sys R T).Sub ι) (w : Pres R T ι) (h : w.val (taggedSubmodule R) = A.1) : len r A = w.len r :=
  le_antisymm (Pres.len_mono r (A.2.choose_spec.trans h.symm).le) (Pres.len_mono r (A.2.choose_spec.trans h.symm).ge)

theorem exact_len : Exact (M := sys R T) (len r) where
  mono {_ _ A B} h := Pres.len_mono r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  rank_nullity t A := by
    obtain ⟨w, hw⟩ := A.2
    have hker : Pres.val (taggedSubmodule R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ PP.Sub.comap t ⊥).1 := by
      rw [PP.Sub.coe_inf, PP.Sub.coe_comap, PP.Sub.coe_bot, ← hw]
      exact (sol_inf_ker w.a w.k w.p t).symm
    have him : Pres.val (taggedSubmodule R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [PP.Sub.coe_map, ← hw]
      exact (sol_map w.a w.k w.p t).symm
    rw [len_eq r A w hw, len_eq r _ _ hker, len_eq r _ _ him]
    simp only [Pres.len, r.fromRows_mul_eq]
    ring

variable (R) in
def tag (t : T) : (sys R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mem_tag {t : T} {x : Unit → Gen R T} : x ∈ (tag R t).1 ↔ x () ∈ taggedSubmodule R t := by
  refine mem_sol.trans ⟨?_, fun h => ⟨x, fun _ => h, act_zero _, act_one _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [act_one]
  exact hy ()

theorem tag_mono : Monotone (tag R : T → _) := fun _ _ h _ hx => mem_tag.2 (taggedSubmodule_mono h (mem_tag.1 hx))

theorem tag_top : tag R (⊤ : T) = ⊤ := top_unique fun _ _ => mem_tag.2 (taggedSubmodule_top (R := R) (T := T) ▸ trivial)

theorem len_cols (a : ι → T) (t : Matrix κ ι R) :
    len r (Finset.univ.sup fun i => PP.Sub.col (fun k => t k i) (tag R (a i))) = r.N a t := by
  rw [len_eq r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [Pres.len, r.fromRows_zero, r.zero, sub_zero]
  · rw [PP.Sub.coe_finsetSup, Finset.sup_univ_eq_iSup]
    refine (sol_cols a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [PP.Sub.mem_col, mem_tag, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem length_iSup_eq_rel_sup {M : FiniteLengthSystem.{0} R} (A : ι → M.Sub κ) :
    FiniteLengthSystem.lg (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem TopRank.exists_len : ∃ (M : FiniteLengthSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      FiniteLengthSystem.lg (M := M) (⨆ i, PP.Sub.col (fun k => t k i) (U (a i))) = r.N a t := by
  have h := exact_len r
  obtain ⟨N, φ, hφ⟩ := (PreLen.of (sys R T) _ h.isPreLen).exists_completion
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (sys R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (len r A) := by
    intro ι _ A
    rw [← φ.app_bot, hφ]
    simp only [inf_bot_eq, h.bot, sub_zero]
  have hfin : N.rel (⊤ : N.toPP.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_top, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (tag R t), fun _ _ e => φ.mono (tag_mono e), ?_, fun a t => ?_⟩
  · simp only [tag_top, φ.app_top]
  · rw [length_iSup_eq_rel_sup, ← len_cols, ← ENNReal.toReal_ofReal (r := len r _) (h.bot.ge.trans (h.mono bot_le)), ← hlen,
      φ.app_finsetSup]
    simp only [φ.app_col]

end AbcFoundations.GenericModule
