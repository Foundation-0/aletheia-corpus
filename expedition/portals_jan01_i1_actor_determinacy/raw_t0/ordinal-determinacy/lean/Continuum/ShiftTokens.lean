import Continuum.ShiftStage
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationLetters. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code
local notation "Ord" => UniversalDet.Ord

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j : Ord} {g : Set P}

namespace Staged
variable (d : Staged a S H) (e : Levels C S)

open UniversalDet.Iteration.Frame.Staged (term letters term_code)

include d

theorem letters_mem : letters a H ∈ M := by
  have m := d.ctx.model
  have e : Expressible (fun W (v : Option (Option (Option (Fin 1))) → Z) =>
      term W (v (some (some (some 0)))) (v (some none)) (v none)) := term_code _ _ _
  obtain ⟨φ,hφ⟩ := e
  have bound := m.product a.height a.terms
  let v := ![H]
  have hv : InModel M v := by
    intro k
    fin_cases k
    exact d.table.mem
  apply m.filter bound _ v hv φ
  intro k hk u hu z hz
  apply hφ M m.trans _ (bindVar u (bindVar k (bindVar z v)))
  rintro (_|_|_|l)
  · exact hu
  · exact hk
  · exact m.trans _ bound hz
  · exact hv l

theorem letters_iff (hi : i < T.endPt) (x y : Z) :
    pair i.toZFSet (pair x y) ∈ letters a H ↔ (x,y) ∈ T.tokens i := by
  rw [letters,pair_filterPairs,term,Stages.over_iff d.ctx d.table hi]
  constructor
  · rintro ⟨_,u,_,v,hv,k,b,hb,c,hc,l⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    exact (d.token _ hi _ _).mpr ⟨mem_prod.mpr ⟨b,hb,c,hc,l⟩,hv⟩
  · intro h
    have w := d.bound _ hi _ _ h
    obtain ⟨hx,hy⟩ := (d.token _ hi _ _).mp h
    exact ⟨pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,w⟩,x,
      fst_in d.ctx.model.trans (d.ctx.model.trans _ a.terms w),y,hy,rfl,mem_prod.mp hx⟩

def tokens (e : Levels C S) : Tokens a (d.tower e) where
  table := letters a H
  ground := d.letters_mem
  term _ hi := d.letters_iff hi
  bound := d.bound
  realizes := by
    intro i hi g hg x y h
    have hy := ((d.token _ hi _ _).mp h).2
    have eq := d.values i hi _ (d.outer_gen hg) y hy
    rw [d.outer_eq hg] at eq
    exact eq
  covers := by
    intro i hi g hg x y h
    have G := d.outer_gen hg
    have eq := d.allowed i hi _ G
    rw [d.outer_eq hg] at eq
    rw [eq] at h
    obtain ⟨hx,hy⟩ := pair_mem_prod.mp (Label.bounded h)
    have c := d.ctx.ctx _ hi
    obtain ⟨z,hz,v⟩ := (d.reservoir i hi).covers c.base (d.top i hi)
      (d.project hi G) c.high (d.ctx.terms i hi) hy
    have valEq := d.values i hi _ G _ hz
    rw [d.outer_eq hg] at valEq
    exact ⟨z,(d.token i hi _ _).mpr ⟨hx,hz⟩,valEq.trans v⟩

theorem size (e : Levels C S) : AtLeastThree (d.tower e) := by
  intro i hi g hg
  have l := e.level _ hi _ (d.project hi (d.outer_gen hg))
  change (2 : Ord) < (S i).γ
  simpa using (Ordinal.natCast_lt_omega0 2).trans l.infinite


end Staged

end
end CanonicalContinuum.Flat.Shift
