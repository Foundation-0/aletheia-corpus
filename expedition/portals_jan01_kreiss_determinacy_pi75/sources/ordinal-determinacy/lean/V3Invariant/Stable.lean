import V3Invariant.Assembly
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

theorem Stage.stable (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A)
    (k : SupercompactIn M κ) (h : Stage M A κ X) (b : Forcing.Base M P R)
    (s : SmallAt M P R κ) (g : Generic M P R G) (i : Interprets M A (extension M G) B) :
    Stage (extension M G) B κ X := by
  obtain ⟨T,U,t,p,_⟩ := d.collapse_pair a k b
  have one {L E : Z} (g : Generic M P R L) (e : Interprets M A (extension M L) E) :
      ProjectFact build_code (extension M L) Two T Λ X ↔ Stage (extension M L) E κ X := by
    let v : Geology.Ground M (extension M L) := ⟨d.m,_,_,_,b,g,rfl⟩
    have r := d.up v
    obtain rfl : E = projection (extension M L) Two T := e.unique v ⟨_,_,t,p _ g,rfl⟩
    exact project_fact build_code r (r.inner.ordinals _ (v.sub k.2.1.1) (isOrdinal_toZFSet _))
      (d.captured a v e)
  apply (one g i).mp
  apply generic_transfer b g (project_fact_code build_code 0 1 2 3) (![Two,T,Λ,X] : Fin 4 → Z)
    (by intro z; fin_cases z; exact natZ_mem d.m.1 _; exact t.pos.1; exact k.2.1.1;
        exact Berkeley.sub _ h.1)
  intro z hz
  obtain ⟨H,f,_⟩ := d.common k
  obtain ⟨L,_,g',u,k',f'⟩ := absorb d.m d.cnt d.u k b s f hz
  let v : Geology.Ground M (extension M L) := ⟨d.m,_,_,_,b,g',rfl⟩
  let y := collapse_ground d.m k.2.1.1 f
  let r := d.up v
  let l := collapse_ground r.m k'.2.1.1 f'
  obtain ⟨E,⟨e,a'⟩,_⟩ := d.parameter a v
  obtain ⟨C,c⟩ := d.interpret a y
  have c' := (d.compose a v l e).mp c
  have w' := ta d.m d.cnt d.u w v
  obtain ⟨Y,b',_⟩ := r.stage w' a' k'
  have eq := (h.collapse d w a k f c).trans (b'.collapse r w' a' k' f' c').symm
  exact ⟨L,g',u,(one g' e).mpr (eq.symm ▸ b')⟩

theorem collapse_small (d : Situation M) (l : SupercompactIn M δ)
    (k : SupercompactIn M κ) (o : δ < κ) :
    SmallAt M (levy δ) (reverse (levy δ)) κ := by
  have u := (levy_rank (l.2.1.limit d.m.1 l.1.le) l.1).trans_lt o
  have lim := k.2.1.limit d.m.1 k.1.le
  refine ⟨max_lt u ((rank_mono ?_).trans_lt (rank_prod_lt lim u u)),
    (rank_mono (show openSets M (levy δ) (reverse (levy δ)) ⊆ (levy δ).powerset from
      fun _ e=>(mem_inter.mp (mem_sep.mp e).1).1)).trans_lt ?_⟩
  · exact fun _ e=>(mem_sep.mp e).1
  rw [rank_powerset]
  exact lim.succ_lt u


theorem Stage.chain (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A)
    (l : SupercompactIn M δ) (k : SupercompactIn M κ) (o : δ < κ)
    (h : Stage M A δ X) (h' : Stage M A κ Y) : Elem X Y id := by
  obtain ⟨V,f,t,_⟩ := d.common l
  have v := collapse_ground d.m l.2.1.1 f
  obtain ⟨B,⟨i,c⟩,_⟩ := d.parameter a v
  rw [h.collapse d w a l f i]
  have u : ∃ G, Generic M (levy δ) (reverse (levy δ)) G ∧ V = extension M G := by
    obtain ⟨L,g,_,ev⟩ := f.2
    exact ⟨_,reverse_generic (fun _=>levy_mem) g,
      Small.extension_eq (raw_valuation ev d.m.1.trans).universe_eq⟩
  obtain ⟨G,g,rfl⟩ := u
  have b := levy_order d.m.1 l.2.1.1
  have s := collapse_small d l k o
  exact (h'.stable d w a k b s g i).elementary (d.up v) (ta d.m d.cnt d.u w v)
    c t (supercompact_preserved b g d.u k s.1)

theorem Stage.zfc (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A)
    (k : SupercompactIn M κ) (h : Stage M A κ X) : ModelsZFC X := by
  obtain ⟨V,f,t,_⟩ := d.common k
  have v := collapse_ground d.m k.2.1.1 f
  obtain ⟨B,⟨i,c⟩,_⟩ := d.parameter a v
  rw [h.collapse d w a k f i]
  exact (d.up v).cut_zfc (ta d.m d.cnt d.u w v) c t

theorem Stage.initial (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A)
    (k : SupercompactIn M κ) (h : Stage M A κ X)
    (e : Elem X Y id) (t : Y.IsTransitive) : X = rankIn Y κ := by
  have z := h.zfc d w a k
  obtain ⟨V,f,_,_⟩ := d.common k
  have v := collapse_ground d.m k.2.1.1 f
  obtain ⟨B,i⟩ := d.interpret a v
  rw [h.collapse d w a k f i] at e z ⊢
  exact cut_eq e z.1 t (k.2.1.limit d.m.1 k.1.le)
    (fun _ u=>(d.up v).ord (v.zfc.1.trans _ (v.sub k.2.1.1)
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr u)) (isOrdinal_toZFSet _))

theorem Stage.ordinal (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A)
    (k : SupercompactIn M κ) (h : Stage M A κ X) (o : δ < κ) : Δ ∈ X := by
  obtain ⟨V,f,_,_⟩ := d.common k
  have v := collapse_ground d.m k.2.1.1 f
  obtain ⟨B,i⟩ := d.interpret a v
  rw [h.collapse d w a k f i]
  exact rankIn_iff.mpr ⟨(d.up v).ord (v.zfc.1.trans _ (v.sub k.2.1.1)
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr o)) (isOrdinal_toZFSet _),
      (Ordinal.rank_toZFSet _).trans_lt o⟩

end
end V3Invariant
