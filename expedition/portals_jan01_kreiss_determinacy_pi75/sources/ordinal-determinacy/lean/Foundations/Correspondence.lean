import Foundations.Links

/-! Synchronized nodes have the same finite binary address. The table
of transported decisions is itself a ground set. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet
variable {M P Q F L U V T G p q : Z}

def sync (M P Q F L : Z) := paths M (states M P Q) (edges M P Q F L) (pair P Q)

def transfers (M P Q F L : Z) :=
  (prod Q P).sep fun e => ∃ q ∈ Q, ∃ p ∈ P, e = pair q p ∧
    ∃ u ∈ pool M P, ∃ v ∈ pool M Q, pair u v ∈ sync M P Q F L ∧ p ∈ u ∧ Imposes Q v q

def transport (M P Q F L G : Z) := readSubset Q (transfers M P Q F L) G
def Hits (G U : Z) := ∃ p ∈ G, p ∈ U

namespace Listing
variable (a : Listing M P F) (b : Listing M Q L)
include a b

theorem sync_mem : sync M P Q F L ∈ M :=
  paths_mem a.model (a.states_mem b) (a.edges_mem b)
    (pair_mem_prod.mpr ⟨a.root.pooled,b.root.pooled⟩)

theorem together_at (w : List Bool) : pair (node P F w) (node Q L w) ∈ sync M P Q F L := by
  induction w using List.reverseRecOn with
  | nil =>
    exact paths_start a.model (a.states_mem b) (pair_mem_prod.mpr ⟨a.root.pooled,b.root.pooled⟩)
  | append_singleton w bit ih =>
    apply paths_step a.model (a.states_mem b) ih
    · exact pair_mem_prod.mpr ⟨(a.atNode _).pooled,(b.atNode _).pooled⟩
    unfold node
    rw [walk_append,walk_append]
    exact a.advance b (a.atNode w) (b.atNode w) bit

theorem address (h : pair U V ∈ sync M P Q F L) :
    ∃ w, U = node P F w ∧ V = node Q L w := by
  have k : ∃ w, pair U V = pair (node P F w) (node Q L w) := by
    apply paths_induct (C := fun z => ∃ w, z = pair (node P F w) (node Q L w)) h
    · exact ⟨[],rfl⟩
    rintro _ _ y _ e ⟨w,rfl⟩
    obtain ⟨bit,rfl⟩ := a.decode b (a.atNode w) (b.atNode w) e
    refine ⟨w ++ [bit],?_⟩
    unfold node
    rw [walk_append,walk_append]
    rfl
  obtain ⟨w,e⟩ := k
  exact ⟨w,pair_inj.mp e⟩

theorem transfers_mem : transfers M P Q F L ∈ M := by
  have c : Expressible (fun _ (x : Option (Fin 5) → Z) =>
    ∃ q ∈ x (some 0), ∃ p ∈ x (some 1), x none = pair q p ∧
      ∃ u ∈ x (some 2), ∃ v ∈ x (some 3),
        pair u v ∈ x (some 4) ∧ p ∈ u ∧ Imposes (x (some 0)) v q) := by
    unfold Imposes conflict below
    firstOrder
  exact c.sep a.model (a.model.product b.carrier a.carrier)
    ![Q,P,pool M P,pool M Q,sync M P Q F L] (by
      intro i; fin_cases i
      · exact b.carrier
      · exact a.carrier
      · exact a.pool_mem
      · exact b.pool_mem
      · exact a.sync_mem b)

theorem transfers_iff :
    pair q p ∈ transfers M P Q F L ↔
      q ∈ Q ∧ ∃ w, p ∈ node P F w ∧ Imposes Q (node Q L w) q := by
  constructor
  · intro h
    obtain ⟨_,k,_,_,e,u,_,v,_,uv,i,j⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨w,rfl,rfl⟩ := a.address b uv
    exact ⟨k,w,i,j⟩
  rintro ⟨k,w,i,j⟩
  have hp := (a.atNode w).sub i
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨k,hp⟩,_,k,_,hp,rfl,
    _,(a.atNode w).pooled,_,(b.atNode w).pooled,a.together_at b w,i,j⟩

theorem pushed : q ∈ transport M P Q F L G ↔
    q ∈ Q ∧ ∃ w, Hits G (node P F w) ∧ Imposes Q (node Q L w) q := by
  rw [transport,readSubset,mem_sep]
  constructor
  · rintro ⟨k,p,hp,e⟩
    obtain ⟨_,w,i,j⟩ := (a.transfers_iff b).mp e
    exact ⟨k,w,⟨p,hp,i⟩,j⟩
  rintro ⟨k,w,⟨p,hp,i⟩,j⟩
  exact ⟨k,p,hp,(a.transfers_iff b).mpr ⟨k,w,i,j⟩⟩

theorem transport_mem (gen : RevGen M P G) : transport M P Q F L G ∈ Forcing.extension M G := by
  have d := revBase a.model a.carrier
  exact read_mem (d.zf gen) (d.ground gen b.carrier) (d.ground gen (a.transfers_mem b))
    (d.generic_mem gen)

end Listing
end
end UniversalDet.Foundations
