import Foundations.TowerRows

/-! A deciding condition can be required to cover the support of the
value it decides. Bound such conditions for a whole named sequence. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Limit.OrderTest Persist
variable {P n o t : Z}

def InTable (M T q i x : Z) := ∃ z ∈ M, z = pair i x ∧ pair q z ∈ T

def CoversCode (M q x : Z) :=
  ∃ U ∈ M, ∃ A ∈ M, q = pair U A ∧ ∃ X ∈ M, ∃ F ∈ M, x = pair X F ∧ ∀ z ∈ X, z ∈ U

def Wide (M T q i x : Z) := InTable M T q i x ∧ CoversCode M q x

theorem wide_code (t q i x : ι) :
    Expressible (fun W v => Wide W (v t) (v q) (v i) (v x)) := by
  unfold Wide InTable CoversCode
  firstOrder

def schedule (M P S T : Z) := filterPairs (prod omegaZ P) fun i q =>
  ∃ x ∈ S, Wide M T q i x

theorem schedule_mem (m : ModelsZF M) (hp : P ∈ M) (hs : S ∈ M) (ht : T ∈ M) :
    schedule M P S T ∈ M := by
  have v : InModel M ![S,T] := by intro i; fin_cases i; exact hs; exact ht
  let j := fun i : Fin 2 => some (some (some i))
  apply table_mem m (m.product m.omega_mem hp) _ v _
    (fun W u => ∃ x ∈ u (j 0), Wide W (u (j 1)) (u none) (u (some none)) x)
  · apply Expressible.bounded
    exact wide_code _ _ _ _
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem Run.wide (u : Run M κ g) (cnt : (M : Set Z).Countable) (hb : B ∈ M) (hn : n ∈ M)
    (t : Record M κ n (roster M κ B) T) (hi : i ∈ omegaZ) (hx : x ∈ roster M κ B)
    (e : pair i x ∈ val g n) : ∃ q ∈ g, Wide M T q i x := by
  have m := u.model.1
  have hs := roster_mem m u.card hb
  obtain ⟨f,rfl,_⟩ := roster_rep m hx
  obtain ⟨r,hr,d⟩ := u.record cnt hn hs t hi hx e
  have l := u.full f.small
  obtain ⟨q,hq,k,w⟩ := u.gen.directed _ hr _ l
  obtain ⟨X,hx,A,rfl,p⟩ := unpack m (u.gen.cond _ hq)
  have s := ((below m (u.gen.cond _ hq) (u.gen.cond _ l)).mp w).1
  exact ⟨_,hq,⟨_,m.ordered (m.trans _ m.omega_mem hi) (f.code_mem m),rfl,d _ (u.gen.cond _ hq) k⟩,
    _,low hx,_,p.member,rfl,_,low f.small,_,f.member,rfl,fun _ r => s r⟩

theorem Run.scheduled (u : Run M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (hb : B ∈ M) (hn : n ∈ M) (ht : T ∈ M)
    (t : Record M κ n (roster M κ B) T) (h : IsFunc omegaZ (roster M κ B) (val g n)) :
    ∃ X ∈ rankIn M κ, X.IsTransitive ∧ ∀ i ∈ omegaZ, ∃ q ∈ X, q ∈ g ∧
      ∃ x ∈ roster M κ B, Wide M T q i x := by
  have m := u.model.1
  have hf := schedule_mem m u.forcing.order.conditions (roster_mem m u.card hb) ht
  obtain ⟨X,hx,l,k⟩ := u.bounded_hits unb hf (by
    intro i hi
    obtain ⟨x,e,_⟩ := h.2 _ hi
    have hx := (pair_mem_prod.mp (h.1 e)).2
    obtain ⟨q,hq,r⟩ := u.wide cnt hb hn t hi hx e
    exact ⟨_,hq,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,u.gen.cond _ hq⟩,_,hx,r⟩⟩)
  refine ⟨_,hx,l,?_⟩
  intro i hi
  obtain ⟨q,r,d,e⟩ := k _ hi
  exact ⟨_,r,d,(pair_filterPairs.mp e).2⟩

theorem Wide.sub {f : Rep M κ} (r : Wide M T q i f.code) (k : q ∈ X) (v : X.IsTransitive) :
    f.X ⊆ X := by
  obtain ⟨U,_,A,_,rfl,_,_,_,_,e,s⟩ := r.2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact fun _ h => v _ (fst_in v k) (s _ h)

theorem Run.wide_entry (u : Run M κ g) (hn : n ∈ M) (hs : S ∈ M)
    (t : Record M κ n S T) (hi : i ∈ omegaZ) (hq : q ∈ g)
    (hx : x ∈ S) (e : Wide M T q i x) : pair i x ∈ val g n := by
  obtain ⟨_,_,rfl,w⟩ := e.1
  exact TruthTable.sound u.forcing (top u.model.1 u.card) hn
    (u.model.1.product u.model.1.omega_mem hs) t u.gen hq (pair_mem_prod.mpr ⟨hi,hx⟩) w

end
end UniversalDet.Foundations.Tower
