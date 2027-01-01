import UniversalDet.SuccessorCapture

/-!
# A first-order membership rule for the next stage

Witnesses may use any checking condition q. The same extension must
realize q and the positive decision p, as expressed by a common
stronger condition r. There is no class parameter for a generic.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {D U G H P R A S t x : Z} {b : Ord} {s : Presentation}

def Asserts (s : Presentation) (φ : Limit.Rule) (D x : Z) :=
  ∃ p ∈ D, ∃ q ∈ D, ∃ r ∈ D, s.le D r p ∧ s.le D r q ∧ ∃ n ∈ D,
    Forcing.Trace Collects D q x n ∧ Holds D (s.code.uniform φ) (bindVar p (fun _ => n))

theorem code (s : Presentation) (φ : Limit.Rule) :
    Expressible (fun D (v : Fin 1 → Z) => Asserts s φ D (v 0)) := by
  unfold Asserts
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply Presentation.binary_code
  apply Expressible.conj
  · apply Presentation.binary_code
  apply Expressible.bound
  apply Expressible.conj
  · apply Forcing.trace_code Forcing.collects_code
  have h := pure_expr (s.code.uniform φ) (put (some (some (some none)))
    (fun _ => (none : Option (Option (Option (Option (Fin 1)))))))
  simp only [compose_put] at h
  exact h

def rule (s : Presentation) (L : Language) : Limit.Rule := (code s L.inside).choose

def next (s : Presentation) (L : Language) (D : Z) :=
  D.sep (fun x => Holds D (rule s L) (fun _ => x))

theorem mem_next (L : Language) (m : ModelsZF D) :
    x ∈ next s L D ↔ x ∈ D ∧ Asserts s L.inside D x := by
  rw [next,mem_sep]
  apply and_congr_right
  intro h
  exact (code s L.inside).choose_spec _ m.trans _ _ (fun _ => h)

/-- Structural cuts common to the two presentations over the same
ground. In particular the theorem does not use a transfer hypothesis
about canonical membership. -/
def JointCuts (s : Presentation) (D G H P R : Z) :=
  ∀ a : Ord, a.toZFSet ∈ D → ∃ b > a, ∃ A S t, CutOrder s D P R b A S t ∧
    Estimates D G A b ∧ Estimates D H A b

def unary (φ : Limit.Rule) : Form (Option (Fin 1)) :=
  Search.Code.rename (fun _ => none) φ

theorem checked_at_cut (u : Presented s U D G P R) (h : CutOrder s D P R b A S t)
    (e : Estimates D G A b) (φ : Limit.Rule) (hx : x ∈ D) (lt : x.rank < b) :
    top D A S t (onRank (unary φ)) (bindVar x (bindVar b.toZFSet (fun _ => x))) ↔
      Holds (extension D G) φ (fun _ => x) := by
  obtain ⟨_,eq,emb,_⟩ := u.result h e
  have base : Base D A S := ⟨u.union.model,h.base⟩
  have gen := u.prefix_generic h
  have into := base.ground gen
  have hv : InModel D (fun _ : Fin 1 => x) := fun _ => hx
  have xr := rankIn_iff.mpr ⟨u.sub hx,lt⟩
  have vx : InModel (rankIn (extension D G) b) (fun _ : Fin 1 => x) := fun _ => xr
  refine (top_iff base h.top h.hom gen (eval_extension _ _) _ _ ((hv.cons h.high).cons hx)).trans ?_
  refine (onRank_iff e.model (into h.high) (into hx) (unary φ)
    (fun _ => x) (fun _ => into hx)).trans ?_
  rw [eq,Limit.cut_holds emb _ _ (vx.cons xr)]
  exact Search.Code.sat_rename _ _ _ _ _

theorem agree (u : Presented s U D G P R) (v : Presented s U D H P R)
    (h : JointCuts s D G H P R) (φ : Limit.Rule) (hx : x ∈ D) :
    Holds (extension D G) φ (fun _ => x) ↔ Holds (extension D H) φ (fun _ => x) := by
  obtain ⟨_,lt,_,_,_,c,g,k⟩ := h _ (u.union.model.rankOrdinal hx)
  exact (checked_at_cut u c g φ hx lt).symm.trans (checked_at_cut v c k φ hx lt)

theorem asserts_of_holds (u : Presented s U D G P R) (φ : Limit.Rule) (hx : x ∈ D)
    (h : Holds (extension D G) φ (fun _ => x)) : Asserts s φ D x := by
  obtain ⟨q,hq⟩ := u.generic.nonempty
  have qd := u.union.small (u.generic.cond _ hq)
  have m := u.union.model
  have hn := check_mem m qd hx
  have hv : InModel D (fun _ : Fin 1 => check q x) := fun _ => hn
  have eq : val G ∘ (fun _ : Fin 1 => check q x) = (fun _ => x) :=
    funext fun _ => val_check hq x
  obtain ⟨p,hp,yes⟩ := (u.truth (eval_extension _ _) φ _ hv).mp (eq.symm ▸ h)
  obtain ⟨r,hr,l,k⟩ := u.generic.directed p hp q hq
  have pd := u.union.small (u.generic.cond _ hp)
  have rd := u.union.small (u.generic.cond _ hr)
  exact ⟨p,pd,q,qd,r,rd,(u.union.order _ rd _ pd).mpr l,(u.union.order _ rd _ qd).mpr k,
    _,hn,(check_iff m qd hx hn).mpr rfl,yes⟩

theorem holds_of_asserts (u : Presented s U D G P R)
    (count : (U : Set Z).Countable)
    (cuts : ∀ H, Generic U P R H → JointCuts s D G H P R)
    (φ : Limit.Rule) (hx : x ∈ D) (h : Asserts s φ D x) :
    Holds (extension D G) φ (fun _ => x) := by
  obtain ⟨p,pd,q,qd,r,rd,l,k,n,hn,tr,yes⟩ := h
  have rp := (u.union.order _ rd _ pd).mp l
  have rq := (u.union.order _ rd _ qd).mp k
  have hp := pair_mem_prod.mp (u.order.domain rp)
  have hq := pair_mem_prod.mp (u.order.domain rq)
  obtain ⟨H,gen,rh⟩ := Forcing.through count ⟨_,u.ground⟩ (C := fun a => a ∈ P)
    (le := relates R) (fun _ h => u.trans _ u.order.conditions h)
    u.order.refl (fun a b c _ _ _ => u.order.trans a b c) hp.1
  have v : Presented s U D H P R := { u with generic := gen }
  have ph := gen.upward _ rh _ hp.2 rp
  have qh := gen.upward _ rh _ hq.2 rq
  obtain rfl := (check_iff u.union.model qd hx hn).mp tr
  have hv : InModel D (fun _ : Fin 1 => check q x) := fun _ => hn
  have eq : val H ∘ (fun _ : Fin 1 => check q x) = (fun _ => x) :=
    funext fun _ => val_check qh x
  have h' := (v.truth (eval_extension _ _) φ _ hv).mpr ⟨p,ph,yes⟩
  rw [eq] at h'
  exact (agree u v (cuts H gen) φ hx).mpr h'

end
end UniversalDet.Successor
