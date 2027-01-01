import Integration.Model

/-! Corollary 4.5. Definitions are evaluated in W. Their finite parameter
tuples may include arbitrary members of D, including an entire countable
sequence of ordinals as one set of W. -/
namespace UniversalDet.Unified
noncomputable section
open ZFSet Forcing Iteration
variable {Ω : Cardinal.{0}} {D K W B A : Z}

/-- Adapt Forcing.capture to a tuple of ground sets. The homogeneity
argument only needs the ground membership of the tuple's entries. -/
theorem captureFrom (m : ModelsZF W) (sub : D ⊆ W) (cuts : Reflecting D W)
    (hb : B ∈ D) (ha : A ⊆ B) (hA : A ∈ W) {n : ℕ}
    (φ : Form (Option (Fin n))) (v : Fin n → Z) (vd : InModel D v)
    (eq : ∀ x ∈ W, Holds W φ (bindVar x v) ↔ x = A) : A ∈ D := by
  have hv : InModel W v := fun i => sub (vd i)
  obtain ⟨b,P,R,t,G,V,bd,base,ht,hom,gen,ext,vz,hu,e⟩ :=
    cuts _ (m.pair _ (sub hb) _ (tuple_mem m hv))
  have tr := rankIn_trans vz.trans b
  have bx := tr _ hu (show B ∈ ({B,ZFSet.range v} : Z) from mem_pair.mpr (.inl rfl))
  have vx := tr _ hu (show ZFSet.range v ∈ ({B,ZFSet.range v} : Z) from mem_pair.mpr (.inr rfl))
  have vr : InModel (rankIn V b) v :=
    fun i => tr _ vx (mem_range.mpr ⟨i,rfl⟩)
  have inc := ground_in base.model ext (ht.member gen) (base.point ht.1)
  apply ground_capture base ht hom gen ext hb ha (onRank (memberOf φ)) _
    (vd.cons bd)
  intro x hx
  have xr := tr _ bx hx
  exact (memberOf_iff φ v hA eq).symm.trans
    ((Limit.cut_holds e (memberOf φ) _ (vr.cons xr)).symm.trans
      (onRank_iff vz (inc bd) (inc (base.model.trans _ hb hx)) _ _ (fun i => inc (vd i))).symm)

/-- The full ground-parameter form on a possibly nonordinal alphabet. -/
def ParameterGames (D W : Z) : Prop :=
  ∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff W X A →
    ∀ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z), InModel D v →
      (∀ x ∈ W, Holds W φ (bindVar x v) ↔ x = A) → A ∈ D ∧ WinnerIn W X A

theorem parameterGames (r : Integration.Joint Ω D K W) : ParameterGames D W := by
  intro X hx ne A ha n φ v vd eq
  have w := r.construction.witness
  have cuts : Reflecting D W := by
    obtain ⟨U,G,P,R,_,u,c,rfl⟩ := w.presentation
    exact u.reflect c
  have h : A ∈ D := by
    refine captureFrom r.zfc.1 w.sub cuts (r.zf.power _ (r.zf.product r.zf.omega_mem hx))
      ?_ ha.1 φ v vd eq
    intro p hp
    obtain ⟨x,rfl⟩ := ha.2 _ hp
    exact mem_inter.mpr ⟨mem_powerset.mpr (play_isFunc x).1,
      r.plays X hx x (r.zfc.1.trans _ ha.1 hp)⟩
  exact ⟨h,r.groundGames _ hx ne _ ⟨h,ha.2⟩⟩

/-- Bound the entries by the rank of the graph before invoking old plays. -/
theorem lists (r : Integration.Joint Ω D K W) (s : ℕ → Z) (hs : seqZ s ∈ W)
    (entries : ∀ n, s n ∈ D) : seqZ s ∈ D := by
  have bound := r.zf.rank_mem (r.inner.ordinals _ (r.zfc.1.rankOrdinal hs))
  have all (n : ℕ) : s n ∈ rankIn D (seqZ s).rank := by
    have h := rank_lt_of_mem (show s n ∈ ({natZ n,s n} : Z) from mem_pair.mpr (.inr rfl))
    have k := rank_lt_of_mem (show ({natZ n,s n} : Z) ∈ pair (natZ n) (s n) by simp [pair])
    exact rankIn_iff.mpr ⟨entries n,(h.trans k).trans
      (rank_lt_of_mem ((seqZ_apply s n (s n)).mpr rfl))⟩
  exact r.plays _ bound (fun n => ⟨s n,all n⟩) hs

/-- List closure, transfer for the very same player, and games defined
using ordinal parameters together with a countable sequence of ordinals. -/
def SequenceGames (D W : Z) : Prop :=
  (∀ s : ℕ → Z, seqZ s ∈ W → (∀ n, s n ∈ D) → seqZ s ∈ D) ∧
  (∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff D X A →
    ∀ b, Weak.Can D X A b → Companion.Wins W X A b) ∧
  ∀ lam : Ord, lam.toZFSet ∈ W → 0 < lam → ∀ A, IsPayoff W lam.toZFSet A →
    ∀ s : ℕ → Z, seqZ s ∈ W → (∀ j, s j ∈ W ∧ (s j).IsOrdinal) →
    ∀ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z), InModel W v →
      (∀ i, (v i).IsOrdinal ∨ v i = seqZ s) →
      (∀ x ∈ W, Holds W φ (bindVar x v) ↔ x = A) → A ∈ D ∧ WinnerIn W lam.toZFSet A

theorem sequenceGames (r : Integration.Joint Ω D K W) : SequenceGames D W := by
  refine ⟨lists r, fun _ hx _ _ _ _ h => h.wins r.zfc r.inner.sub r.plays hx, ?_⟩
  intro a ha pos A pay s hs ord n φ v hv allowed eq
  have old {x : Z} (h : x ∈ W) (o : x.IsOrdinal) : x ∈ D := by
    have e := o.toZFSet_rank_eq
    exact e ▸ r.inner.ordinals _ (e.symm ▸ h)
  have sd := lists r s hs (fun j => old (ord j).1 (ord j).2)
  refine parameterGames r _ (r.inner.ordinals _ ha)
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr pos⟩ _ pay n φ v ?_ eq
  intro i
  rcases allowed i with o|e
  · exact old (hv i) o
  · rw [e]
    exact sd

end
end UniversalDet.Unified
