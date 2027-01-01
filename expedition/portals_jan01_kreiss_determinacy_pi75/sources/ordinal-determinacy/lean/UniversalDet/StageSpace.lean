import UniversalDet.StageRows

/-! A single ground set bounds all triples, including at inverse
limits. No choice of rank bounds is needed for the earlier rows. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing
variable {M H I p q L x y P w : Z} {S : Series} {i b : Ord} {α : Type}

def universeAt (M H : Z) := rankIn M H.rank
def entries (M H : Z) :=
  Row.space (universeAt M H) (universeAt M H) (universeAt M H) (universeAt M H)

def terms (M H : Z) := prod (prod (universeAt M H) (universeAt M H)) (universeAt M H)

theorem univ_mem (m : ModelsZF M) (t : Table M S i H) : universeAt M H ∈ M :=
  m.rank_mem (m.rankOrdinal t.mem)

theorem terms_mem (m : ModelsZF M) (t : Table M S i H) : terms M H ∈ M :=
  m.product (m.product (univ_mem m t) (univ_mem m t)) (univ_mem m t)

theorem entries_mem (m : ModelsZF M) (t : Table M S i H) : entries M H ∈ M :=
  m.product (univ_mem m t) (terms_mem m t)

theorem Table.bounds (t : Table M S i H) (m : ModelsZF M) (hb : b < i) :
    (S b).P ∈ universeAt M H ∧ (S b).γ.toZFSet ∈ universeAt M H ∧
      (S b).δ.toZFSet ∈ universeAt M H ∧ (S b).U ∈ universeAt M H := by
  have e := (t.val _ hb _).mpr rfl
  have a : pair b.toZFSet (S b).code ∈ universeAt M H :=
    rankIn_iff.mpr ⟨m.trans _ t.mem e,rank_lt_of_mem e⟩
  have tr := rankIn_trans m.trans H.rank
  have z := snd_in tr a
  have r := snd_in tr z
  have k := fst_in tr r
  exact ⟨fst_in tr (fst_in tr z),fst_in tr k,snd_in tr k,snd_in tr r⟩

theorem Table.token (t : Table M S i H) (m : ModelsZF M) (hb : b < i)
    (hx : x ∈ Row.slot (S b).γ (S b).δ) (hy : y ∈ (S b).U) : pair x y ∈ terms M H := by
  obtain ⟨_,a,d,u⟩ := t.bounds m hb
  have tr := rankIn_trans m.trans H.rank
  obtain ⟨j,hj,k,hk,rfl⟩ := mem_prod.mp hx
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨tr _ a hj,tr _ d hk⟩,tr _ u hy⟩

theorem Table.contains (t : Table M S i H) (m : ModelsZF M) (hb : b < i)
    (s : (S b).typed L) (e : w ∈ L) : w ∈ entries M H := by
  obtain ⟨a,ha,x,hx,y,hy,rfl⟩ := Row.Typed.parts s e
  exact pair_mem_prod.mpr ⟨rankIn_trans m.trans H.rank _ (t.bounds m hb).1 ha,t.token m hb hx hy⟩

theorem Condition.bound (r : Condition M S i p) (m : ModelsZF M) (t : Table M S i H) :
    p ⊆ prod i.toZFSet (entries M H) := by
  intro z hz
  obtain ⟨j,hj,w,rfl⟩ := r.tidy _ hz
  obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
  exact pair_mem_prod.mpr ⟨hj,t.contains m hb (r.rows b hb).1 (in_line.mpr hz)⟩

def carrier (M H I : Z) :=
  ((prod I (entries M H)).powerset ∩ M).sep (ConditionTest M H I)

def CarrierTest (M H I P : Z) := ∀ p ∈ M, p ∈ P ↔ ConditionTest M H I p

theorem carrier_code (h i p : α) :
    Expressible (fun W v => CarrierTest W (v h) (v i) (v p)) := by
  unfold CarrierTest
  apply Expressible.univ
  apply Expressible.iff
  · apply Expressible.member
  · apply condition_code

theorem carrier_mem (c : Background M S i) (t : Table M S i H) : carrier M H i.toZFSet ∈ M :=
  (condition_code (some 0) (some 1) none).sep c.model
    (c.model.power _ (c.model.product c.height (entries_mem c.model t)))
      ![H,i.toZFSet] (by intro j; fin_cases j; exact t.mem; exact c.height)

theorem in_carrier (c : Background M S i) (t : Table M S i H) :
    p ∈ carrier M H i.toZFSet ↔ Condition M S i p := by
  rw [carrier,mem_sep,mem_inter,mem_powerset]
  exact ⟨fun h => (condition_iff c t h.1.2).mp h.2,fun h =>
    ⟨⟨h.bound c.model t,h.mem⟩,(condition_iff c t h.mem).mpr h⟩⟩

theorem carrier_iff (c : Background M S i) (t : Table M S i H) (hp : P ∈ M) :
    CarrierTest M H i.toZFSet P ↔ ∀ p, p ∈ P ↔ Condition M S i p := by
  constructor
  · intro k p
    exact ⟨fun h => let u := c.model.trans _ hp h
                    (condition_iff c t u).mp ((k _ u).mp h),
      fun h => (k _ h.mem).mpr ((condition_iff c t h.mem).mpr h)⟩
  · exact fun k p h => (k p).trans (condition_iff c t h).symm

end
end UniversalDet.Stages
