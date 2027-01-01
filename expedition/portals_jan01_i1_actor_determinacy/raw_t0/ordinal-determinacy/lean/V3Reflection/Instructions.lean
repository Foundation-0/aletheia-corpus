import V3Reflection.Oracle
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open UniversalDet.Stronger.Cone UniversalDet.Boundary UniversalDet.Boundary.Machine
open UniversalDet.Measure


theorem table_at (m : ModelsZF M) (a : i ∈ W₀) (b : j ∈ W₀) :
    pair (pair i j) k ∈ numTable M ↔ num M i j = k := by
  obtain ⟨i,rfl⟩ := omegaZ_cases a
  obtain ⟨j,rfl⟩ := omegaZ_cases b
  rw [num_eq m]
  constructor
  · intro h
    obtain ⟨_,l,_,p,_,q,_,_,r⟩ := mem_sep.mp h
    rename_i e
    obtain ⟨ee,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ee
    exact ((numPair_nat m i j).mp r).symm
  rintro rfl
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,natZ_in_omega _⟩,
    natZ_in_omega _⟩,_,natZ_in_omega _,_,natZ_in_omega _,_,natZ_in_omega _,rfl,
    (numPair_nat m i j).mpr rfl⟩

theorem table_same (m : ModelsZF M) (d : ModelsZF D) : numTable M = numTable D := by
  have s {M D : Z} (m : ModelsZF M) (d : ModelsZF D) : numTable M ⊆ numTable D := by
    intro z h
    obtain ⟨_,i,_,j,_,_,rfl,_⟩ := (mem_sep.mp h).2
    obtain ⟨i,rfl⟩ := omegaZ_cases i
    obtain ⟨j,rfl⟩ := omegaZ_cases j
    rw [table_at m (natZ_in_omega _) (natZ_in_omega _),num_eq m] at h
    rw [table_at d (natZ_in_omega _) (natZ_in_omega _),num_eq d]
    exact h
  exact ZFSet.ext fun _ => ⟨fun h => s m d h,fun h => s d m h⟩

theorem table_def (m : ModelsZF M) : OD M (numTable M) := by
  rw [table_same m (Parameters.hod_zf m)]
  exact HOD.od (Boundary.table_mem (Parameters.hod_zf m))

/-- The union of all values at a coordinate. It agrees with application
on graphs. Malformed histories have the same semantics as Machine.Trail. -/
def Entry (M H i v : Z) :=
  ∀ u ∈ M, u ∈ v ↔ ∃ b ∈ M, pair i b ∈ H ∧ u ∈ b

theorem entry (m : ModelsZF M) (a : H ∈ M) (b : v ∈ M) :
    Entry M H i v ↔ ev H i = v := by
  have r (u) : u ∈ ev H i ↔ ∃ z ∈ M, pair i z ∈ H ∧ u ∈ z := by
    rw [ev,mem_sUnion]
    constructor
    · rintro ⟨z,h,l⟩
      have k := (mem_sep.mp h).2
      exact ⟨_,snd_in m.trans (m.trans _ a k),k,l⟩
    rintro ⟨z,_,k,l⟩
    refine ⟨_,mem_sep.mpr ⟨?_,k⟩,l⟩
    exact mem_sUnion.mpr ⟨_,mem_sUnion.mpr ⟨_,k,mem_insert_iff.mpr
      (.inr (mem_singleton.mpr rfl))⟩,mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl))⟩
  constructor
  · intro h
    ext u
    rw [r]
    exact ⟨fun q => (h _ (by
      obtain ⟨_,i,_,j⟩ := q
      exact m.trans _ i j)).mpr q,fun q => (h _ (m.trans _ b q)).mp q⟩
  rintro rfl u _
  exact r u

def Triple (M T i j k : Z) := ∃ p ∈ M, p = pair i j ∧ pair p k ∈ T

theorem triple (m : ModelsZF M) (i' : i ∈ W₀) (j' : j ∈ W₀) :
    Triple M (numTable M) i j k ↔ num M i j = k := by
  rw [← table_at m i' j']
  exact ⟨by rintro ⟨_,_,rfl,h⟩; exact h,
    fun h => ⟨_,m.ordered (m.trans _ m.omega_mem i') (m.trans _ m.omega_mem j'),rfl,h⟩⟩

def Listed (M w o T F G a n b : Z) :=
  ∃ H ∈ M, (∃ c ∈ w, Entry M H o c ∧ pair a c ∈ F) ∧ Entry M H n b ∧
    ∀ i ∈ n, ∃ j ∈ w, ∃ v ∈ w, ∃ u ∈ w, ∃ p ∈ w, ∃ q ∈ w,
      (∀ t ∈ M, t ∈ j ↔ t = i ∨ t ∈ i) ∧ Entry M H i v ∧ Entry M H j u ∧
      Triple M T i v p ∧ Triple M T a p q ∧ pair q u ∈ G

theorem listed_iff (m : ModelsZF M) (a' : a ∈ W₀) (n' : k ∈ W₀)
    (b' : b ∈ W₀) : Listed M W₀ (natZ 0) (numTable M) F G a k b ↔
      Trail M F G a k b := by
  obtain ⟨n,rfl⟩ := omegaZ_cases n'
  have s (i : ℕ) {j : Z} (h : j ∈ W₀) :
      (∀ t ∈ M, t ∈ j ↔ t = natZ i ∨ t ∈ natZ i) ↔ natZ (i+1) = j := by
    rw [natZ_step]
    constructor
    · intro e
      ext t
      rw [mem_insert_iff]
      exact ⟨fun k => (e _ (by
        rcases k with rfl|k
        · exact natZ_mem m _
        exact m.trans _ (natZ_mem m _) k)).mpr k,
        fun k => (e _ (m.trans _ (m.trans _ m.omega_mem h) k)).mp k⟩
    rintro rfl t _
    exact mem_insert_iff
  constructor
  · rintro ⟨H,l,⟨c,w,z,q⟩,r,t⟩
    refine ⟨_,l,?_,(entry m l (m.trans _ m.omega_mem b')).mp r,?_⟩
    · rw [(entry m l (m.trans _ m.omega_mem w)).mp z]; exact q
    intro i h
    obtain ⟨i,k,rfl⟩ := natZ_cases h
    obtain ⟨j,u,v,c,b,d,p,e,q,f,g,w,y,z,r,t⟩ := t _ h
    obtain rfl := (s _ u).mp g
    obtain rfl := (entry m l (m.trans _ m.omega_mem c)).mp w
    obtain rfl := (entry m l (m.trans _ m.omega_mem d)).mp y
    obtain rfl := (triple m (natZ_in_omega _) c).mp z
    obtain rfl := (triple m a' e).mp r
    rw [← natZ_step]
    exact ⟨c,t⟩
  rintro ⟨H,l,q,r,t⟩
  have inω (i : ℕ) (hi : i ≤ n) : ev H (natZ i) ∈ W₀ := by
    rcases hi.eq_or_lt with rfl|k
    · exact r.symm ▸ b'
    exact (t _ (natZ_lt.mpr k)).1
  refine ⟨_,l,⟨_,inω _ (Nat.zero_le n),
    (entry m l (m.trans _ m.omega_mem (inω _ (Nat.zero_le n)))).mpr rfl,q⟩,
    (entry m l (m.trans _ m.omega_mem b')).mpr r,?_⟩
  intro i h
  obtain ⟨i,k,rfl⟩ := natZ_cases h
  have v := inω i k.le
  have u := inω (i+1) k
  have p := num_mem m (natZ_in_omega i) v
  exact ⟨_,natZ_in_omega _,_,v,_,u,_,p,_,num_mem m a' p,(s i (natZ_in_omega _)).mpr rfl,
    (entry m l (m.trans _ m.omega_mem v)).mpr rfl,
    (entry m l (m.trans _ m.omega_mem u)).mpr rfl,(triple m (natZ_in_omega _) v).mpr rfl,
    (triple m a' p).mpr rfl,by rw [natZ_step]; exact (t _ h).2⟩

def Row (M w T x t F G a b : Z) :=
  (t = natZ 0 ∧ b = natZ 0) ∨
  (t = natZ 1 ∧ (∀ v ∈ M, v ∈ b ↔ v = a ∨ v ∈ a)) ∨
  (t = natZ 2 ∧ ∃ c ∈ w, Triple M T b c a) ∨
  (t = natZ 3 ∧ ∃ c ∈ w, Triple M T c b a) ∨
  (t = natZ 4 ∧ ((a ∈ x ∧ b = natZ 1) ∨ (a ∉ x ∧ b = natZ 0))) ∨
  (t = natZ 5 ∧ ∃ i ∈ w, ∃ j ∈ w, pair a i ∈ F ∧ pair a j ∈ G ∧ Triple M T i j b) ∨
  (t = natZ 6 ∧ ∃ c ∈ w, pair a c ∈ G ∧ pair c b ∈ F) ∨
  (t = natZ 7 ∧ ∃ p ∈ w, ∃ q ∈ w, Triple M T p q a ∧
    ∃ o ∈ M, o = natZ 0 ∧ Listed M w o T F G p q b) ∨
  (t = natZ 8 ∧ ∃ o ∈ M, o = natZ 0 ∧ ∃ r ∈ w, Triple M T a b r ∧ pair r o ∈ F ∧
    ∀ j ∈ b, ∃ k ∈ w, ∃ s ∈ w, Triple M T a j s ∧ pair s k ∈ F ∧ ¬ k = o)

theorem row (m : ModelsZF M) (a' : a ∈ W₀) (b' : b ∈ W₀) :
    Row M W₀ (numTable M) x t F G a b ↔ Rule M x t F G a b := by
  have w : ∀ c ∈ W₀, c ∈ M := fun _ h => m.trans _ m.omega_mem h
  have next : (∀ v ∈ M, v ∈ b ↔ v = a ∨ v ∈ a) ↔ b = insert a a := by
    constructor
    · intro h
      ext v
      rw [mem_insert_iff]
      exact ⟨fun k => (h _ (m.trans _ (w _ b') k)).mp k,fun k => (h _ (by
        rcases k with rfl|l
        · exact w _ a'
        exact m.trans _ (w _ a') l)).mpr k⟩
    rintro rfl v _
    exact mem_insert_iff
  unfold Row Machine.Rule
  refine or_congr Iff.rfl (or_congr (and_congr Iff.rfl next) (or_congr (and_congr Iff.rfl ?_)
    (or_congr (and_congr Iff.rfl ?_) (or_congr Iff.rfl (or_congr (and_congr Iff.rfl ?_)
      (or_congr Iff.rfl (or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_))))))))
  · exact exists_congr fun _ => and_congr_right fun c => triple m b' c
  · exact exists_congr fun _ => and_congr_right fun c => triple m c b'
  · exact exists_congr fun _ => and_congr_right fun i => exists_congr fun _ =>
      and_congr_right fun j => and_congr Iff.rfl (and_congr Iff.rfl (triple m i j))
  · refine exists_congr fun _ => and_congr_right fun p => exists_congr fun _ =>
      and_congr_right fun q => and_congr (triple m p q) ?_
    exact ⟨by rintro ⟨_,_,rfl,h⟩; exact (listed_iff m p q b').mp h,
      fun h => ⟨_,natZ_mem m 0,rfl,(listed_iff m p q b').mpr h⟩⟩
  constructor
  · rintro ⟨_,_,rfl,r,_,z,g,h⟩
    obtain rfl := (triple m a' b').mp z
    refine ⟨g,?_⟩
    intro j i
    obtain ⟨_,k,_,_,p,q,l⟩ := h _ i
    obtain rfl := (triple m a' ((isOrdinal_toZFSet _).mem_trans i b')).mp p
    exact ⟨_,k,q,l⟩
  rintro ⟨g,h⟩
  refine ⟨_,natZ_mem m _,rfl,_,num_mem m a' b',(triple m a' b').mpr rfl,g,?_⟩
  intro j i
  obtain ⟨_,k,q,l⟩ := h _ i
  have c := (isOrdinal_toZFSet _).mem_trans i b'
  exact ⟨_,k,_,num_mem m a' c,(triple m a' c).mpr rfl,q,l⟩

set_option maxHeartbeats 1200000 in
theorem listed_code (w o t f g a n b : ι) :
    Expressible (fun M v => Listed M (v w) (v o) (v t) (v f) (v g) (v a) (v n) (v b)) := by
  unfold Listed Entry Triple
  firstOrder

set_option maxHeartbeats 1600000 in
theorem row_code (w t x u f g a b : ι) :
    Expressible (fun M v => Row M (v w) (v t) (v x) (v u) (v f) (v g) (v a) (v b)) := by
  unfold Row Triple
  firstOrder
  all_goals apply Referee.number_code

end
end V3Reflection
