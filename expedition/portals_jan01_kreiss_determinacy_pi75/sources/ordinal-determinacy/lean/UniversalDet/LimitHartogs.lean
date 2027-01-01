import UniversalDet.LimitPacking

/-!
# The first ordinal not enumerated by a given internal ordinal

Pull the membership order of each enumerated ordinal back along the
surjection. This relation on a fixed set determines the target ordinal.
Separation and Replacement applied to internal binary relations yield
an internal upper bound. No external Hartogs ordinal is used.
-/
namespace UniversalDet.Limit.Packing
noncomputable section
open ZFSet Iteration Search.Code.Listing
variable {M I A B R F H : Z} {γ κ : Ord}

def Records (I A R F : Z) : Prop :=
  Approx.Surjects I A F ∧ ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ A, ∀ y ∈ A,
    pair i x ∈ F → pair j y ∈ F → (pair i j ∈ R ↔ x ∈ y)

def Target (M I R A : Z) := OrdinalTest A ∧ ∃ F ∈ M, Records I A R F

theorem same_values (a : Records I A R F) (b : Records I B R H)
    (oa : A.IsOrdinal) (ob : B.IsOrdinal) :
    ∀ x ∈ A, ∀ i ∈ I, ∀ y ∈ B, pair i x ∈ F → pair i y ∈ H → x = y := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx i hi y hy fx gy
    ext z
    constructor
    · intro zx
      have za := oa.mem_trans zx hx
      obtain ⟨j,hj,fz⟩ := a.1.2 z za
      obtain ⟨t,gt,_⟩ := b.1.1.2 j hj
      have tb := (pair_mem_prod.mp (b.1.1.1 gt)).2
      rw [ih _ zx za j hj t tb fz gt]
      exact (b.2 j hj i hi t tb y hy gt gy).mp ((a.2 j hj i hi z za x hx fz fx).mpr zx)
    · intro zy
      have zb := ob.mem_trans zy hy
      obtain ⟨j,hj,gz⟩ := b.1.2 z zb
      obtain ⟨t,ft,_⟩ := a.1.1.2 j hj
      have ta := (pair_mem_prod.mp (a.1.1.1 ft)).2
      have tx := (a.2 j hj i hi t ta x hx ft fx).mp ((b.2 j hj i hi z zb y hy gz gy).mpr zy)
      exact ih _ tx ta j hj z zb ft gz ▸ tx

theorem target_sub (a : Target M I R A) (b : Target M I R B) : A ⊆ B := by
  obtain ⟨oa,_,_,p⟩ := a
  obtain ⟨ob,_,_,q⟩ := b
  intro x hx
  obtain ⟨i,hi,fx⟩ := p.1.2 x hx
  obtain ⟨y,gy,_⟩ := q.1.1.2 i hi
  have hy := (pair_mem_prod.mp (q.1.1.1 gy)).2
  rw [same_values p q (ordinal_iff.mp oa) (ordinal_iff.mp ob) _ hx i hi y hy fx gy]
  exact hy

theorem target_unique (a : Target M I R A) (b : Target M I R B) : A = B :=
  ZFSet.ext fun _ => ⟨fun h => target_sub a b h,fun h => target_sub b a h⟩

theorem collect (m : ModelsZF M) (hi : I ∈ M) :
    ∃ D ∈ M, ∀ A ∈ M, (∃ R ∈ (prod I I).powerset ∩ M, Target M I R A) → A ∈ D := by
  let X := ((prod I I).powerset ∩ M).sep fun R => ∃ A ∈ M, Target M I R A
  have c : Expressible (fun W (v : Option (Option (Fin 1)) → Z) =>
      Target W (v (some (some 0))) (v (some none)) (v none)) := by
    unfold Target OrdinalTest Records Approx.Surjects
    firstOrder
  have s : Expressible (fun W (v : Option (Fin 1) → Z) =>
      ∃ A ∈ W, Target W (v (some 0)) (v none) A) := Expressible.bound c
  have hv : InModel M ![I] := by intro n; fin_cases n; exact hi
  have hx : X ∈ M := s.sep m (m.power _ (m.product hi hi)) _ hv
  have tot : ∀ R ∈ X, ∃! A, A ∈ M ∧ Target M I R A := by
    intro r hr
    obtain ⟨a,ha,h⟩ := (mem_sep.mp hr).2
    exact ⟨a,⟨ha,h⟩,fun _ k => target_unique k.2 h⟩
  obtain ⟨D,hd,h⟩ := c.repl m hx _ hv tot
  refine ⟨D,hd,?_⟩
  rintro A ha ⟨r,hr,k⟩
  exact (h A).mpr ⟨ha,r,mem_sep.mpr ⟨hr,A,ha,k⟩,k⟩

theorem record (m : ModelsZF M) (hi : I ∈ M) (ha : A ∈ M)
    (o : A.IsOrdinal) (hf : F ∈ M) (q : Approx.Surjects I A F) :
    ∃ R ∈ (prod I I).powerset ∩ M, Target M I R A := by
  let R := filterPairs (prod I I) fun i j => ∃ x ∈ A, ∃ y ∈ A,
    pair i x ∈ F ∧ pair j y ∈ F ∧ x ∈ y
  have hr : R ∈ M := by
    let k := fun j : Fin 2 => some (some (some j))
    have c : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
        ∃ x ∈ v (k 0), ∃ y ∈ v (k 0), pair (v (some none)) x ∈ v (k 1) ∧
          pair (v none) y ∈ v (k 1) ∧ x ∈ y) := by firstOrder
    obtain ⟨p,hp⟩ := c
    have bound := m.product hi hi
    have hv : InModel M ![A,F] := by intro n; fin_cases n; exact ha; exact hf
    apply m.filter bound _ _ hv p
    intro x a y b z d
    exact hp M m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z ![A,F])))
      (((hv.cons (m.trans _ bound d)).cons a).cons b)
  have sub : R ⊆ prod I I := by unfold R filterPairs; exact sep_subset
  refine ⟨R,mem_inter.mpr ⟨mem_powerset.mpr sub,hr⟩,ordinal_iff.mpr o,F,hf,q,?_⟩
  intro i a j b x hx y hy fx fy
  constructor
  · intro h
    obtain ⟨_,z,_,w,_,e,f,k⟩ := pair_filterPairs.mp h
    rwa [isFunc_unique q.1 fx e,isFunc_unique q.1 fy f]
  · exact fun h => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,x,hx,y,hy,fx,fy,h⟩

theorem larger (m : ModelsZF M) (hi : I ∈ M) :
    ∃ b : Ord, b.toZFSet ∈ M ∧ ¬ Lists M I b.toZFSet := by
  obtain ⟨D,hd,h⟩ := collect m hi
  have r := m.rankOrdinal hd
  have hb : (D.rank+1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]
    exact m.adjoin r r
  refine ⟨_,hb,?_⟩
  rintro ⟨F,hf,u,c⟩
  have ne : (D.rank+1).toZFSet.Nonempty :=
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _)⟩
  obtain ⟨t,ht,q⟩ := Columns.total m hi hb ne hf u c
  have k := rank_lt_of_mem (h _ hb (record m hi hb (isOrdinal_toZFSet _) ht q))
  rw [Ordinal.rank_toZFSet] at k
  exact (Order.lt_succ _).asymm k

structure Next (M : Z) (γ κ : Ord) : Prop where
  mem : κ.toZFSet ∈ M
  large : ¬ Lists M γ.toZFSet κ.toZFSet
  small : ∀ b < κ, Lists M γ.toZFSet b.toZFSet

theorem next_exists (m : ModelsZF M) (hg : γ.toZFSet ∈ M) : ∃ κ, Next M γ κ := by
  obtain ⟨κ,⟨hk,h⟩,min⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Ord → Ord → Prop)).has_min
      {b | b.toZFSet ∈ M ∧ ¬ Lists M γ.toZFSet b.toZFSet} (larger m hg)
  exact ⟨κ,hk,h,fun b hb => Classical.byContradiction fun neg => min b ⟨low m hk hb,neg⟩ hb⟩

theorem Next.above (n : Next M γ κ) (m : ModelsZF M) (hg : γ.toZFSet ∈ M) : γ < κ := by
  by_contra! le
  exact n.large ((Lists.idle m hg).adjust (fun _ k => k) (sub le))

theorem Next.initial (n : Next M γ κ) (m : ModelsZF M) (hg : γ.toZFSet ∈ M) :
    CardinalIn M κ := by
  refine ⟨n.mem,?_⟩
  intro b hb
  rintro ⟨_,hf,fn,c⟩
  exact n.large ((n.small b hb).chain ⟨_,hf,isFunc_unique fn,c⟩ m hg (low m n.mem hb) n.mem)

end
end UniversalDet.Limit.Packing
