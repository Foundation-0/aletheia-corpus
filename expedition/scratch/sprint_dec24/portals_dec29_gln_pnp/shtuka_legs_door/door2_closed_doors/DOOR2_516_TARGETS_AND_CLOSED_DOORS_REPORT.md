# Door 2 · What the comparator actually asks for

**Decision.** Use the 29 `Results` statements as a conditional specification. The headline count of 516 counts source holes. The MIT input lists **3,858** distinct obligations. **Neither ABC nor Zilber–Pink is a named MIT result.** A separate source actually states **effective** rational ABC with a computable bound and a height-ten tower majorant. Its proof lies outside this audit’s verification claim. The most actionable immediate result is an independently checked reduction from a single ABC exponent to a two-sided coprime Hall inequality, with the full constant carried through.

## Evidence and scope

**C** means the [exact local Lean challenge](Challenge.lean), identical by SHA-256 to the [MIT challenge](https://math.mit.edu/~drew/gln/challenge/Challenge.lean). C numbers below are inclusive, one-based lines, counted by newline. [CLAUSES.md](CLAUSES.md) supplies verbatim blocks for **each of the 29** with first-level definitions. [DEFINITIONS.md](DEFINITIONS.md) is the shared transitive source index. For any short citation such as C24158–62, the matching Lean declaration and line interval are part of the evidence, including when only one line is quoted here. [Standalone.lean](Standalone.lean) has a separate line numbering. The `:= sorry` bodies are specification placeholders.

**S** paths start at [evidence/src](evidence/src), with [blob IDs](evidence/blobs.txt) for targeted sources from [constantterm/gln at 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). **J** cites the local [Jihao Liu v2 text](../../../portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt) using `nl -ba` line numbers including page breaks. Mathematical comparisons and open research proposals are distinguished from what Lean states. I did not download the full library or the solution export.

I used the [Round 1A report](../../OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md) §8 and [Round 1B report](../../NEON_ROUND1B_GLN_WHYPEEL_REPORT.md) as leads. The counts, lines and closure checks below come from the raw files. For example `galois_to_automorphic` is C37661–62 and `shtukas_definition` is C37755. Round 1B’s nearby line references do not reliably identify those declarations. No previous semantic verdict was used to certify the proofs.

### 1 · Trust boundary and delta

Fetched [MIT](https://math.mit.edu/~drew/gln/) at **2026-12-29T13:40:00Z** ([HTTP headers](evidence/mit.headers)). Its page timestamp is **2026-12-29 06:34 UTC**. The page matches the local baseline byte for byte. **4 passes, 2 running, 2 without verdict, 0 rejected.** Times below are MIT’s December 2026 UTC times. The two running checks started 28 Dec 19:22 UTC according to the page. No completion time is listed.

| Check | Version reported | Status as displayed | Exit and time |
|---|---|---|---|
| challenge export | 4.34.1 challenge | pass | exit 0, 28 Dec 19:19 UTC |
| comparator | 4.36.0 | running | — |
| con-leche --compare | 4.37.0-rc2 | pass | exit 0, 28 Dec 19:29 UTC |
| con-ron --compare | 4.37.0-rc2 | no verdict: the export is too large for con-ron (see below) | exit 2, 28 Dec 19:29 UTC |
| Lean paranoid | 4.36.0 | running | — |
| nanoda | 4.36.0 | pass | exit 0, 28 Dec 21:01 UTC |
| con-leche | 4.37.0-rc2 | pass | exit 0, 28 Dec 19:29 UTC |
| con-ron | 4.37.0-rc2 | no verdict: the export is too large for con-ron (see below) | exit 2, 28 Dec 19:29 UTC |

Both local inputs also match the [pinned Git tree](evidence/root-tree.json) by blob ID, `5fce885445240d6c0f0cdb621c71ea8cbc56a400` and `e47fed318d4e0ae1b313a81cbad087de5677dd7e` respectively.

The MIT table counts challenge export among eight checks. `con-leche --compare` compares and checks both exports. Individual kernels recheck the solution export. Comparator also checks statement dependencies and the permitted axioms. The distinctions matter even when exit codes agree. [MIT record](https://math.mit.edu/~drew/gln/) lines 58–82 of the [snapshot](evidence/mit.html). The two older 4.36.0 declines on a reflexive member are outside this table. The 4.37.0-rc2 con-ron capacity message was `declined: arena: expr constructor at capacity`. A prefix success at 1,598,150 of 2,314,919 declarations gives no result for the full comparison.

**Repository delta.** Read-only GitHub API observation from 2026-12-29T13:39:57Z to 2026-12-29T13:40:00Z, cutoff 2026-12-29T06:34:00Z. [One branch](evidence/branches.json), [two total commits](evidence/commits.json). The source commit [2e2c0bf](https://github.com/constantterm/gln/commit/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) predates the cutoff at 00:00:00Z. The only newer commit [9924a35](https://github.com/constantterm/gln/commit/9924a353b78b2920c20fdf585ae0e302d6206451) at 06:49:26Z adds [three README lines](evidence/head.json). No Lean or configuration delta there.

All **16 [issues](ISSUES.md)** were opened after the cutoff, 16 open at observation. [Issue 2](https://github.com/constantterm/gln/issues/2) requests process and provenance details. [Issue 4](https://github.com/constantterm/gln/issues/4) links MIT. The [raw issues](evidence/issues.json), [2 comments](evidence/comments.json) and [zero PRs, all states](evidence/pulls.json) supplied no new explanation of the patch. Both [earlier](evidence/initial/patch.diff) and [later](evidence/patch.diff) copies match, SHA-256 `4138d1873468988411e2552de8611be188ee36fc1279856037753cd3b4934312`. MIT's explanation is on the unchanged baseline page. This conclusion is limited to the observed repository history, public issue and PR endpoints, and MIT record.

[MIT’s patch](https://math.mit.edu/~drew/gln/record/build-gln3/final/patch/patch.diff) was retrieved separately. These are the five actual removed commands in [the diff](evidence/patch.diff).

```diff
-add_decl_doc SemialgHom.toRingHom
-#guard_msgs in #print axioms compactUnitaryTraceFormulaClaim_holds
-#guard_msgs in #print axioms GaussianFoundations.Points.first
-#guard_msgs in #print axioms GaussianFoundations.Points.main
-#guard_msgs in #print axioms firstSpectralMeasureComparison_holds
```

The first is documentation. Four are diagnostic guards around axiom printing. Removing them changes what the source build checks. None of those commands provides a mathematical declaration. MIT explains the missing doc comments and documents 942 simproc panic messages in four GaussianModel modules, with abort disabled for the build and enabled at export. That is an elaboration/reproducibility concern. A kernel checks the produced terms. Scope, statement equality, dependency identity and axiom control remain distinct questions. I did not independently replay those panics. C14–18 is another trust seam, resetting caches and optionally the main module name. C7186 sets a special module and C7250 restores `Challenge`.

### 2 · Census and reproduction

[Classifier](classify_516_targets.py) · [516 source declarations](targets_516_catalog.json) · [all 3,858 names](comparator_3858.json) · [screening observations](audit_516.json) · [three-run receipt](evidence/r4-normal.txt)

| Layer | theorem | lemma | instance | Total |
|---|---:|---:|---:|---:|
| Foundations | 102 | 3 | 28 | 133 |
| Combinatorics | 51 | 0 | 4 | 55 |
| World | 117 | 0 | 5 | 122 |
| Theta | 20 | 0 | 2 | 22 |
| Curves | 45 | 7 | 30 | 82 |
| Hecke | 40 | 0 | 16 | 56 |
| Shtuka | 15 | 0 | 2 | 17 |
| Results | 29 | 0 | 0 | 29 |
| Total | 419 | 10 | 87 | 516 |

- 29 results + 487 other explicit holes + 3,337 names ending in `._proof_N` + **5** other names = 3,858. No duplicate comparator names. C2910 and C9432 are supplied instances. C30223–24 derives the three completion instances. The five exact names and their Lean ranges are in the receipt. The source parser handles priority annotations (C9527, 9529, 25345, 32260) and proofs that introduce instances via `have` (C1737, 15194, 16494). The first `:=` on a line need not start its proof.
- Every record stores the exact declaration, lexical signature, fully qualified name, namespace, block, module, comparator position and one of the eight requested layers. The Lean type includes generalized section variables that are invisible in a line-only signature. `Results.All` is the specified solution entry module. The original defining file of an arbitrary auxiliary in the solution cannot be inferred from `new_file`. All 516 occur under the challenge module name `Challenge`.
- Layers are **editorial dependency families**, assigned by the ordered namespace rules in the classifier. Examples include flags, scores and crossings under Combinatorics, integer/constant/profile tools under Theta, schemes and anabelian geometry under Curves, automorphic and local transfer tools under Hecke, legs and boxes under Shtuka, remaining Gaussian infrastructure under World, and background arithmetic and period rings under Foundations. The graph records actual **specification** dependencies separately. No proof-layer inference from file order.

**Local elaboration.** I compiled the challenge against cached Mathlib v4.34.1 (`d13f23b723b8a846827a245b89c10fc7d3f11612`), Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`). The [log](evidence/elaboration.log) records 516 placeholder warnings. All 3,858 comparator names resolve to Lean theorem constants, including the 87 source instances whose values prove propositions. Lean source ranges agree with all 516 parsed ranges. The set of constants whose immediate dependencies include `sorryAx` is **exactly** those 516. No challenge-local axiom declaration. The comparator [configuration](../../raw/mit_gln_comparator.json) permits `propext`, `Quot.sound` and `Classical.choice` and sets `enable_nanoda` false. MIT ran nanoda separately.

**Reproducible unfolding.** [Extract.lean](Extract.lean) emits [19,401 local nodes](evidence/lean_graph.ndjson) with type edges and all direct references from Lean, and [types](evidence/types.ndjson). [Dump.lean](Dump.lean) prints [all 8,944 definition types and bodies](evidence/definitions.ndjson), including generated helpers. [audit_graph.py](audit_graph.py) starts at each root type, follows types, constructors and definition values until imported Mathlib or Lean constants, and traverses theorem types without treating their proof terms as mathematics. A second pass also follows internal theorem proofs. [Per-root closures](result_closures.json) include the full boundary name lists and that extra proof support. [Counts per target](coverage.md) distinguish direct references from transitive dependencies and indicate how many **other** explicit holes appear on that path.

Together the 29 types reach 9,922 local nodes including the roots, 4,894 definitions, 3,561 theorems, 741 constructors, 723 inductives and 3 recursors. There are 6,148 distinct source intervals. For 386 definition nodes and 3,312 theorem nodes Lean does not supply source ranges. For those, use exact constant names in the dumps. No `sorryAx` survived on the type/definition walk with theorem bodies excluded. This is **expected** even for a specification depending on unproved supporting theorems. Pretty printing suppresses proof terms and some implicit arguments. The graph contains dependencies hidden by that formatting. The recursive unfolding stops at imported library constants. It gives no human equivalence proof for each custom abstraction. For ABC and Zilber–Pink there is a separate elaboration of 13 statement files, described below. The off-list solution proof bodies were not checked.

**R4 3/3.** From this directory run `bash replay.sh`. It checks the independent Lean theorems, then reruns the classifier, graph walk, finite checks and report generation under `-I -B`, `-I -O -B`, `-I -B -W error`. [Normal](evidence/r4-normal.txt), [optimized](evidence/r4-optimized.txt) and [warnings-as-errors](evidence/r4-warnings.txt) transcripts include artifact hashes and must match byte for byte. Checks raise errors explicitly. `bash replay.sh --elaborate` first recreates the Lean inventory using [env.sh](env.sh) with the matching cached packages. `bash snapshot.sh` separately refreshes the network observations. The report generation is pinned to the reviewed snapshot and will require review on a change of status or commit.


**Adversarial checks on each site.** [Premises.lean](Premises.lean) opens the outer dependent binders in Lean. [Per-site binder record](evidence/premises.ndjson) stores each domain, whether it is a proposition or instance, occurrence of the bound variable in the conclusion, and the conclusion head. 336 sites have a proposition binder and 420 an instance binder, with overlap. Zero have an outer literal `False` domain, zero have an outer domain syntactically identical to their whole conclusion and zero end directly in `True` or `False`. These tests do not detect definitional equalities, conflicting tuples of hypotheses or hidden assumptions in bundled structures. For example C9884–85 requires reading a field several definitions below the surface.

**Root reachability.** [Reverse index](results_reachability.json) lists the Results roots reaching every comparator name. Of 516 sites, 170 occur in the joint type/definition walk including the roots, rising to 499 after following internal theorem bodies. Of 3,858 names these counts are 3,487 and 3,839. The 19 remaining names (17 explicit sites and two generated proofs) stay in the census. This is a local dependency observation, not evidence that any comparator obligation can be dropped. For example `type_of%` at C37755 and C37771 copies a type without requiring the witness `κ_spec` (C17008) or `exists_dual` (C37497–98) as a constant in that expression. The graph has no data about what a solution proof actually uses.

**Trap rules.** A tests witnesses and consistency of hypotheses. An existence conjunct is an internal obligation. It still needs a witness. B checks where the desired property enters a definition, distinguishing a required input from a promised output. C tests zero rank, empty ranges, exceptional places, unanchored choices and missing converse or uniqueness. D compares the quantifiers and objects with the conventional statement. The 516-row scan records syntactic alerts and transitive local support for follow-up. It cannot certify semantic equivalence or consistency by automation. The tables below give the human checks. A guard left open is not a counterexample.

## 3 · Separate source claims, outside the MIT headline list

**Additional local verification.** [offlist.sh](offlist.sh) elaborated 13 targeted statement modules **unchanged** with the same Lean and Mathlib. [OffList.lean](OffList.lean) imports these and the standalone file, and records 354 local constants with their types and dependency edges, plus pretty-printed definition bodies in [the separate inventory](evidence/offlist.ndjson). The [24 individual closures](offlist_closures.json) recursively follow these definitions to the imported boundary. This is distinct from checking the solution assemblies or treating any of these propositions as a comparator theorem. [Execution and axiom receipt](evidence/offlist.log).

### 3.1 ABC has both existential and explicitly effective forms

S [AbcConjecture/Foundations/Statement/AbcConjecture.lean](evidence/src/AbcConjecture/Foundations/Statement/AbcConjecture.lean) 11–13

[AbcConjecture.lean L11–13](evidence/src/AbcConjecture/Foundations/Statement/AbcConjecture.lean#L11)

```lean
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)
```

Mathlib v4.34.1 [Radical/Basic](evidence/Radical.lean) 144–45 and [NatInt](evidence/NatInt.lean) 49–50 identify the natural radical exactly.

[NatInt.lean L49–50](evidence/src/../NatInt.lean#L49)

```lean
lemma radical_eq_prod_primeFactors : radical n = ∏ p ∈ n.primeFactors, p := by
  simp [radical, primeFactors_eq_natPrimeFactors]
```

S [NumberFields/Foundations/Statement](evidence/src/AbcConjecture/NumberFields/Foundations/Statement.lean) 10–17, 21–37 uses the same product, permutes the last two premises and also specifies computability. S [Statement/Explicit](evidence/src/AbcConjecture/NumberFields/Statement/Explicit.lean) 8–14 and [Effective/Main](evidence/src/AbcConjecture/NumberFields/Effective/Main.lean) 25–39 go much further.

[Statement.lean L10–17](evidence/src/AbcConjecture/NumberFields/Foundations/Statement.lean#L10)

```lean
def natRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NatAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) ^ (1 + ε)

def AbcOverIntegers : Prop := ∀ ε > 0, ∃ K, NatAt ε K

def AbcQEff : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NatAt (1 / (n + 1)) (K n)
```
[Explicit.lean L8–14](evidence/src/AbcConjecture/NumberFields/Statement/Explicit.lean#L8)

```lean
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcQTower : Prop := ∀ n : ℕ, NatAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)

def UniformTower : Prop := ∀ d n : ℕ, HeightBoundAtDegree d (1 / (n + 1)) (tower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)
```
[Main.lean L25–39](evidence/src/AbcConjecture/NumberFields/Effective/Main.lean#L25)

```lean
theorem at_A0 (d n : ℕ) : AbcVojtaHyperbolicity.HeightBoundAtDegree d (1 / (n + 1)) (A0 d n) :=
  abc_inequality_at_explicit_constant calcWith_B0 calcOOf_integralCoordDegreeBound F.fieldStage A.algStage Cert.named_certificate_holds d n

theorem natAt_K0 (n : ℕ) : AbcVojtaHyperbolicity.NatAt (1 / (n + 1)) (K0 n) := Bounds.natOf_closed n _ (at_A0 1 n)

theorem uniformTower : AbcVojtaHyperbolicity.UniformTower := uniformTower_of at_A0
theorem abcQTower : AbcVojtaHyperbolicity.AbcQTower := abcQTower_of natAt_K0

theorem E.targets : AbcVojtaHyperbolicity.UniformEff ∧ AbcVojtaHyperbolicity.AbcQEff ∧ AbcVojtaHyperbolicity.UniformOne :=
  Bounds.targets_of_stages EffectiveCorrespondence.dictionary_at_dictionaryUniformBound Scale.length_rule_mod_prime_preF MachineQ.rules_of_dictionary_of_length_rule E.calcQOf Homog.homog
    calcOOf_integralCoordDegreeBound F.fieldStage A.algStage Cert.named_certificate_holds EffectiveCorrespondence.compF

theorem uniformEff : AbcVojtaHyperbolicity.UniformEff := E.targets.1
theorem abcQEff : AbcVojtaHyperbolicity.AbcQEff := E.targets.2.1
theorem uniformOne : AbcVojtaHyperbolicity.UniformOne := E.targets.2.2
```

**A.** The triple (1,1,2) qualifies, forcing any valid real K positive. All positive coprime a,b qualify with c fixed by addition. Coprimality with c follows by subtraction. **B.** The first definition uses only Mathlib, no model or prior ABC. `AbcQEff` quantifies a single computable function for all n. `UniformOne` alone would be inadequate, because it selects just one ε without a positivity test (Foundations/Statement 37). **C.** The convention `radical 0 = 1` never applies. For arbitrary ε>0 choose m≥1 with 1/m≤ε, put n=m−1 and use monotonicity for radical ≥1. This yields K bounded by \(T_{10}(2^{15}(m+1))\), \(T_0(x)=x,\ T_{j+1}(x)=2^{T_j(x)}\), assuming the separate theorem. **D.** This is [ordinary positive-integer ABC](https://mathworld.wolfram.com/abcConjecture.html) plus a formal effectiveness claim. A tower expression is explicit but unsuitable for numerical enumeration.

**The definition comparison is itself proved.** The following Lean check uses the actual two imported statements, including the switch in premise order.

[OffList.lean L17–26](OffList.lean#L17)

```lean
theorem DoorTwo.abc_iff : AbcFoundations.AbcConjecture ↔ AbcOverIntegers := by
  constructor
  · intro εall ε hε
    obtain ⟨K, hK⟩ := εall ε hε
    refine ⟨K, fun a b c ha hb hc he => ?_⟩
    simpa only [natRadical, Nat.radical_eq_prod_primeFactors] using hK a b c ha hb he hc
  · intro εall ε hε
    obtain ⟨K, hK⟩ := εall ε hε
    refine ⟨K, fun a b c ha hb he hc => ?_⟩
    simpa only [natRadical, Nat.radical_eq_prod_primeFactors] using hK a b c ha hb hc he
```

The named path is S [Plan/Final](evidence/src/AbcConjecture/NumberFields/Plan/Final.lean) 10–14 (B0, A0, K0), [Effective/Bounds/StatementRational](evidence/src/AbcConjecture/NumberFields/Effective/Bounds/StatementRational.lean) 23–24 (conversion by \(3^A\)), [TowerBound](evidence/src/AbcConjecture/NumberFields/Effective/TowerBound.lean) 151–163, then `natAt_K0 → abcQTower`. Contrast the scope of `uniform_of` in [Foundations/UniformReduction](evidence/src/AbcConjecture/NumberFields/Foundations/UniformReduction.lean) 97–107, which selects certificates and constants existentially. No identified theorem here depends *by its statement* on extracting an effective witness from the Gaussian ultraproduct. No verdict about the validity of the off-list proof follows from MIT’s scoreboard.

### 3.2 Which Zilber–Pink?

The [Habegger–Pila formulation, §2](https://ora.ox.ac.uk/objects/uuid%3Acaf6b366-e63a-492d-a0bb-901e8ab8fa1b/files/md80e5d2b8098134f96fec5a86eb7295e#page=6) uses special subvarieties of a mixed Shimura or semi-abelian ambient variety. In a special ambient S the excess inequality is \(\dim W>\dim V+\dim T-\dim S\) for a component of \(V\cap T\). A finite list of maximal atypical components covers every atypical component. Optimality uses strict increase of defect under proper enlargement inside V.

S [Shimura/Statement.lean](evidence/src/ZilberPink/Shimura/Statement.lean) 70–98

[Statement.lean L74–98](evidence/src/ZilberPink/Shimura/Statement.lean#L74)

```lean
def defect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def Optimal (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → defect L J₀ Γ W < defect L J₀ Γ W'

def Atypical (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, Special L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ W + dim L J₀ Γ S

def AtypFinite : Prop :=
  ∀ S V, Special L J₀ Γ S → Subvariety L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical L J₀ Γ S V Q) ∧ ∀ W, Atypical L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def Sound : Prop :=
  (∀ J ∈ dom L J₀, Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = act γ J}) ∧
  (∀ S, Special L J₀ Γ S → Subvariety L J₀ Γ S) ∧
  IsGreatest (chains L J₀ Γ (dom L J₀)) (complexDimension L J₀) ∧
  ∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S

def ZilberPink : Prop :=
  ∀ (n : ℕ) (L : LieLat n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ pts L → Arithmetic L J₀ Γ →
      Sound L J₀ Γ ∧ (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧ AtypFinite L J₀ Γ
```

**A.** Quantification is over an integral Lie lattice (7–10), a point satisfying a cubic adjoint identity and Killing-form positivity (14–21) and a finite-index domain-preserving integral automorphism subgroup (34–41). The zero-dimensional empty-matrix case gives a sanity check, no positive-dimensional classification. **B.** `Sound` is demanded as output. It includes orbit subvarieties, special subvarieties, the longest-chain dimension and least special closure. It is substantial. **C.** `AtypFinite` requires atypical members and containment of every atypical W. One cannot use S itself arbitrarily. `Optimal` compares *every* larger W′. The ℕ sup/inf defaults are a concern without the chain and closure obligations. **D.** The numerical inequality and optimality direction match. The ambient objects are custom. `dom` is a connected component, frames come from an i-eigenspace, forms satisfy analytic, determinant, invariance and boundedness tests, closed sets are common zeros, irreducibility is a binary-cover test and dimension is chain length (25–65). `Special` uses Γ-saturation of rational Lie-subalgebra domains (67–72). Equivalence of those closed/special sets with algebraic Shimura subvarieties is a separate comparison problem. There is no general mixed-ambient quantifier here.

| S variant and lines | A and B | C and D |
|---|---|---|
| [AbelianType/Statements/ZilberPink](evidence/src/ZilberPink/AbelianType/Statements/ZilberPink.lean) 12–28 | Requires an independent rational symplectic Lie representation and commuting central correction realizing the complex structure. `Sound` is output. | Same finiteness conclusion with a cover restriction. Cannot silently drop the cover. |
| [Siegel/Statement](evidence/src/ZilberPink/Siegel/Statement.lean) 1–90 | Congruence Γ contains a principal level, e.g. the full group. The [assembly theorem](evidence/src/ZilberPink/Siegel/Assembly.lean) 323–330 has additional inputs. | Full `ZilberPink` at 84–86 and a curve-only variant at 88–90 have different scope. Custom modular-form loci. |
| [Tori/Statement](evidence/src/ZilberPink/Tori/Statement.lean) 15–79 | `TermsRel` is a prior height bound on some pair in a nonzero zero-sum tuple. Tor requires a prime ideal avoiding every coordinate. | Rank of integer monomial relations, transcendence dimension and finite low-defect covers. Roots of unity are seen via multiples of relations. The implication alone needs the height input. |
| [ModularCurves/Main](evidence/src/ZilberPink/ModularCurves/Main.lean) 11–12 and [Statement](evidence/src/ZilberPink/ModularCurves/Statement.lean) 13–45 | The theorem returns a conditional proposition. A≥1 and `AbcPoly A B` are premises. Genericity excludes fixed CM and pair relations on all K-points. | A prime ideal of quotient Krull dimension one over algebraically closed K mapping to ℂ. Finitely many complex points carrying two distinct unordered special pairs, a diagonal meaning CM. This is a curve formulation. |

[Statement.lean L39–45](evidence/src/ZilberPink/ModularCurves/Statement.lean#L39)

```lean
def ZilberPinkModularCurves₂ : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 → NotSpecial p →
        {x | x ∈ ComplexZeroSet p ∧ ∃ i k i' k' : Fin n,
          s(i, k) ≠ s(i', k') ∧ IsSpecialPair x i k ∧ IsSpecialPair x i' k'}.Finite
```
[Statement.lean L24–26](evidence/src/AbelianVarieties/IsogenyEstimate/Statement.lean#L24)

```lean
def AbcPoly (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    hgt t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + radAbc F t + logRootDiscriminant F)
```

Here [IsogenyEstimate/Statement](evidence/src/AbelianVarieties/IsogenyEstimate/Statement.lean) 12–26 uses absolute logarithmic height, a finite-place radical from valuations of t or 1−t differing from one, and log absolute discriminant divided by degree. The growth must be polynomial in degree with the *same* A,B over all number fields. Neither rational ABC nor the displayed degree-dependent tower supplies that growth rate by substitution. [Modular/Statement](evidence/src/ZilberPink/Modular/Statement.lean) 60–76 also carries this hypothesis. For the Shimura name I located a definition and a conditional reduction. The separate source checks are targeted, not an exclusion search across every off-list module.



**Closure of the Siegel input.** The [earlier audit](../../ASTRA_ROUND2_GLN_PINGPONG_REPORT.md) §8 led to two additional files, checked here against the pinned source. S [Siegel/Assembly/Main](evidence/src/ZilberPink/Siegel/Assembly/Main.lean) 170 and 815 closes the parameter with an empty structure. Only the parameter structure is empty. The result still has to supply the three properties above. S [Shimura/Reduction](evidence/src/ZilberPink/Shimura/Reduction.lean) 95–100 instead takes explicit formal finiteness, system, special, orbit, ST, estimates, point height, tight-subspace and complexity inputs.

[Main.lean L170–170](evidence/src/ZilberPink/Siegel/Assembly/Main.lean#L170)

```lean
structure Open : Prop where
```
[Main.lean L815–815](evidence/src/ZilberPink/Siegel/Assembly/Main.lean#L815)

```lean
theorem zilberPink : SiegelZilberPink.ZilberPink := zilberPink_of_open ⟨⟩
```
[Reduction.lean L95–96](evidence/src/ZilberPink/Shimura/Reduction.lean#L95)

```lean
theorem top (W : Sys → Prop) (t : SiegelZilberPink.F.FormalFinitenessTheorem) (sys : ∃ S, W S) (spec : SpecialProperty) (orb : OrbitProperty₂) (st : ST)
    (est : ∀ S, W S → EST S) (ht : ∀ S, W S → EST S → PointHeightBound S) (lt : ∀ S, ExistsPointOfTightSubspace S) (cx : ComplexityBoundOfHeightBound) : ZilberPink := by
```

Three more scope checks from the targeted files follow.

- **A/B** S [EllipticPowers/Statement](evidence/src/ZilberPink/EllipticPowers/Statement.lean) 18–29, 59–71 assumes `LegendreCurveHypothesis` in the implications. **C/D** finite low-defect covers and finite optimal subvarieties in powers of the input Legendre curve, with lattice existence stated separately.
- **A/B** S [UniversalFamily/Statement](evidence/src/ZilberPink/UniversalFamily/Statement.lean) 68–80, 107–19 quantifies over congruence subgroups, using explicit domain and hull definitions. **C/D** `ZilberPinkUniv` and `ZilberPinkMixed` do contain universal-family and mixed **models**, specifically symplectic ones in the given dimensions. This does not identify an arbitrary mixed Shimura datum.
- **A/B** S [ShimuraEffective/Statement](evidence/src/ZilberPink/ShimuraEffective/Statement.lean) 80–100 imposes size and level conditions, and `effective_of` takes `Relative` and `Models`. **C/D** explicit and existential bounds are separate predicates. An Ackermann expression in `EffectiveOptimalBound` by itself proves no numerical theorem.


## 4 · Functoriality and the hidden analytic premise

[Challenge.lean L37658–37659](Challenge.lean#L37658)

```lean
theorem functoriality_all_representations : (SectionsAndComplements.Close.LawsOfLifts.Result ∧ MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂.SubquotientsInductionsAboveEll) ∧ MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.LGroupGaloisRepresentationsTheorem ∧ (SectionsAndComplements.Close.FunctorialLifts.Result ∧ SectionsAndComplements.Close.Gq.Result ∧ SectionsAndComplements.Close.Gq.More ∧ SectionsAndComplements.Close.Gq.OtherForms) ∧
    (MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.OtherForms ∧ SectionsAndComplements.Close.WeilForm.Result ∧ SectionsAndComplements.Close.Gr.Result ∧ SectionsAndComplements.Close.Gr.ResultAdic) ∧ SectionsAndComplements.Close.BlockLifts.Result := sorry
```

### Quantifiers before consequences

**A.** `IsLocalLanglandsData` requires reciprocity maps, ε factors and a local correspondence together (C8273). C8289–92 prescribes existence, uniqueness up to the stated equivalences and naturality. C37621 `words` explicitly owes this package. A conditional extracted alone needs a witness. With the package take s=1, E=F=ℚ and n=1 as a nondegenerate group test. C24303–04 supplies field and chart choices. C8796–98 spells out the WD and archimedean entries. The isobaric input is an actual realization requirement via C23577 and C8833–34. Neither a zero length product nor rank zero discharges the positive cases.

**B.** There is a much more serious issue in using the datum version as a proof strategy.

[Challenge.lean L9884–9885](Challenge.lean#L9884)

```lean
  equation : ∀ n (ρ : D.Z → Mat n), D.IsRep ε ρ → ∃ (b : Pl K → Multiset (ℂ × ℕ)) (μ : Multiset ℂ) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ),
    (∀ v, D.Factor ε ρ v (b v)) ∧ D.Signs ε ρ μ ∧ Completes (fun v => euler (q v) (b v)) μ T C η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2
```
[Challenge.lean L9890–9894](Challenge.lean#L9890)

```lean
def IsLanglands : Prop := ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb), D.Laws ε

end Datum

def LanglandsGroup : Prop := ∃ D : Datum, D.IsLanglands
```

C9876–88 also requires both attachment directions, trace uniqueness, good-place and infinity compatibility, finite descent for a restricted Artin type and a separating form. C25292, 35002–03, 37667–69 quantify over an already Langlands datum. One cannot deduce independent evidence for RH by projecting its `equation`. Conversely C33093–99 **owes** a Weil candidate, a closure equivalence and compact Langlands data with ties for each such candidate given the local input. See also C33271. Proving existence with these fields would be substantial. The standalone global RH conjunct in C37637 does not have this premise. C23778 also defines a namespaced Selberg RH allowing gamma exceptions. It does not shadow the explicit root reference in the following line.

[Challenge.lean L37637–37637](Challenge.lean#L37637)

```lean
    ((MainClauses.ArithmeticGeometry.Growth.Exponents ∧ MainClauses.ArithmeticGeometry.Growth.AllSums ∧ MainClauses.ArithmeticGeometry.Growth.AllPairs) ∧ MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.Orders ∧ SectionsAndComplements.Close.Gu.Products) ∧ MainClauses.ArithmeticGeometry.RankinSelbergFactors ∧ _root_.RiemannHypothesis := sorry
```
 These implications alone do not demonstrate circularity of the solution terms.

**C.** The weak version C32307–08 uses cofinite Frobenius multisets. For a single GL map C32302–05 instead intertwines every finite Weil action and the exponential of the monodromy for every complex scalar, plus the infinite action. In the product case C32388–98 requires charts over the place and compatible finite or infinite parameters. C32400–05 alone is a guarded universal, empty charts would suffice. Read the *preceding output* of C32839. It forces parameters and conjugacy, including existence at each place. C32292 defines `One` by a representative and an iff up to isomorphism, hence existence uses reflexivity, without literal equality of representatives.

[Challenge.lean L32833–32842](Challenge.lean#L32833)

```lean
structure Parameters (ψ : ∀ i, Fam (E i) (n i)) : Prop where
  fin (v : Pl F) : (∃ ι, IsOver v ι) ∧ ∀ ι, IsOver v ι → (∃ l N, IsFin ψ v ι l N) ∧ ∀ l N l' N', IsFin ψ v ι l N → IsFin ψ v ι l' N' →
    ∃ a : LGroup ℂ F E n, a.right = 1 ∧ (∀ w, l' w = a * l w * a⁻¹) ∧ ∀ i t, N' i t * (a.left i t).val = (a.left i t).val * N i t
  inf : (∀ τ : F →+* ℂ, ∃ θ : AlgebraicClosure F →+* ℂ, θ.comp (algebraMap F _) = τ) ∧
    ∀ θ : AlgebraicClosure F →+* ℂ, (∃ l, IsInf ψ θ l) ∧ ∀ l l', IsInf ψ θ l → IsInf ψ θ l' → IsConjugate l l'

def HolomorphicFunctoriality : Prop := ∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) → Parameters F ψ ∧ ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ), IsHolomorphic r → One (IsFunctorialLift r ψ) ∧ ∀ χ,
  (IsFunctorialLift r ψ χ ↔ Isobaric rec χ .univ ∧ ∀ᶠ v in cofinite, IsLiftAt r ψ χ v) ∧ (∀ i, IsInducedStandard r i → (IsFunctorialLift r ψ χ ↔ (ψ i).Ind χ)) ∧
  (IsFunctorialLift r ψ χ → (∀ (x : Fin s → ℝ) (y : ℝ), (∀ i, Isobaric rec (ψ i) {x i}) → (∀ z, (r (central x z)).val = exp (z * y) • 1) → Isobaric rec χ {y}) ∧
    ∀ l (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ) Z, IsAlgebraic r' → IsHolomorphic (r'.comp r) ∧ (IsFunctorialLift (r'.comp r) ψ Z ↔ IsLift r' χ Z))
```

**D.** The domain is decisive.

[Challenge.lean L32335–32335](Challenge.lean#L32335)

```lean
abbrev Dual : Type := ∀ i, Emb F (E i) → GL (Fin (n i)) R
```
[Challenge.lean L32343–32345](Challenge.lean#L32343)

```lean
abbrev LGroup : Type := Dual R F E n ⋊[permute R F E n] Γ F

abbrev Admissible : Type := {ρ : Γ F →* LGroup R F E n // ∀ g, (ρ g).right = g}
```

The Galois group permutes embeddings (C32337–41). This models products of restrictions of scalars of general linear groups. C32367–72 distinguishes continuity plus entrywise differentiability from the algebraic condition including an open kernel restriction. C32839–42 takes isobaric input families, every m and every such holomorphic representation to GLₘ. It asks for strong lifts, equivalence to isobaric plus cofinite matching, induced standard compatibility, central exponent bookkeeping and algebraic postcomposition. C34948–50 allows L-homomorphisms **between two groups of this form**. Arbitrary connected reductive input and output do not follow from the word `all`.

| C root component | Scope and failure test |
|---|---|
| `LawsOfLifts.Result` 34579 | Laws, Hom, tensor induction and Weil–Deligne operations away from ℓ. Do not move to residue characteristic ℓ in this clause. |
| `SubquotientsInductionsAboveEll` 34893 | Separate operations above ℓ, with their representation assumptions. |
| `LGroupGaloisRepresentationsTheorem` 25248 | Operations/lifts, transfers, functional equation, algebraic, representations, Shapiro, geometric, Buzzard–Gee, Satake, functorial, Serre, inductions, Asai and squares. These are fourteen predicates, no independent arbitrary root datum variable. |
| `FunctorialLifts.Result` 32860–61, 32878–81 | Operations, lifts, squares, tensor induction/Asai, Galois, models and L-group laws over number fields. Local guard above. |
| `Gq.Result` 34871–73 | Twists, binary sums for a given sum, tensor lifts, signs, Galois, models and L-groups. |
| `Gq.More` 34948–50 | Twisted transfers on the displayed products and a separate ℓ-adic admissible branch. |
| `Gq.OtherForms` 35002–03 and `LGroupGaloisRepresentations.OtherForms` 25292 | Further formulations using a supplied datum. Apply the B warning separately to both. |
| `WeilForm.Result` 32246 | Places, Langlands group over Weil group, grand RH, complex lifts and global parameters. These are obligations bundled together. |
| `Gr.Result` 33076–80, 33093–99 | Ties, places, representations, lifts, charts, poles and global comparison. Some universals require compactness and matching choices in addition to `IsLanglands`. |
| `Gr.ResultAdic` 33312 | Homological motive realisations for every number field under local data. |
| `BlockLifts.Result` 31818–42 | Block decompositions and splitting with explicit ranks. A decomposition of GL data does not supply an exceptional-group packet. |

C37770–75 speaks about Cartan and Chevalley data. C37380–83, 37469–78 constrain spectral parameters, with existence of groups, dual objects and inclusion of unitary parameters demanded at C37771–73. C37570–71 and 37592–608 concern generic Iwahori temperedness and examples. No target representation Π on an arbitrary H with a prescribed image of a source π occurs in these conclusions.

### Direct comparison with Jihao Liu, J216–262

| Test | Challenge C32335–32405, 32833–42, 34948–50 | J Theorems 1.2 and 1.3 |
|---|---|---|
| Base and groups | Number fields, GL products with embedding permutation, GL target or another such product | Function field of a smooth projective geometrically connected curve over a finite field. Connected reductive G, quasi-split connected reductive H. |
| Input | Isobaric families plus holomorphic representation or prescribed L-homomorphism | Admissible `r(g,w)=(f(g)a(w),w)` over the Weil group and irreducible automorphic π. Theorem 1.3 starts instead from a semisimple Weil parameter for H. |
| Output | Up to isomorphism with local tests including archimedean and monodromy in the strong version | Existence of irreducible automorphic Π. At **every** v where both groups are unramified, a trivial on inertia and π spherical as specified, Π is spherical with the prescribed Satake class. Theorem 1.3 allows a cuspidal choice if the centralizer of the image is finite modulo the fixed center. |
| Falsifier of a direct identification | Need a dual exceptional group and a global descent to H. A faithful matrix realization alone cannot produce this. | Theorem 1.2 imposes no type or characteristic restriction in its statement. Its unramified conclusion alone does not give archimedean or all bad-place matching. |

The [author’s listing](https://jihaoliu.org/abs/2612.0205/) is indexed locally as liuxiv:2612.0205v2. J9131–38 discusses restrictions in an intermediate argument, including the twisted even A case. J10559–66 uses positive characteristic in a branch. J13884–13916 Theorem 12.9 uses universal local acyclicity, a one-leg Satake summand with vertical alternatives and specialization of a total cofiber. Reading these as a number-field theorem would require new comparison results. These references concern the local manuscript, with no independent proof or Lean check of J.


## 5 · The section conjecture is a bundle of independent obligations

Read C37699–37723 in [CLAUSES.md](CLAUSES.md) as conjunctions. The following ledger covers each named component, the extra existence clauses and the distinctions between them.

### Proper, open and birational

[Challenge.lean L29493–29501](Challenge.lean#L29493)

```lean
structure Conclusion (X : Over (Spec (.of K))) : Prop where
  basePoint : Nonempty (GeomPoint X)
  projection (ξ : GeomPoint X) : ∃ pr : EtaleFundamentalGroup ξ →ₜ* Gal K, Function.Surjective pr ∧ ∀ γ σ, pr γ = σ ↔ Above γ σ
  equivalence (ξ : GeomPoint X) : Equivalence (Section.IsGeometricallyConjugate (ξ := ξ))
  bijection (ξ : GeomPoint X) : ∃ e : RatPoint X ≃ Quot (Section.IsGeometricallyConjugate (ξ := ξ)), ∀ x s, e x = Quot.mk _ s ↔ s.IsSectionOfPoint x

def SectionConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom], 2 ≤ genus X → Conclusion X
```

**A.** Number fields, smooth relative dimension one, proper, geometrically connected, genus ≥2. C37699–700 also asks for at least one such curve per field. This prevents the entire quantified class from being empty if the package holds. It does not require a rational point on every such curve. **B.** C29429–37 constructs genus from compatible Kähler differentials. C29445–53 builds fibres over geometric or rational points of finite étale covers. C29461–68 tests action on constant covers and gives the fibre functor automorphisms with evaluation topology. C29470–75 requires a continuous homomorphism above the identity and conjugation by an element above 1. C29477–89 independently tests origin from the rational fibre action. A general section does not carry a point in its input. **C.** Projection must be continuous and onto with the correct graph. Equivalence is asserted before quotienting. The iff for each representative rules out an arbitrary cardinality bijection. Empty sets on both sides remain possible for individual X, correctly. **D.** This matches the number-field proper form of [Grothendieck's point–section question](https://www.math.uni-frankfurt.de/~stix/research/preprints/owr-STIX-Aug12.pdf) subject to the fibre-functor, genus and topology identifications. No all-finitely-generated-fields clause or effective enumeration.

[Challenge.lean L35070–35077](Challenge.lean#L35070)

```lean
  decomposition (ξ : GeomPoint U) (s : Section ξ) : ∃ (x : RatPoint X) (D : Subgroup (EtaleFundamentalGroup ξ)), ∀ (z : X.left) (D' : Subgroup (EtaleFundamentalGroup ξ)),
    (IsClosed {z} ∧ IsDecomposition j z D' ∧ ∀ σ, s.toHom σ ∈ D') ↔ z = x.point ∧ D' = D
  interior (ξ : GeomPoint U) (s : Section ξ) (x : RatPoint U) : s.IsInDecompositionGroupAt j (j.left x.point) ↔ s.IsSectionOfPoint x
  dichotomy (ξ : GeomPoint U) (s : Section ξ) :
    ((∃! x : RatPoint U, s.IsSectionOfPoint x) ∧ ¬ s.IsCuspidal j) ∨ ((∃! c : RatCusp j, s.IsInDecompositionGroupAt j c.1.point) ∧ ∀ x : RatPoint U, ¬ s.IsSectionOfPoint x)
  bijection (ξ : GeomPoint U) : ∃ e : RatPoint U ↪ Quot (Section.IsGeometricallyConjugate (ξ := ξ)),
    (∀ x s, e x = Quot.mk _ s ↔ s.IsSectionOfPoint x) ∧ ∀ s, Quot.mk _ s ∈ Set.range e ↔ ¬ s.IsCuspidal j
  cuspidal (ξ : GeomPoint U) (c : RatCusp j) : ∃ s : Section ξ, s.IsInDecompositionGroupAt j c.1.point
```

- **Open, C35041–83. A** requires an integral open U inside such a smooth proper X, with \(2<2g+\#\) missing geometric points. A nontrivial mathematical test is the thrice-punctured line. **B** decomposition is tested by valuations and centres, independently of being a point section. **C** repeats geometric basepoint, projection and equivalence. Every section must have a rational centre and unique closed-point/subgroup pair in the displayed relation. Interior membership iff point section. Exactly one interior point and no cusp, or exactly one rational cusp and no interior point. Injection onto the noncuspidal classes, with a section for each rational cusp. **D** no uniqueness of the section above a cusp. Cusp degree is a cardinal, so identifying it with the classical boundary uses finiteness for curves.
- **Birational, C35087–105. A** includes integrality and an embedding of closures, no genus inequality, hence test even the projective line. **B** continuous splitting acts correctly on constants. **C** surjective compatible projection, a unique closed centre and valuation subring satisfying the decomposition criterion per section, and a section with such a valuation for each rational point. **D** the claim reverses the point-to-section implication without claiming uniqueness of the splitting attached to a point.

### Additional anabelian statements

Here A/B specify the input and possible built-in conclusions. C/D specify the actual output and its limits. The extension’s hyperbolicity uses a surface presentation and cusp conjugacy (C29608–10). `IsCurve` demands geometric identification with the étale group and cusp information (C29715–19). C29764–77 distinguishes natural-density-one local realization plus some finite ramification from Dirichlet-density-one weights plus an odd prime with tests at every place over it, finite ramification and no finite constituents. The Weil and automorphic layer tests quantify over every prime and level. 

| C predicate | A / B | C / D |
|---|---|---|
| `ReciprocityLaw` 29779–97 | Hyperbolic extension over a number field. `HasWeilNumbers` uses semisimple characteristic-polynomial agreement and weight one, `MatchesForms` cofinite Frobenius (29748–54). | TFAE for curve, local curve, weights, Weil layers, automorphic layers. Every open subgroup realizes a level with layers for every ℓ. Density-one sufficiency permits refinements. Curves give all-place tests, all-prime finite ramification, no finite constituents, compatibility and matching forms per level. |
| `LawComplements` 31536–65 | Extension identification iff curve. Completion, type and hyperbolic inequality are themselves obligations. | Geometric points and realization, uniqueness up to iso when hyperbolic, covers, proper Jacobians and Tate objects, nonempty layers, equivariant linear comparison, embeddings detecting places and some positive-rank layers. No universal nonzero rank assertion. |
| `LocalLaw` 35422–33 | Finite extension of ℚₚ, odd p, g≥2, type (g,0), chosen embedding. | Curve **or graph of curves** iff weights 0/1 with both present on every R, iff allowed weights on all and weight 1 on some R. Disjoint cases, graph existence. |
| `LawWithoutRamification` 35587–91 | Hyperbolic. Still uses cofinite local or weight conditions. | TFAE with cofinite local realization and with cofinite weights plus one prime having no coinvariants at any level. |
| `OnePlaceCriterion` 35593–96 | Surface generators, hyperbolic inequality, Hodge–Tate plus realization at one place on RHS. | Existence of cusp data on each side. Two existential choices need not coincide. |
| `SmoothOrNodal` 35598–601 | Hyperbolic, Hodge–Tate, odd p, local Hodge–Tate and presence of weight one. | Curve iff non-nodal and separately iff no finite orbit. Dropping weight one changes the test. |
| `HodgeTateComplements` 35603–07 | Hyperbolic type. Levels for the empty-cusp replacement. | Every open subgroup has layers for all primes. Curve gives local Hodge–Tate and weight one for odd primes. |
| `BothCasesOccur` 29799–801 | For each hyperbolic (g,n), field existential. | Same-type geometric and non-geometric examples over a common field. |
| `EntirenessCriterion` 29919–31 | Hyperbolic, fixed-prime TFAE additionally needs admissibility. | Curve iff entire layers. With the extra input, full, partial and no-pole-at-two tests equivalent. Curve implies Hasse–Weil on layers. |
| `LObjectTheorem` 30121–33 | A character ε is produced for each prime. Values need actual Frobenius choices. | Frobenius existence, unique object for each ordering and φ, permutation values, cyclotomic identification only on curves. |
| `LObjectArtinValues` 30184–96 | Given object, lifts, finite quotient and matrix representation over a finite ℓ-adic extension. | Three cohomology polynomials per place and evaluation of the formal product. No automatic analytic continuation. |
| `LObjectEntirenessCriterion` 31613–28 | Requires the object package, ordered places and Frobenius choices. Layer calculation assumes eventual unramifiedness. | Eventual local numerator via inertia-degree substitutions. Both ε and cyclotomic curve criteria require p≠2. |
| `LGroupTheorem` 30455–61 | Drinfeld pairs compared by outer automorphism. Characteristic zero in the field part. | Rigidity of pair data, tripod equality and self-value, group theory at hyperbolic types, embeddings and Galois theory. |
| `CurvesAreParameters` 35706 | Given smooth curve over characteristic zero. | Produces `GivenCurve` data in that direction. |
| `SpectralDecomposition` 30738–40 and `MultiplicityOne` 35655–56 | g≥2, prime p, pro-surface P. Curve and P existence required in the former. | Decomposition and each-once statements **eventually** in k, no rate or all-level claim. |
| `IharaIsomorphism` 30345–62, 30478–85 | Nonempty closure embedding required, then every θ. Commutator closure, two-cycle, hexagon, profinite pentagon and generator actions define the pairs. Target subgroup fixed by equality to the Drinfeld-pair construction in `Out Tripod`. | Topological Galois isomorphism with graph prescribed by `IharaValue`, plus first-projection isomorphism onto admissible automorphisms for every hyperbolic type. A separate major claim. Identifying this particular GT presentation with a chosen literature presentation still needs comparison. |

[Challenge.lean L30478–30485](Challenge.lean#L30478)

```lean
structure IharaIsomorphism : Prop where
  nonempty : Nonempty (algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ)
  galoisGroup : ∀ θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ,
    ∃ (GT : Subgroup (Out Tripod)) (ι : AnabelianReciprocityLaw.GaloisGroup ℚ ≃ₜ* GT),
      GT = grothendieckTeichmuller ∧ ∀ σ t, IharaValue θ σ t ↔ ι σ = t
  projection : ∀ (g n : ℕ) (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ), 2 < 2 * g + n →
    ∃ (L : Subgroup (Out (ProSurface g n) × AnabelianReciprocityLaw.GaloisGroup ℚ)) (𝒢 : Subgroup (Out (ProSurface g n)))
      (p : L ≃ₜ* 𝒢), L = lGroup g n θ ∧ 𝒢 = admissible g n ∧ ∀ x, (p x).val = x.val.fst
```

### Pro-p and tower statements

[Challenge.lean L36104–36106](Challenge.lean#L36104)

```lean
def IsGeometric : Prop :=
  (∀ᶠ v in cofinite, IsUnramifiedAt X v) ∧ ∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal →
    ∃ θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K), IsCurveAlong p X θ
```

- **A/B** `ProPLawAtEveryPrime` and `CurvesAreGeometric` C37110–12, 36108–10 require a pro-surface group, g≥2. The displayed geometric premise already demands local curves at **every** place over p. **C/D** both directions, plus C37710–12 demands for every K,p,g in range a geometric example and an everywhere unramified non-geometric one. Thus an unramifiedness-only inference would contradict this package.
- **A/B** `ProPLawWithCuspsAtEveryPrime` and `PuncturedCurvesAreGeometric` C36425–48, 37205–07 use the corresponding local realizations with cusp data for pro-hyperbolic groups. **C/D** two directions, `PuncturedCurveIsUnique` up to isomorphism and `BothCasesOccurWithCusps` over **some** common number field per p,g,n, including the everywhere unramified negative case (C36450–57).
- **A/B** `ClosedProPReciprocityAtEveryPrime` C37132–36 needs empty cusp groups and pro-surface type. `ProPReciprocityAtEveryPrime` C37127–30 assumes pro-hyperbolicity. **C/D** each gives equivalences to Weil and automorphic layers and uniqueness up to isomorphism. The separate `CurveIsUnique` C37026–29 explicitly excludes p=2. `CurveIsUniqueUpToUniqueIso` C37186–89 has uniqueness **respecting given identifications**. It does not imply trivial curve automorphisms.
- **A/B** `EigenformsAreCurves` and `AsymmetricEigenformsAreCurves` C37059–65, 37089–95 require a full cyclotomic ρ and \(p≥4g-1\), respectively g≥2 and g≥3. **C/D** normalized towers and curves with prescribed Tate module, respectively asymmetric towers and the prescribed asymmetric curves, produce each other. Isomorphism iff isomorphism for produced pairs.

**Tower dictionary.** C36265–79 makes character, invariants, deck, base, abelian and congruence tests part of integrality. C36697–707 builds conditions including trace compatibility into the eigenform input. Calling any classical eigenform an input without those checks would beg a question. In this table H abbreviates g≥2 and prime \(p≥4g-1\), H′ strengthens g to ≥3. Number-field rows with fixed ρ and ι use the full cyclotomic representation and coefficient equivalence where specified in the quoted declarations.

| Tower predicate, C | A / B premise | C / D actual demand |
|---|---|---|
| `MetabelianTheorem` 36304–11 | H, level one lying over ρ | All lifts integral. Integral unimodular family gives agreeing lift unique up to iso and irreducibility for open-kernel nontrivial characters. |
| `LiftingTheorem` 36313–21 | H, k≥2, lies over ρ | All lifts integral. Integral family gives lift unique up to iso for generic twist matching, generic irreducibility on covers. |
| `LimitTheorem` 36332–37 | Prime, profinite base, chain or extension | Each extension admits a chain and cone. Each chain has such an extension with comparison isomorphism respecting levels. No uniqueness of the comparison specified. |
| `OuterActionTheorem` 36529–32 | g≥2 | Extension description for surface and derived quotients k≥2. |
| `ExampleTheorem` 36534–37 | g≥2 | Some profinite base and full representation, extension and liftable levels for each k≥1. |
| `EigenformTheorem` 36776–84 | H, k≥1, lies over ρ, eigenform | Lift up to twist unique up to iso. Generic length one, at k=1 all kernel-nontrivial types. |
| `AutomorphyTheorem` 36786–93 | H, supplied lift | Exact matching eigenform iff unimodular and Weil at level one, iff Weil for k≥2. |
| `DeterminationTheorem` 36795–803 | H, two towers, extension test at induction step | Injective surjection initially and compatible next-level map. No free step for arbitrary identifications. |
| `TowerTheorem` 36805–13 | H | Cone matching up to twist, normalized realization iff lies over ρ with unimodular family and Weil layers, iso detection for normalized limits. |
| `CurveTheorem` 36815–21 | H, type (g,0) curve | Quotient exists. Matching cyclotomic quotient has normalized tower limit. |
| `DeRhamCriterion` 36553–65 | Continuous ℚₚ representation, prime and ι. Weight-one condition on dual includes geometric, pure and conditional weights 0/1. | Weil numbers iff characteristic polynomials agree for all σ with product from irreducible constituents of this kind. Does not assert splitting of the original representation. |
| `FullCurveTheorem` 36839–42 | Every K, g≥2, p≥5 | Curve, quotient and full representation lying underneath. |
| `MultiplierTheorem` 36844–47 | g≥2, curve quotient over ρ | Cyclotomic multiplier required as output. |
| `TowerExistenceTheorem` 36849–52 | H | Coefficient equivalence exists and some cyclotomic ρ works for all ι with normalized towers. |
| `NormalisationTheorem` 36885–93 | H′, multiplier with infinite-order value, asymmetric level, integrality, nonzero weights, generic twist and exact transition compatibility | Agreement at every level. No normalization without the compatibility condition. |
| `NormalisationExampleTheorem` 36954–65 | H′ | Examples of this pattern over an existential profinite group. |
| `ExactMatchingTheorem` 36915–23 | H′, asymmetric tower | Normalized and exact matching at every level for each cone. Open-in-kernel normal subgroups descend to a level. |
| `ExactTowerTheorem` 36925–33 | H′ | Limits exist and detect asymmetry. Asymmetric realization iff asymmetric over ρ with unimodular family and Weil layers. Iso detection. |
| `ExactCurveTheorem` 36935–41 | H′, asymmetric quotient over ρ from a type (g,0) curve | Limit tower and isomorphism to towers from such quotients of the same extension. |
| `AsymmetricCurveTheorem` 36981–85 and `AsymmetricTowerTheorem` 36987–91 | H′ | For every K there is a number field L with a K-algebra structure giving the example. The tower clause also requires existence of the coefficient equivalence. Do not fix an arbitrary full ρ. |


## 6 · Hasse–Weil, one conjunct at a time

[Challenge.lean L37692–37697](Challenge.lean#L37692)

```lean
theorem hasse_weil_smooth_proper : (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Field.HasseWeilSerre ε rec F) ∧ MainClauses.ArithmeticGeometry.Projector.Result ∧
    (MainClauses.ArithmeticGeometry.Chow.MotiveResult ∧ MainClauses.ArithmeticGeometry.Chow.TensorResult) ∧
    (MainClauses.ArithmeticGeometry.Proper.GoodReduction ∧
      MainClauses.ArithmeticGeometry.Complete.Result ∧ MainClauses.ArithmeticGeometry.ProperChow.Result ∧ MainClauses.ArithmeticGeometry.FiniteType.Whole) ∧
    ∀ (k : CharactersWithLocalConditions.Fld) (X : AlgebraicGeometry.Scheme.{0}) (f : X ⟶ AlgebraicGeometry.Spec (.of k)) (d : ℕ),
      ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d (CategoryTheory.Limits.pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) := sorry
```

**A.** Check projective space and the point over ℚ in the intended interpretation. They should have H⁰, and a projective line should have H² with eigenvalue q. These are sanity tests, no new Lean instance claims. `IsVariety` is **projective**. A separate predicate truly says **proper**. C26111 includes the implication from the former to the latter. The local correspondence guard of the first branch needs `words` as in §4.

[Challenge.lean L9620–9622](Challenge.lean#L9620)

```lean
def IsVariety (d : ℕ) {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) : Prop :=
  SmoothOfRelativeDimension d f ∧ ∃ (n : ℕ) (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
    IsClosedImmersion e ∧ e ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = f
```
[Challenge.lean L26086–26086](Challenge.lean#L26086)

```lean
def IsSmoothProper (d : ℕ) {X S : Scheme.{0}} (f : X ⟶ S) : Prop := SmoothOfRelativeDimension d f ∧ IsProper f
```

**B.** There is a concrete cohomology construction. The path goes through constant sheaves C6810, Ext C7267, torsion C7488, compatible reductions C7491–94, tensor with ℚℓ and pullback C7510–14, base change and a basis C9685–88. It is not enough to pick a convenient array of Euler factors.

[Challenge.lean L7267–7267](Challenge.lean#L7267)

```lean
abbrev ConstantSheafCohomology (X : SmallScheme₂) (M : ModuleCat.{0} Λ) (i : ℕ) : Type := Ext (one Λ X) ((cst Λ X).obj M) i
```
[Challenge.lean L7493–7494](Challenge.lean#L7493)

```lean
def IntegralAdicCohomology (X : SmallScheme₂) (i : ℕ) : Submodule ℤ_[l] (∀ n, TorsionEtaleCohomology l X n i) where
  carrier := {x | ∀ n m (h : m ≤ n), red X h i (x n) = x m}
```
[Challenge.lean L7510–7514](Challenge.lean#L7510)

```lean
abbrev RationalAdicCohomology (X : SmallScheme₂) (i : ℕ) : Type := ℚ_[l] ⊗[ℤ_[l]] IntegralAdicCohomology l X i

def W : UnitarySimilitudeShimura.Coh l where
  H X i := ModuleCat.of ℚ_[l] (RationalAdicCohomology l X i)
  pull f i := (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull f (Zn l n) i).baseChange ℚ_[l]
```
[Challenge.lean L9685–9688](Challenge.lean#L9685)

```lean
def IsCohomology {ℓ r : ℕ} [Fact ℓ.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (i : ℕ)
    (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∃ b : Module.Basis (Fin r) ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap K Ω)) i), ∀ g : Gal(Ω/K), (ρ g).val =
    (LinearMap.toMatrix b b ((EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
```

**C.** For general smooth proper objects C26711–13 requires existence at each prime and rank agreement for every realization. For projective objects C24198–200 does this with continuity and polynomials. There is a weak auxiliary purity test, `∃ᶠ` in the cofinite filter means infinitely many, not all but finitely many. It occurs as **output** in C24259 and **input** in C24285. C24203 independently demands exact absolute values at every good place in the projective system. At i>2d, zero rank is specifically required. The polynomial matching tests exclude residue characteristic ℓ where stated. Tests of counts at m=0 quantify over fields of cardinality 1 and therefore impose no requirement (C9773–74).

[Challenge.lean L24164–24169](Challenge.lean#L24164)

```lean
def IsPure : Prop :=
  ∃ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
    ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      ∀ α, (ρ g⁻¹).val.charpoly.IsRoot α → ‖ι α‖ ^ 2 = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ w

def IsTateMultiplicity (m : ℕ) : Prop := (Odd w → m = 0) ∧ ∀ j : ℤ, w = 2 * j → Occurs ρ (tateCharacter F ℓ j) m
```

**D.** The following nine entries cover C37692–97. The first is expanded immediately below. Analytic continuation, functional equations and zero location are stronger than mere existence of a zeta function.

| Conjunct | A / B inputs | C / D content |
|---|---|---|
| 1. `Field.HasseWeilSerre` C24290–91 | Every number field under local data, smooth projective | Single b,P system then a family, factors and m in every degree. |
| 2. `Projector.Result` C25858–64 | `Words`, Weil cohomology of W, trace map, duality, traces. Finite linear combination of given correspondences idempotent on one realization. | Automorphic motive for its realizations with twists. No generation of arbitrary invariant classes asserted. |
| 3. `Chow.MotiveResult` C25906, 25998–26007, 26040–68 | Ring result (examples, composition, polynomials, lifting), laws, pushforward and roofs. Morphisms use specified algebraic families. | Homological motive realizations, idempotent completion, functors, automorphy. An algebraicity input cannot imply surjectivity onto every cohomological class. |
| 4. `Chow.TensorResult` C26430–33 | Künneth and category data for char-zero coefficients | Preadditive, linear, monoidal, binary biproduct, symmetric, tensor identifications. Existence of motive construction over number fields, unique reciprocity with coefficient field and embedding specified. |
| 5. `Proper.GoodReduction` C26711–13, 26760–67 | Number-field model k, smooth proper all i | b and vanishing above 2d, A,U,D,m with Galois and analytic system outside S. Every excluded place is bad. This does not require excluding every bad place. |
| 6. `Complete.Result` C26872–85 | Endomorphisms and traces, projector traces and duality over arbitrary number fields. Local data for subsequent obligations. | Projector and ordinary endomorphisms, motives, twists, Tate-twist subquotients, good reduction, charts and cohomology transport. **One** finite S before ∀i. C26724–34 gives all-v Euler polynomial and equation, pure predetermined P and Satake outside S, Galois-side compatibility and descent. |
| 7. `ProperChow.Result` C26957–59 | Duality, examples, motive, roofs, traces, motives, endomorphisms | Additional projector traces and complete duality, guarded endomorphism, motive, twist, subquotient and good-reduction clauses. Read the shared obligations once, without counting independent confirmations. |
| 8. `FiniteType.Whole` C35171, 35204–22, 35241–45, 35293–35321 | Separated finite type and an open U for the relative cohomology construction. Properness and a preserving endomorphism in the trace test. | Words, matrix existence, continuity, finite exceptional set, unique weight filtration with pure quotient systems and constituents, geometric results, compactifications including equivariant ones, traces and guarded isotypic parts. C35309–18 tests idempotents preserving U, characteristic-polynomial multiplicities, degree ranges and alternating sums by embedding. No smooth-pure assertion about all mixed cohomology. |
| 9. Final pullback C37696–97 | Model `k : Fld`, no explicit `[NumberField k]` here. Starts from `IsVariety`. | Preserves that projective predicate and d over Qb. No L-function conclusion in this conjunct. |

### Full first branch

[Challenge.lean L24290–24291](Challenge.lean#L24290)

```lean
def HasseWeilSerre : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∃ b P, IsWeilSystem d f b P ∧
  ∀ i, ∃ (ψ : Fam F (b i)) (D : Factors F) (m : ℕ), IsLFunctionOfCohomology ε rec ψ D m d f (P i) i
```

1. **Weil system C24196–214.** Cofinite good reduction. For each ℓ and i actual representations exist, all with the prescribed ranks, continuous and with common integral P at good v away from ℓ. Vanishing above 2d, monicity, degree, purity and duality \(α\mapsto q^d/α\) at good primes. Point counts for each local model over residue extensions, existence of an integral model, and eventual trace and count identities for each such model. The arithmetic Frobenius condition is followed by the inverse power \(g^{-m}\).
2. **Cohomological L-function C24268–78.** Main analytic and automorphic package plus Galois package for every realization. Every v has monic integral Q with inverse Euler factor \(\prod(1-αq^{-s})\), squared absolute values \(q^j\) for some \(j≤i\) per root, Q=P at good v. Good places demand unramified Satake with degree −1 convention. Completed equation has sign ±1 and reflection \(s\mapsto i+1-s\). Hodge comparison for every qualifying immersion and embedding. Model descent gives further local data. C23955–58 also requires nonempty closure and coefficient isomorphisms before comparing every realization.
3. **Main C24241–45 and C24158–62, 24175–81.** Algebraic isobaric at exponent −w/2, inverse factors and ε agreement (the latter when `a.c = 1`), existence of completion, zero line \((w+1)/2\), conductor and local root-number identity. C9833–36 sets positive conductor, unit root number, entire completed numerator, conjugated reflection, gamma factors and paired pole denominators on Re s>1. The analytic test requires order and strip conditions, a holomorphic numerator with no right-half zeros beyond 1/2 after shift, Euler product divided by the stated pole power, Lindelöf and a Selberg witness with matching degree, gamma and conductor. Thus RH is **inside the demanded output**. An argument starting with `IsCompleted` already has it.
4. **Galois side C24249–64.** Geometric and frequent purity, matching iff iso among isobaric families, irreducible iff cuspidal realization, characterization of factors, Tate multiplicity and chart models. Compatibility includes exact matching, Serre factors, existence and identification of Frobenius semisimplification for given WD data, purity at degree −1 and Artin conductor agreement. C24169 sets odd multiplicity zero and even multiplicity by occurrence of a Tate character. The predicate says nothing about producing a cycle from an invariant vector.
5. **Hodge caveat.** C23412–27 uses the coordinate cone and C20026 de Rham classes. Its Betti number is a complex finrank there. Finite dimensionality, span, dimension sum and symmetry of pieces plus C24275–76 compatibility are substantial, yet a comparison with classical singular rational cohomology and the rational cycle-class surjectivity statement would be additional theorems.

[Challenge.lean L24271–24276](Challenge.lean#L24271)

```lean
  euler (v) : ∃ Q : Polynomial ℤ, Q.Monic ∧ (∀ s, D.linv v s = ((Q.aroots ℂ).map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod) ∧
    (∀ α ∈ Q.aroots ℂ, ∃ j ≤ i, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j) ∧ (HasGoodReduction d f v → Q = P v)
  satake (v) : HasGoodReduction d f v → (ψ.fin v).Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ((ψ.fin v).ρ Φ).charpoly.roots = (P v).aroots ℂ
  equation : ∃ C η Λ, IsCompleted D i (Multiset.replicate m 0) C η Λ ∧ (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (i + 1 - s)
  hodge (n : ℕ) (e : X ⟶ Space F n) (τ) : IsClosedImmersion e → e ≫ Space.π F n = f →
    Hodge.HasHodgeDecomposition (Hodge.cone e τ) i ∧ r = Hodge.betti (Hodge.cone e τ) i ∧ D.hodge τ = Hodge.hodgeTypes (Hodge.cone e τ) i
```


## 7 · Remaining headline ledger and false friends

The five wrappers C37730–38 reuse types. `ramanujan` takes the Ramanujan–Selberg bundle. `riemannForMotives` combines purity, Galois-to-automorphic and Hasse–Weil. `automorphyOfMotives` takes the last two. `grandRiemann` pairs the two RH bundles. `eigenvalueOneQuarter` pairs the quarter and Artin-type bundles. **A–D** are inherited conjunct by conjunct. These are separate proof obligations in the comparator. They add no new mathematical quantifier.

### Arithmetic and analytic tests

| C target | A / B | C / D |
|---|---|---|
| `words` 37621–25 | Existence, uniqueness and compatibility are obligations. C22741–86 requires `rec'` to work, field, parameter and component dictionaries, multiplicities, norm powers and temperedness. | LLC, completed data, extensions, dictionaries, multiplicity one, choices, Flath, Deligne, period rings and Fontaine, all-field applications/weights/places, WD/de Rham/ring comparisons, existence and Frobenius. Unit implies temperedness here too. Using this entire conjunction as a neutral background axiom would assume serious results. |
| `cusp_forms_are_covers` 37627–28 | Positive rank. C15347–51 requires an equipped large world and an absolute cover. C23272–75 shows the shape of an existence obligation. | Labels nonempty, then every labeling has continuous unitary realization with cofinite Frobenius and irreducibility by invariant subspaces. C32677–81 separately owes positive-rank cusps with each real central exponent. The everywhere predicate has additional comparison premises. |
| `cusp_forms_equiv_irreducible_representations` 37650–56 | C21351–53 includes a bijection in `IsModel`. The uniqueness clause comparing two models already assumes models. C23272 `Carries` includes a compact datum. | WD, groups, Borel–Jacquet compatibility, comparisons, free and uniqueness, same/isogenous over ℚ, weak automorphy iff representable under equipment, claims and nonemptiness, foundations, lifts, extensions, unique Artin P and two good-object clauses. No bare equivalence to all abstract representations. |
| `ramanujan_selberg` 37630–32 | Unitary **cuspidal** π, `words` guard. C31430 demands examples in positive rank for embeddings, C31131–32 also requires eigenforms. | C23632 tempered π, tempered local family when matched and norm one for every supplied Satake entry. C4274–75 forces imaginary Maass parameters and \((n^3-n)/24\), exactly 1/4 at n=2. C31131–32 covers Selberg, hyperbolic, Hecke and rational levels N>0. No arbitrary nonunitary bound. |
| `riemann_hypothesis_standard_and_pairs` 37634–37 | C23636–39 positive summand counts, isobaric sums and tensor-family test. The final Mathlib conjunct has no premise. | Pole multiplicities from absolute twists and contragredient pairs. Includes other normalization, growth, orders and factor clauses. Pairs here are **tensor L-functions**, unrelated to pairs of zero ordinates. |
| `base_change_induction_strong_artin` 37639–41 | C23641–49 any number field K over F, no solvability premise. Continuous complex representations, e.g. trivial rank one. | Restriction preserves rank, induction multiplies by degree, isobaric output for each, Artin correspondence and cuspidality iff irreducible, conjugacy, RH for positive rank with invariants counted, converse via archimedean restriction on the complex subgroup (C8720–21). Extension, cyclic descent, Clifford and twists are separate. |
| `purity_and_riemann_hypothesis` 37643–45 | C18669–78 bundles basics, purity, RH, pieces, equation, continuation and coefficients. **C7688–700 already assumes** continuity, good polynomials over a number field, integral coefficients and all-embedding purity away from S. | C7701–24 inertia-invariant charpolys, shifted completion and zeros, odd m=0 and even filtration count. Product **omits v over ℓ** with a bounded β correction at ℓ. This clause alone does not identify β place by place. Read C22436ff and C24284–85 separately. |
| `eigenvalue_one_quarter_implies_artin` 37647–48 | C30759–67 assumes eigenform/representation data, C31070–74 uses the stated level, parity and nonzero condition for integrality. | Unique up to conjugation, fibre and converse in rank two, Artin and conductor tests, cyclotomic integrality for the specified eigenvalues and converse with complex-conjugation determinant condition. No rank-free inference from an eigenvalue. |
| `galois_to_automorphic` 37661–62 | Local data and geometric input. C24287–88 insists on algebraic isobaric realization. | Matching iff iso among isobaric families, irreducible gives some weight under the frequent test. Also compatibility and Tate-twist subquotients. Does not treat arbitrary discontinuous representations. |
| `automorphic_to_galois` 37672–75 | C8796–98, 8833–34, 23577 use WD and archimedean families realized by isobaric sums and quotients. C23721–29 needs algebraicity in the forward construction. | Geometric semisimple output and converse for semisimple geometric input, uniqueness up to C9167–68 or conjugacy, cuspidality iff irreducibility, plus conditional local matching, rationality, conjugates and crystalline clauses. No all-Maass ℓ-adic realization. |
| `arithmetic_representations_de_rham` 37677–79 | C8549–64 requires continuous, unramified off finite S with prescribed inverse Frobenius polynomials, integral coefficients, a single natural weight under **every** complex embedding and invariant complements. Trivial rank one passes these input tests. | De Rham conclusion, plus separate Fontaine–Mazur and dictionary clauses. Stable complements are a semisimplicity hypothesis. Merely being finitely ramified would not suffice for this deduction. |
| `weight_monodromy_theorem` 37681–82 | C26088–111 smooth proper over finite local extensions and global models. C25628–44 additionally tests positive rank, irreducibility or frequent equal norms in the geometric case, arithmetic with de Rham or semisimplicity in another. | C9665–69 positive degree, nilpotent, exponential, commutation and purity. Away from p, p-adic Jannsen with subgroup semistability, and global all-place versions. C25644 demands weight-space spanning and bijections by powers of N. Do not merge the guards. |
| `artin_type_implies_artin` 37684 | C9989 has unitarity and triviality on a finite-field-extension subgroup already. C23613–16 transports continuous complex representations. C6536–44 needs finite ramification and **finite inertia image above ℓ**. | C22706–14, 22724 genuine analytic Artin formulation with conductor, ε, completion, zero line and Euler numerator divided by the invariants pole. Finite image is a separate ℓ-adic conclusion. No inference from a weight label alone. |
| `weights_zero_one_iff_abelian_varieties` 37686–90 | Proper geometrically integral group object C19092–96. C19287–302 requires semisimplicity and cofinite weight-one Weil polynomials on one side. C29367–70 requires geometric irreducible and specified weights on the other branch. | Sum of constituents, uniqueness to isogeny/permutation, pair/form bijection modulo cofinite equality, index, rank, real trace and Lie dimensions (C19316–41). Alternatives in C29368–70 are finite, finite after twisting, or dual constituent. C24540–48 matches dual Tate data, with a conditional semisimplicity step. |
| `riemann_hypothesis_automorphic_and_sato_tate` 37664–70 | Analytic lifts and orders plus joint and group comparisons guarded in part by §4’s datum. C24297–301 separately covers geometric ρ, projective cohomology and algebraic isobaric families. | C6582–88, 6603–19 constructs the cyclotomic-slice algebraic group by polynomial vanishing, maximal compact existence and conjugacy, unitary Frobenius classes and natural means against continuous class functions. Automorphic K is existential closed unitary with roots divided by norm cofinally. No specified SU(2) law without group identification. |
| `p_curvature_theorem` 37725–28 | C35887–92 smooth integral characteristic-zero base with finite locally free bundle, connection and reduction predicate. Trivial connection is a test. | Vanishing iff trivialization on a finite étale surjection, plus differential Galois minimality C35962–66, function-field, coordinate, line C36051ff, scalar and independence clauses. No arithmetic enumeration algorithm. |
| `periodRings` 37757 | C27256–60 at each prime, supplied representation for functorial statements. | Envelope, universal, laws, crystalline, constants, regularity, admissibility, coefficients and WD. Filtration assumes de Rham, weak admissibility and full faithfulness assume semistability. |

### Specific searches with positive controls

[Pattern log](topic_scan.json) gives all expressions, matching source lines, named comparator hits and closure hits. A negative here means no formulation identified in these targets after signature review and this search. It is not an impossibility result for consequences or an assertion about every repository file.

- **Tate.** There is a Tate endomorphism assertion C19254–63. Existence of Tate modules and semisimplicity are also required here. The commutant inclusion below plus §6’s pole formula do not assert the full higher-codimension cycle conjecture.
- **BSD and Gross–Zagier.** C29356–61 and C29384–85 provide the abelian variety Euler product, conductor, holomorphic completion, reflection and zeros on Re s=1. C18899–901 includes a height limit. No equation of analytic order with Mordell–Weil rank, leading term with regulator and arithmetic factors, or derivative with Heegner height was found. **Hodge** has the decomposition described in §6. **Deligne** includes local constants, reciprocity normalization, Haar mass and Frobenius convention C19589–93 and Weil bounds C24203. The many `WeilDeligne` strings do not give a general special-values conjecture.
- **Langlands–Tunnell.** No named solvable rank-two theorem. C23645–49 specializes to its automorphic direction for continuous irreducible two-dimensional complex input. Comparing with a particular weight-one newform convention also needs the parity, conductor and classical-form dictionary (C30759–67, 31070–74). No extra named theorem is counted.
- **Dirichlet and prime number theorems.** Character occurrences include oldforms and systems (C20496, 24957–58). No separately named Dirichlet progression theorem. C13727–29 is a smooth logarithmic prime limit, with an instance guarded by charged-bit models with swaps at C15194. C19933–39 is stronger in a different direction. Prime ideals are weighted by log norm, the error constant is implicit. Test d=1 with the trivial representation in its second clause to get main term x when the predicate is available. C25347–50, 25421, 33193 and 33602–10 also have pole-weighted main terms and logarithmic means. C33608 asks for infinitely many zeros for positive m. No assertion of simple zeros or independence.
- **Pair correlation, LI, Katz–Sarnak.** No normalized two-level statistic, family conductor limit or rational relation test located. `PairsSpan` (C19021) and `GrandRiemannPairs` (C37636) do not supply them. No named Stark or Hilbert 12 conclusion detected either.

[Challenge.lean L19259–19263](Challenge.lean#L19259)

```lean
    TateModule A ρ → ρ.IsSemisimpleRepresentation
  tate {ℓ} [Fact ℓ.Prime] {n} {ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])} (S : TateModule A ρ) (u) :
    (∀ σ, Commute (ρ σ) u) → u ∈ Submodule.span ℚ_[ℓ] {f | ∃ φ, IsMonHom φ ∧ S.Induces S φ f}

def CitedAbelianVarietyFacts : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K), A.CitedProperties
```
[Challenge.lean L19933–19939](Challenge.lean#L19933)

```lean
def PrimeSum (a : Pl K → ℂ) (M : ℝ → ℂ) : Prop :=
  (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, a v * Real.log (q v)) - M x) =O[atTop] fun x => √x * Real.log x ^ 2

def Equidistributed {Γ : Type} [Group Γ] [TopologicalSpace Γ] (g : Pl K → Γ) : Prop :=
  (∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : Γ → ℂ), Continuous f → (∀ x y, f (x * y * x⁻¹) = f y) →
    Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, f (g v)) / {v : Pl K | q v ≤ x}.ncard) atTop (𝓝 (∫ x, f x ∂μ))) ∧
  ∀ (d : ℕ) (r : Γ →ₜ* GL (Fin d) ℂ), PrimeSum (fun v => (r (g v)).val.trace) fun x => (fixedDim fun y => (r y).val : ℕ) * x
```
[Challenge.lean L23645–23649](Challenge.lean#L23645)

```lean
def StrongArtin : Prop := ∀ n : ℕ,
  (∀ r : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ, Continuous r → (∃ ψ : Fam F n, ψ.Gal r) ∧ ∀ ψ : Fam F n, ψ.Gal r → Isobaric rec ψ {0} ∧ (ψ.Cuspidal rec ↔ IsIrreducible r) ∧
    (∀ r' : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ, Continuous r' → (ψ.Gal r' ↔ ∃ a, ∀ g, r g * a = a * r' g)) ∧
    (0 < n → Riemann ε ψ (Multiset.replicate (Module.finrank ℂ (Artin.invariants ((Units.coeHom _).comp r))) 0))) ∧
  ∀ ψ : Fam F n, Isobaric rec ψ {0} → ((∃ r, ψ.Gal r ∧ Continuous r) ↔ ∀ τ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ), x.1.val = z → ψ.inf τ x = 1)
```

The two remaining structural `Results` roots, C37753 and C37755, are audited in §8. Together with §§4–6, C37770–75 and the five aliases this covers the 29.


## 8 · What the engine actually supplies

A source expression illustrates a proposed proof route. Only a successful proof check of the relevant statements would justify using its conclusions.

**1. Seed and volumes.** In S [PlanarCrossing/Defs](evidence/src/GaussianModel/Foundations/PlanarCrossing/Defs.lean) 28–39 and [Main](evidence/src/GaussianModel/Foundations/PlanarCrossing/Main.lean) 17–20 the polarity is crucial.

[Defs.lean L34–39](evidence/src/GaussianModel/Foundations/PlanarCrossing/Defs.lean#L34)

```lean
def CrossingBuilt : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
    (𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ 𝓕, IsThin δ k F) ∧
    ofInt ℚ (crossing (2 ^ k)) ∈ nearSpan ℚ (2 ^ (-(C * k))) 𝓕

def Claim : Prop := ¬ CrossingBuilt
```

Negating the quantifiers gives *some* δ>0 and C with arbitrarily late failures. It gives neither a numerical δ nor failures at every sufficiently large k. The quantification over C in the positive statement is unrestricted. S [Cube/Volumes/Defs](evidence/src/GaussianModel/Foundations/Cube/Volumes/Defs.lean) 40–56 specifies tails, an integral, mean comparison, agreement on short full matrices and a limit. [Main](evidence/src/GaussianModel/Foundations/Cube/Volumes/Main.lean) 145–51 takes a complexity measure family, and even handles the case of **no** coefficients with that U and N by contradiction under the later guards.

[Defs.lean L52–56](evidence/src/GaussianModel/Foundations/Cube/Volumes/Defs.lean#L52)

```lean
def HasVolumes : Prop :=
  ∀ (U : Ultrafilter ℕ) (N : ℕ → ℕ), ∃ C D : ℝ, 0 < D ∧
    ∀ (A : Type) [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s]
      (P : Type) [Fintype P] (v : P → AbsoluteValue K ℝ), Φ.U = U → Φ.N = N → Φ.Covers v →
      (∃ l : ℕ, Fintype.card s = 4 ^ l) → Nonempty (Volumes s Φ v C D)
```
[RiemannHypothesis.lean L14–18](evidence/src/GaussianModel/Foundations/Assembly/RiemannHypothesis.lean#L14)

```lean
instance : FirstChargedBitModelsExist := Cube.initialChargedBitModelsExist_of_seedClaim Seed.claim

instance : CurvesHaveGraphs := ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

theorem Join.weilBound (K : Type) [Field K] [NumberField K] : WeilBound K := Theta.weilBound K
```

**2. Where quantitative data disappear.** S [Theta/Main](evidence/src/GaussianModel/Foundations/Theta/Main.lean) 16–23 chooses c from eventual existence, then a limit along an ultrafilter. A property on an ultrafilter-large set has no chosen least threshold and need not hold eventually in the original order. A compactness proof does not by itself prove that a computable rate is impossible. Lines 46–49 invoke `CodesGiveWeil`, so the displayed fragment is conditional on that class. S [Hecke/Defs](evidence/src/GaussianModel/Foundations/Hecke/Defs.lean) 12–15 is a **one-sided** estimate on a selected test for each character and ε. It does not give the estimate for arbitrary oscillatory tests.

[Main.lean L20–23](evidence/src/GaussianModel/Foundations/Theta/Main.lean#L20)

```lean
  have := Marks.marksSeparate 𝓜 B H
  obtain ⟨c, h, p⟩ := ((exists_faithful B n e).and (eventually_ge_atTop 1)).exists
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out _ (fun _ => L) c (Ultrafilter.of_le atTop) fun n => one_pos.trans_le (p n)
  exact ⟨c, L', _, Λ, h Λ⟩
```
[Defs.lean L12–15](evidence/src/GaussianModel/Foundations/Hecke/Defs.lean#L12)

```lean
def WeilBound : Prop := ∀ (χ : Class K →ₜ* Circle) (ε : ℝ), 0 < ε → ∃ f : Class K → ℝ,
  Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧ (∀ u, f u ≠ 0 → ‖(χ u : ℂ) - 1‖ < ε ∧ |pos u| < ε) ∧
    ∃ C y : ℝ, ∀ z, y ≤ pos z → ∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹) ≤
      Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2)
```

**3. Points and zeros, C37753. A** C19015–26 requires the listed world, field, sheaf, place and flow data. The reverse direction adds characteristic zero and `Hard`. C19039–42 owes an actual hard example. C18901 requires H¹ existence in the rational-points package. **B** C18967 defines a rank of a span of vectors obeying a character equation. Equality to an analytic order is an output C19010. **C** pair spanning, duality, multiplicities and quaternionic cup conditions need their stated objects. No distinctness of frequencies is required. **D** this is a spectral multiplicity assertion. The CAT(0) identity and midpoint inequality in S [Basic](evidence/src/ForMathlib/CatZeroCone/Basic.lean) 21–26 have no statistic of gaps.

[Challenge.lean L18967–18967](Challenge.lean#L18967)

```lean
def eigen (s : ℂ) : Cardinal := Module.rank ℂ (Submodule.span ℂ {v : H | ∀ z, √(Z.exp z) • h.U z v = Complex.exp (s * Z.pos z) • v})
```
[Challenge.lean L19008–19011](Challenge.lean#L19008)

```lean
structure ZerosArePoints₂ : Prop where
  eq {π m} : HasOrder N π m → h.mult π = m
  zeta (s) : h.eigen s = analyticOrderNatAt completedRiemannZeta s
  quaternions {ω ε} : h.IsCup ω ε → ∃ J : H ≃ₗᵢ⋆[ℂ] H, (∀ u v, ω u v = ⟪J u, v⟫_ℂ) ∧ ∀ u, J (J u) = -u
```
[Basic.lean L21–26](evidence/src/ForMathlib/CatZeroCone/Basic.lean#L21)

```lean
class CatZeroCone (X : Type*) extends
    MetricSpace X, CompleteSpace X, Zero X, MulAction ℝ≥0 X, Inner ℝ X, ConeAdd X where
  inner_eq : ∀ x y : X, ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2
  inner_smul_left : ∀ (a : ℝ≥0) (x y : X), ⟪a • x, y⟫ = a * ⟪x, y⟫
  dist_midpoint_sq_le : ∀ w x y : X, dist w ((2⁻¹ : ℝ≥0) • (x ∔ y)) ^ 2 ≤
    (dist w x ^ 2 + dist w y ^ 2) / 2 - dist x y ^ 2 / 4
```

**4. Shtukas, C37755. A** C37222–23 owes noises, a base, sites and a heighted place system, membership, scaling, realization, a Lang theorem and positivity. The root also requires κ’s specification and a non-bottom thin filter for every base. **B** C27550 and 28684–89 demand a nontrivial finite-dimensional semisimple number-field representation with cofinite **integral** traces of prescribed growth for every Frobenius choice. These are real restrictions. **C** C28665–82 asks for low lattices, scale agreement, fibre lattices, two bounded conjugations, short vectors, uniqueness in the generic comparison and algebra/trace compatibility. C28577–80 scaling is for good primes under visibility, height and support conditions. **D** C28275–83 spreads a flag over a frame, then moves the tensor along a residue equivalence. C13673–86 and 14047–60 use `Maass.Legs` for cover points, periods and primes over p. C26139 defines a dense-open scheme modification in another context. I found no identification with a moduli stack of moving Hecke modifications with fusion. That identification is a proposed research step everywhere below.

[Challenge.lean L28282–28283](Challenge.lean#L28282)

```lean
def shtuka (s : ℝ) : W.Boxes R O := fun n t =>
  W.move (Shtuka.resEquiv n (TensorProduct.rid R O)) (V.tensor W s (W.β R) n t)
```
[Challenge.lean L28684–28689](Challenge.lean#L28684)

```lean
def RepresentationHasShtuka : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V]
    [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (C θ : ℝ), IsNumberFieldGaloisRepresentation ρ → ρ.IsSemisimpleRepresentation → 0 ≤ θ →
  (∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ)) →
  ∃ (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)), (∀ x, tr x = LinearMap.trace ℚ_[ℓ] V x.1) ∧
    ∀ (I : Index) (s : I → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr Z I s
```
[Challenge.lean L37222–37223](Challenge.lean#L37222)

```lean
def Shtukas : Prop := ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem), Nonempty (W.In S) ∧
  Scaling.TheoremC W ∧ Statement.RepresentationHasShtuka W ∧ LangTheoremOverIntegers W ∧ ∀ m : Positive.Motive, m.IsPositive W
```

**5. Curve.** C10655–61 gives abstract tensor, degree, packing and slope structure. C12681–89 gives constants and a continuous injective family of subobjects with a height bound and translated-rank property. S [RiemannRoch/Statement](evidence/src/GaussianModel/Foundations/RiemannRoch/Statement.lean) 15–47 uses derived families closed under limits and extensions, and sections in the limit. None of those lines identifies `Curve` with `Spec ℤ` or defines a Euclidean ball of a fixed covolume.

[Challenge.lean L10655–10656](Challenge.lean#L10655)

```lean
class World (L : Lin) extends Tensor L, Complete L, Degrees L, Invariant L where
  exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0
```
[Challenge.lean L12681–12687](Challenge.lean#L12681)

```lean
structure Curve (L : Lin) [World L] [Sheaves L] [Places L] (Z : Flow) where
  C : Constants L
  A : Z → L.Sub Unit
  bdl (z) : Bdl (A z)
  continuous : Continuous A
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z
  injective : Function.Injective A
```

## 9 · Eight doors beyond the headline list

I use the [SOP-22 schema](../../../../../cartography/UNLOCK_FRONTIER.md) line 8. Each row states U-1 composition, U-2 removal of an auxiliary choice, U-3 the first scale where a result would beat the stated baseline, U-4 the missing statement paired with its candidate tool, and U-5 a two-step consequence. The thresholds are tests or symbolic inequalities. There is no measured finite crossover when constants or rates are missing. These are eight research directions, including existing conditional results and checks against known theorems. No claim of priority or numerical expected value is intended.

| Door | U-1 | U-2 | U-3 crossover test | U-4 missing fact and tool | U-5 depth two |
|---|---|---|---|---|---|
| I.1 prime distribution | C23645 + character orthogonality | All finite Galois quotients with fixed field data | Main term exceeds explicit error plus bad-prime loss | Uniform conductor estimates with explicit formula | Chebotarev → Kummer exclusion sieve → primitive roots |
| I.2 power gaps and special points | S `NatAt` + radical divisibility | All exponents ≥2 with one ≥3 | \(c^{(1-5ε)/6}>K h^{2+ε}\) rules out fixed gap h | Numerical K from an independently verified bound | Gap inequality → finite search → certified list |
| II.3 zero statistics | C19010 + finite trace identity | Basis-free, multiplicities retained | Off-diagonal remainder o(N) after main-term subtraction | Uniform two-trace estimate and separate nonresonance test | Smoothed pairs → density limits. LI separately → phase averages |
| II.4 heights and BSD | C29356 + two marked cycles | Descent independent of model and auxiliary choices | Error smaller than nonzero normalized first derivative in a rank-one test | Arithmetic intersection identity with local corrections | Height formula → non-torsion → rank bounds with descent |
| II.5 explicit constants | `Seed.claim` + effective finite estimates if obtained | Uniformity before taking the limit | Computed \(B(n)<T_{10}(2^{15}(n+2))\) with identical exponent | Modulus of approximation plus valid arithmetic transfer | Certificate → K → Hall bound |
| II.6 exceptional transfer | J one-leg construction + C28577 scaling | Tensor-compatible all representations, no chosen faithful embedding | First non-GL test, two distinct legs and diagonal in type G₂ | Fusion and global automorphic descent | Local tensors → compatible parameters → global H packets |
| II.7 explicit class fields | C22706 + prescribed local valuations | Generator orbit independent of label choices | Rank of logarithm matrix reaches the predicted rank | Exact reciprocity and integrality of a candidate unit | Units → ray class action → field generation |
| II.8 arithmetic lattices | C12681 + finite quotient collisions | Invariant under change of integral basis | More than \([L:M]\) points force a collision | Calibrated lattice measure and norm comparison | Difference bound → short vector → packing estimate |

### Class I · What actually follows by short composition

**I.1.** The inputs have to be verified in the conventions of the external theorem. The following are conditional deductions, without rerunning the deep external proofs.

- For finite Galois L/K specialize C23645–49 to the quotient representations and C22706–14 to the correctly transported Artin factors. With the classical conductor, Euler and gamma comparisons, the permutation representation yields the Dedekind-zeta GRH needed for effective Chebotarev. For fixed extension, writing a conjugacy-class indicator as a sum of irreducible characters yields a log-weighted main term \(|C|x/|G|\) from the trivial character. The nontrivial contributions are \(O_{L/K}(\sqrt x\log^2 x)\) given the corresponding prime-sum estimates. Finite bad places cost a bounded term for first powers. Positivity follows once the main term dominates. A **uniform numerical** least prime needs an external [explicit Chebotarev bound under GRH](https://sites.unimi.it/molteni/research/papers-pdf/44-molteni-An_explicit_Chebotarev_density_theorem_under_GRH.pdf) or explicit control of constants. C19933 alone carries no such constant.
- Over ℚ the cyclotomic case gives every reduced progression with the usual Dirichlet dictionary. [Lamzouri–Li–Soundararajan](https://arxiv.org/abs/1309.3595) give the GRH-scale least prime \(O((\varphi(q)\log q)^2)\) for q≥3. This improves a scale, without reopening existence in Linnik's theorem. For a fixed integer a other than −1 and not a square, use *all* the fields \(\mathbb Q(\zeta_m,a^{1/m})\) in [Hooley’s conditional theorem as surveyed by Moree](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2012/53.pdf). The positive-density primitive-root conclusion imports the sieve and tail estimates. A one-page implication is possible by citation. A one-page derivation of those estimates from RH is not supplied.
- Ordinary RH gives a short-interval test once [the explicit prime ideal theorem](https://arxiv.org/abs/1312.4463) over ℚ supplies \(|\psi(x)-x|≤C\sqrt{x}\log^2 x\). Subtract the errors at x and x+h and remove higher prime powers, \(O(\sqrt{x}\log^2 x)\) by counting exponents separately. Sufficiently large constant times \(\sqrt{x}\log^2 x\) then suffices. [Ternary Goldbach](https://arxiv.org/abs/1312.7748) already has an unconditional proof. Binary Goldbach would need additional additive cancellation. The [Rubinstein–Sarnak race](https://www.math.uwaterloo.ca/~mrubinst/publications/Chebyshev.pdf) requires attention to LI for its usual strong conclusions. Zero location alone gives no phase independence.
- C23632 gives the local inequality \(|\sum α_j^m|≤n\) immediately by the triangle inequality for n unit roots. C32839–42 then permits algebraic symmetric-power tests where the isobaric input, normalization and representation conditions hold. At a good place the corresponding trace is a sum of \(\binom{n+m-1}{m}\) unit monomials. The local inequality needs no conjecture about zeros. Deriving a particular Sato–Tate law requires identifying the compact group or proving vanishing of the relevant nontrivial character means.

**I.2.** The separate ABC and Zilber–Pink hypotheses belong to §3. The section input belongs to §5.

- **Hall with ε loss.** Write \(c=\max(x^3,y^2)\), \(d=|x^3-y^2|>0\) for positive coprime x,y. Then \(\operatorname{rad}(x^3y^2d)≤xy d≤c^{5/6}d\). ABC gives \(c^{(1-5ε)/6}≤K d^{1+ε}\). Choosing ε small yields \(d\gg_\delta x^{1/2-\delta}\). See §10 for the exact proved integral form. Nothing removes δ. The distinction matters for [Hall's conjecture](https://mathworld.wolfram.com/HallsConjecture.html).
- **Pillai-type fixed differences.** If \(c=\max(x^p,y^q)\), h is the positive gap, bases ≥2 and p,q≥2, divide the additive triple by \(g=\gcd(x^p,y^q)≤h\). Its radical is at most \(xyh\). Unless p=q=2, \(1/p+1/q≤5/6\), so \(c^{(1-5ε)/6}≤K h^{2+ε}\). Use ε<1/5. Bounded c bounds both bases and exponents. Two squares reduce to factoring h. This gives finiteness, and an explicit cutoff conditional on a certified explicit K.
- **Non-Wieferich primes.** Fix integer a>1. If only finitely many primes ever occurred to exponent one in \(a^n-1\), their product would be bounded by B. All other prime factors occur at least twice, so the radical of \(a^n-1\) is ≤\(B\sqrt{a^n-1}\). Applying ABC to \(1+(a^n-1)=a^n\) contradicts growth for ε<1. A simple prime factor p has \(p\nmid a\). If \(p^2\mid a^{p-1}-1\), the order mod p² divides p−1 and equals the order mod p, forcing \(p^2\mid a^n-1\). Thus infinitely many **non**-Wieferich primes. For the quantitative literature see [Silverman](https://www.sciencedirect.com/science/article/pii/0022314X88900194). This argument does not produce infinitely many Wieferich primes.
- **Atypical points and rational points.** Assume the appropriate §3 variant and the ambient identification. For a curve V, if every atypical component is zero dimensional, the finite cover by atypical components gives finitely many such points. Without the dimension condition a single positive-dimensional component defeats this inference. Separately, C29497 gives \(X(K)=\varnothing\) iff there are no section classes, and an effective complete list of classes with an effective inverse would give an effective list of points. The mere equivalence supplies neither procedure nor a height bound. Effective Mordell–Faltings requires extra quantitative input.


### Class II · Six structural programs, all with missing implications

**II.3 · Montgomery and LI.** Target the off-diagonal ordered zero sum for \(0<γ,γ'≤T\), counted by indices with multiplicity, divided by N(T), tested on even Schwartz f at \((γ-γ')\log T/(2π)\). The proposed limit is \(\int f(u)(1-(\sin πu/(πu))^2)\,du\), with the value at zero by continuity. See the [pair-correlation formulation](https://arxiv.org/abs/2310.01913). C18967 and C19010 supply a candidate multiplicity dictionary. Apply theorem 2 below to phases \(z_{ia}=\sqrt{w_a}\exp(it_aγ_i)\) with nonnegative weights. Subtract exactly \(N(\sum_a w_a)^2\) for the index diagonal. This reduces **these finite squared kernels** to trace energies. Extending to all f also needs an approximation and tail argument. First test a compact Fourier window extending beyond unit support and prove a uniform error o(N) after the predicted terms. **Kill** a curvature-only argument with a Hilbert space carrying the diagonal unitary flow with frequencies 1 and 2, or 1 and 1. It satisfies the flat midpoint identity and has a resonance or a repeated frequency. Even perfect pair statistics do not rule out an isolated exact rational relation. LI of positive ordinates separately requires nonvanishing of every nontrivial finite integer combination. A fixed finite cutoff in coefficient size only rules out the relations tested.

**II.4 · BSD and heights.** The starting point C29356–61 has the right central point 1. For sign −1, inserting s=1 forces Λ(1)=0 since the conductor is positive. It gives no derivative or rank. Define a candidate arithmetic pairing on two cycle modifications including archimedean Green contributions and bad-place terms. First require descent through principal cycles and bilinearity. On a modular elliptic curve and an imaginary quadratic field satisfying the Heegner conditions, recover the **normalized** [Gross–Zagier identity](https://math.bu.edu/people/svh/GZ1.pdf) with modular degree, periods and local factors fixed independently. **Kill** if a principal cycle changes the value, rescaling a differential changes the predicted normalized value, or the pairing is identically zero in a known non-torsion case. Extension to higher cycles requires a Beilinson–Bloch height and a derivative comparison. [Full BSD](https://virtualmath1.stanford.edu/~conrad/BSDseminar/Notes/L1.pdf) also needs upper rank control, finiteness of Sha, and the leading coefficient including regulator, Tamagawa factors and torsion. A sign or a zero line establishes none of these.

**II.5 · Explicit ABC.** The first issue is evidence for an **already stated** explicit bound, not extraction from an established ultraproduct proof of ABC. S [NumberFields/Main](evidence/src/AbcConjecture/NumberFields/Main.lean) 11–12 has `uniform`, existential per ε,d. S [Effective/Main](evidence/src/AbcConjecture/NumberFields/Effective/Main.lean) 22–39 supplies named certificate terms. S [TowerBound](evidence/src/AbcConjecture/NumberFields/Effective/TowerBound.lean) 151–63 distinguishes the degree-dependent height-nine bound and rational height-ten bound. First independently re-export those off-list theorems with their definitions, check allowed axioms and compare the radical and height normalization. This exceeds the targeted-source scope here. To compete by a finite method, require computable δ, C, an upper bound on the next failed scale above each cutoff in `CrossingBuilt`, explicit volume tails and rates of passage, and a theorem converting that data to `HeightBoundAtDegree 1 ε A`. Then S `NatAtOfAt` 23–24 specifies the auxiliary rational-height comparisons and \(K=3^A\). **Kill** at any dependence on the input triple or an unbounded choice of scale for fixed ε. Arbitrarily late failures do not supply this modulus. No verified map from Seed to that arithmetic hypothesis was found. A polynomial bound in degree for `AbcPoly` is a separate objective.

**II.6 · Function fields to number fields.** Begin with split G₂, then F₄, E₆, E₇ and E₈ individually. For G₂ test preservation of the defining invariant alternating three-form in a seven-dimensional model, together with the group and coefficient hypotheses needed to reconstruct the dual group. A necessary identity to prove first for modifications is interchange at distinct legs and tensor-product specialization on collision, compatible with Frobenius and the unit. The formal identity in C28577–80 only compares scaling at one good p. Reproduce the comparison of J13884–13916 or give a replacement for specialization and its acyclicity arguments over an arithmetic base. Even a full GL transfer of each matrix representation via C32839 gives no descent of the image to an automorphic representation of H. **Kill** if two constructions for the same tensor operation have inconsistent Satake classes or the global descent step assumes the required packet. For each remaining exceptional type one must supply its own tensor description, local ramification, archimedean parameters and descent.

**II.7 · Stark, Brumer–Stark and Hilbert 12.** Use C22706–14 for the Artin analytic input. Fix an abelian L/K and S with a chosen split place. A rank-one test would produce an S-unit up to roots of unity with Galois-indexed log absolute values matching the correctly projected derivative at 0 after the chosen normalization. Verify the product formula, character projections, integrality conditions and exact Artin action. A determinant formula in higher rank would need an independent lattice of units. The [integral Brumer–Stark theorem](https://arxiv.org/abs/2310.16399) and [explicit class field work](https://arxiv.org/abs/2103.02516) are baselines. The remaining proposed target is a construction in this model and an extension of explicit generators to other base fields. **Kill** if the output is only a real logarithm vector, fails the product formula, or has a larger stabilizer than the desired subgroup. Generating a desired class field requires an algebraic element and proof of its orbit and field, beyond the ideal relation.

**II.8 · Arithmetic Riemann–Roch and packing.** First demand an identification of the model degree with \(-\log\operatorname{covol} L\) in a fixed measure convention. Test the [Arakelov theta identity](https://reneschoof.github.io/arakelov.pdf) for a Euclidean lattice of rank n and dual \(L^*\),
\[
 \log\Theta_L(t)-\log\Theta_{L^*}(1/t)=-\log\operatorname{covol} L-\tfrac n2\log t,\qquad
 \Theta_L(t)=\sum_{v\in L}e^{-\pi t\|v\|^2}.
\]
For \(L=a\mathbb Z\) at t=1 the difference must be \(-\log a\), which tests sign and scaling. Prove invariance under integral basis changes before moving to ideal lattices with archimedean metrics. The local `incentre-lattices` example at [BrocotUnimodularLattices.lean 1217–19](../../../../../../incentre-lattices/studies/brocot-unimodular-lattices/BrocotUnimodularLattices.lean#L1217) only gives an SL₂ inverse. Theorem 3 below gives many nonzero kernel differences with multiplicity. Passing to Minkowski requires a measure/count approximation, the covolume normalization and a symmetric convex body. **Kill** any putative packing improvement that counts repeated differences as new short vectors or cannot recover the elementary \(2^n\det L\) threshold. A sphere-packing upper bound for all packings requires control beyond lattices.

## 10 · Class III · Three standalone proofs delivered

**Status.** [Standalone.lean](Standalone.lean) imports Mathlib only. [Lean receipt](evidence/standalone.log) lists `propext`, `Classical.choice` and `Quot.sound` for all three theorems and the ABC adapter. No imported challenge, repository solution, added axiom or placeholder. These are N1 **candidates for formal reuse**, ranked by direct use, generality and proof cost. The inequalities and trace identity have elementary derivations. I make no N2 originality or first-formalization claim. The local [math0 example, lines 6–17](../../../../../../math0/results/oeis-all-r-fuss-catalan-quasimodular/VerifyAxioms.lean#L6) uses a stricter constructive-core axiom budget in that particular project. These proofs do not meet that stricter budget. Neither external repository was modified. The inspected revisions were `bb2f250e2ebd0c4d0298f21e966a91a6d15c0ad6` for math0 and `e42a5c881bdf5a303e5479698123cbf64c2ecc7d` for incentre-lattices.

### 1 · A single ABC exponent gives both coprime Hall directions

[Standalone.lean L9–16](Standalone.lean#L9)

```lean
def AbcAt (m K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    c ^ m ≤ K * radical (a * b * c) ^ (m+1)
/-- A single real abc bound at ε = 1/m gives the integral hypothesis exactly. -/
theorem fromRealBound {m B : ℕ} (hm : 0 < m)
    (h : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ B * (↑(∏ p ∈ (a*b*c).primeFactors, p) : ℝ) ^ (1 + 1 / (m : ℝ))) :
    AbcAt m (B^m) := by
```
[Standalone.lean L39–42](Standalone.lean#L39)

```lean
theorem hallGap {k K x y d : ℕ} (abc : AbcAt (k+5) K) (hx : 0 < x)
    (hy : 0 < y) (hd : 0 < d) (co : x.Coprime y)
    (gap : x^3 + d = y^2 ∨ y^2 + d = x^3) :
    (max (x^3) (y^2)) ^ k ≤ K^6 * d^(6*(k+6)) := by
```

Raise the real estimate at ε=1/m to the mth power, giving K=Bᵐ. Coprimality passes to the gap by subtraction. Apply the hypothesis to the smaller power and d. The radical divides xyd since \(x^3y^2d\mid(xyd)^3\). With c the larger power, \((xyd)^6≤c^5d^6\). Raise to the sixth power and cancel \(c^{5(k+6)}\). For k>0 this gives the gap exponent \(k/(2(k+6))\) in x. Under the off-list tower claim use n=k+4 and \(B=T_{10}(2^{15}(k+6))\). The proof works for k=0 but then gives no useful growth. **Kill gate** reject any adapter that accepts K=1 at m=6, since \(8+1=9\) and \(9^6>6^7\). Check both signs, x=y=1 excluded by d>0. The proof is an implication. No ABC bound was assumed as an axiom.

The separate integration test instantiates the standalone proof with the imported tower statement as its **explicit hypothesis**. This is the exact constant, including both powers.

[OffList.lean L28–36](OffList.lean#L28)

```lean
theorem DoorTwo.hall_from_tower (towerBound : AbcQTower) {k x y d : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (co : x.Coprime y)
    (gap : x^3 + d = y^2 ∨ y^2 + d = x^3) :
    (max (x^3) (y^2))^k ≤ (tower 10 (2^15 * (k+6)) ^ (k+5))^6 * d^(6*(k+6)) := by
  apply DoorTwo.hallGap _ hx hy hd co gap
  apply DoorTwo.fromRealBound (by omega)
  have h := towerBound (k+4)
  rw [show (↑(k+4 : ℕ) : ℝ) + 1 = ↑(k+5 : ℕ) by push_cast; ring] at h
  exact h
```

### 2 · Finite trace energy with repeated ordinates

[Standalone.lean L78–80](Standalone.lean#L78)

```lean
theorem pairTrace {ι κ : Type} [Fintype ι] [Fintype κ] (z : ι → κ → ℂ) :
    (∑ i, ∑ j, ‖∑ a, z i a * conj (z j a)‖ ^ 2) =
      ∑ a, ∑ b, ‖∑ i, z i a * conj (z i b)‖ ^ 2 := by
```

Expand each squared complex norm as a product with its conjugate, distribute, and commute the finite sums. This is the equality of squared Frobenius norms of the two Gram matrices. It handles rectangular and empty arrays. **Kill gate** two identical one-entry unit rows give 4 on both sides, of which exactly 2 is index diagonal. Any distinct-value shortcut loses the other 2. This test also excludes an inference of simplicity from the equality.

### 3 · Quantitative finite quotient collisions

[Standalone.lean L103–107](Standalone.lean#L103)

```lean
theorem quotientCollisions {α Q : Type} [Fintype Q] [DecidableEq Q]
    (s : Finset α) (π : α → Q) :
    s.card ^ 2 ≤ Fintype.card Q *
      (s.card + ∑ q : Q, (s.filter fun x => π x = q).card *
        ((s.filter fun x => π x = q).card - 1)) := by
```

For fibre sizes \(n_q\), \(\sum n_q=|s|\) and \(\sum n_q^2=|s|+\sum n_q(n_q-1)\), valid including empty fibres. Apply finite Cauchy–Schwarz against the constant vector. If \(|s|>|Q|\), two distinct points agree under π. For a quotient homomorphism their difference is a nonzero kernel element. **Kill gate** two fibres of size two give equality \(16=2(4+4)\). Unordered counting would fail. A bijection has zero excess so the strict size threshold cannot be relaxed.

[Independent checks](small_checks.py) use only integers, including pairs of integers for complex entries. The receipts give 2,630 cube-above and 600 square-above cases with minimum local K for that one triple, 8,517 test matrices and 25,389 quotient maps. A different K per triple cannot establish ABC. These tests supplement the Lean proofs.

## Decision and residual risk

Use the three finite results independently. Treat the large challenge as conditional pending the current checks and the remaining comparison work. The sharpest separate verification target is `AbcNumberFields.abcQTower` with a full dependency export. The most consequential semantic risks are quantifying over already-analytic data, admitting only GL-product transfers, and confusing prescribed lattice boxes with geometric modifications. Unfolding a predicate does not certify equivalence with a conventional definition. No inference here certifies all proofs in the repository, settles an additional open conjecture or certifies outside verification in progress.

# VERDICT: DOOR2_HARVEST_AND_UNLOCK_MAP_COMPLETE
