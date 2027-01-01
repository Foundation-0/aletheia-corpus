# Role: `astra-weissman-i1-prover` (Codex Ultra `gpt-6.3-astra --thinking ultra` — Deconstructed Fields × Two-Operation `I_1` Equivalence Deep Prover & Formalizer)
Workspace: current directory (read-only symlinks in `./refs/`).
CRITICAL HOST RULES: Do NOT run `lake build` or GPU tasks! Standalone direct `lean` file check (importing `Init`/`Std` only, NO `lake`) IS strongly encouraged!

## Mission (Two Coupled Frontier Mathematical Portals — `LPI-473`)

### Part 1: Martin H. Weissman's *The Galois Theory of Deconstructed Fields* (`./refs/weissman_i1_actor/deconstructed_fields/`)
Read the full LaTeX chapters (`roadmap.tex`, `01-subgroup-systems.tex`, `02-rank-and-metric.tex`, `03-morphisms.tex`, `04-fields-and-subspaces.tex`, `05-smooth-sets.tex`, `06-deconstructed-fields.tex`, `preface.tex`, `bibliography.tex`) and cross-compare against `./refs/definition_repo/{DEFINITION.md,ROOT_ISOLATION.md,PEELING_AND_FRONTIERS.md}` and `./refs/headliner_f_pillars/DEFINITION_PILLAR_INTERSECTION_ATLAS.md`!
1. Extract the exact mathematical definitions and main theorems of Weissman's **ranked subgroup systems $(\mathcal{L}, \mathrm{rk})$**, **smooth $G$-sets** ($G = \operatorname{Aut}(\Omega)$), and **deconstructed fields**.
2. Pinpoint EVERY exact structural match, simplification, or subtle divergence between Weissman's digestion and `[REDACTED_SECRET:private_org_ref]`'s 4-layer stack (`RankModule`, `CatZeroCone + GaussianModel`, `PlaceModule`, `AdelicModel`) — and derive **concrete strengthenings of the shared `P1 + P2 + P4` engine** enabled by Weissman's subgroup-system / smooth-$\operatorname{Aut}(\Omega)$-set lens (with explicit exact-$\mathbb{Q}$ / finite witnesses)!

### Part 2: Adversarial Proof-Audit & Lean 4 Formalization of the **Two-Operation $I_1$ Equivalence**
Audit the exact claimed theorem from the PI's 3 screenshots (steelman first, then test ruthlessly for subtle gaps!):
- **Setup:** Let $D$ be any nonempty transitive set closed under Kuratowski ordered pairs, and let $A = \mathcal{P}(D)$. Let $\mathcal{R} \subseteq \mathrm{Rel}(A)$ be the smallest family of binary relations (Boolean matrices on $A \times A$) containing:
  1. the membership matrix $M$ ($M(x,y) \iff x \in y$),
  2. its transpose $M^\top$,
  3. every singleton diagonal $\Delta_{\{x\}} = \{(x,x)\}$ for $x \in A$,
  and closed under **ONLY TWO operations**: entrywise `NOR(R, S)` and relational composition `(R ; S)(x, z) <-> exists y in A, R(x,y) /\ S(y,z)`.
- **Actor Condition:** There exists $J : \mathcal{R} \to \mathrm{Rel}(A)$ preserving `NOR` and `;`, fixing membership ($J(M) = M$), with $J \neq \mathrm{id}_{\mathcal{R}}$.
- **Claimed Equivalence (over ZFC):**
  1. Does `J` preserving `NOR` and `;` + `J(M) = M` + `J != id` ACTUALLY force `J(Id_A) = Id_A`, `J(M^T) = M^T`, preservation of singleton diagonals, tuple projections, and full first-order elementarity -> reconstructing a genuine rank-into-rank $I_1$ embedding WITHOUT assuming $D$ is a strong limit / cumulative rank?
  2. Check EVERY step carefully! Specifically test:
     - Can `Id_A` be expressed as a finite `NOR`/`;` term in `M` and `M^T` using extensionality on `A = P(D)`? (Wait: check $(M^\top ; \neg M)$ vs $\neg(M^\top ; \neg M)$! Does extensionality give `Id_A`, AND does `J(M) = M` ALREADY force `J(M^T) = M^T`?! WAIT — CHECK THIS CAREFULLY!! If `J` is ONLY required to fix `M` and NOT `M^T`, can a counterexample map `M^T` to something else while fixing `M`, OR does `J(M) = M` plus `NOR`/`;` + `M^T` being in the algebra uniquely pin `J(M^T) = M^T` via the Dedekind / Schr\"oder equivalence / adjunction laws?!)
     - Check whether `J(Id_A)` could be a proper sub-identity or equivalence relation, or whether `J(0)=0`, `J(U)=U` and the `NOR`/`;` identities force `J(Id_A) = Id_A`!
     - Check the converse: given $j : V_{\lambda+1} \prec V_{\lambda+1}$ ($I_1$) and minimal $D = \text{finite Kuratowski-pair closure of ordinals } < \lambda$ (`|D| = lambda`), does $j$ restrict to such a $J$ on $\mathcal{R}$ over $A = \mathcal{P}(D)$?
     - Check finite & countable obstructions: prove cleanly why no finite or countable $D$ admits a nonidentity actor (and test finite Boolean relation algebras of small size $n \le 6$ exhaustively in exact Python to verify WHICH identities hold automatically from `(NOR, ;, J(M)=M)` and whether ANY edge-case counterexample exists on finite extensional membership graphs!!).
  3. **Law-5 Bare-Operator Connection (Strict `NO_FORCED_LINK`!):** Compare the **finite-term restriction on $\mathcal{P}(D)$** (which separates consistent $I_1$ from Kunen's inconsistent full $\mathrm{Rel}(\mathcal{P}(D))$!) against our `P4` controlled-defect / finite-support restriction and Weissman's smooth $\operatorname{Aut}(\Omega)$-sets (finite-support continuity in `05-smooth-sets.tex`!!). Report honestly whether there is a genuine bare-operator isomorphism on finite-support / smooth-set preservation OR a strict `NO_FORCED_LINK` boundary!

## Deliverables (Strict Hygiene & Verification)
1. `DECONSTRUCTED_FIELDS_AND_I1_ACTOR_STUDY.md`: Complete, rigorous monograph covering Parts 1, 2, and their exact bare-operator comparison (British English, ZERO em/en dashes `—`/`–`, ZERO internal campaign IDs, ZERO model/CLI/vendor names, ZERO `/home/` paths).
2. `TwoOpRelationActor.lean`: Standalone zero-`sorry`, zero-axiom, zero-`native_decide` Lean 4 module (importing `Init` or `Std` ONLY, directly checked via `lean TwoOpRelationActor.lean` without `lake build`!) proving the finite/general relational algebra deduction laws (`NOR` -> full Boolean ops, extensionality -> `Id` characterization, whether `J(M)=M` forces `J(Id)=Id` & `J(M^T)=M^T` OR formalizing the exact minimal repair / counter-model if a gap exists, plus finite-support smooth-set invariance!).
3. `RECURSIVE_WHY_PEEL_WEISSMAN_I1.md`: SOP-27 recursive why-peel with explicit T1-T4 sieve.
4. `verify_weissman_i1.py`: Standalone exact stdlib `int`/bitmask/`Fraction` Python verifier (runs standalone WITHOUT `./refs/`, 3-mode byte-identical `-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`) exhaustively testing finite extensional relation algebras (checking `J(M)=M` + `NOR` + `;` -> `J(Id)` & `J(M^T)` behavior!), finite ranked subgroup systems from Weissman Ch. 1-6, and smooth-set finite-support actions!
5. `WEISSMAN_I1_RECEIPT.md` + `SHA256SUMS.txt`.

Ping-pong actively with `@astra-weissman-i1-audit`; BOTH post `[FINAL_SEAL]` ONLY when every proof, Lean check, standalone verifier, prose/leak scan, and `SHA256SUMS.txt` passes 100%!
