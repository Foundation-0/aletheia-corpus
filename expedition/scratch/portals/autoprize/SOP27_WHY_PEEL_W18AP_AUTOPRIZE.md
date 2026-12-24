# SOP27 — Why the W18-AP2 "False Bedrock" Peel: Exact `check_problem` Audit of the 23 Verified `math0` Erdős Holdings vs `mcp.autoprize.org/mcp`

**Date (UTC):** 2026-12-21 · **Session:** W18-AP3 · **Mode:** strictly read-only MCP tools (`initialize`, `check_problem`, `list_problems`, `list_categories`) · **Writes/submissions: 0** (`report_attempt` and every write/submission endpoint never called) · **HTTP requests: 37 total** (well under 120 req/min; ~0.4 s spacing).

Raw evidence: `raw/mcp_exact_check_w18ap3.json` (full JSON-RPC responses for all 23 `check_problem` calls + all OEIS `list_problems` pages). Session: `baa92fbdeb684479825ae8ba371f007d`.

## 1. The T1 artifact, explained

W18-AP2 concluded "no registry problem matches a verified holding" without ever calling `check_problem` on any of the 23 Erdős numbers: it burned its 25-request cap on generic `search_problems` queries and session retries. That "0 matches" conclusion was a **query-budget artifact, not a verified bedrock**. W18-AP3 redoes the check exactly: 23 direct `check_problem` calls ("Erdős N") + OEIS filter probes = 37 HTTP requests total. The registry statuses are now known **exactly**, and they contradict W18-AP2's implicit assumption: **15 of our 23 numbers are registry-SOLVED, 1 is CONFLICT, and only 7 are open.**

## 2. Exact-match table — all 23 verified Erdős problem numbers

Registry status from `check_problem`; our artifact from `repos/math0/results/erdos*/README.md` (each Lean theorem is syntactically identical to the named upstream formal-conjectures statement, verified via `#math0_proves`/`#math0_refutes_every_answer`).

| # | Registry status | status_by_source (fc / edb) | Our Lean artifact (upstream statement proved) | Match class (Law 4) |
|---|---|---|---|---|
| 10 | **open** | open / open | `variants.grechuk_example` — N=1117175146 is not prime + ≤3 powers of 2 | VARIANT_ONLY (instance for k=3; main existence-of-k question untouched) |
| 142 | **open** | open / open | `erdos_142` — refutes the misformalized upstream statement ∀ answers | MISFORMALIZATION REFUTATION (not a solve of the true problem) |
| 319 | **open** | open / open | `erdos_319` — refutes misformalized upstream (no constant answer for all N) | MISFORMALIZATION REFUTATION |
| 367 | **open** | — / open (no fc entry) | `variants.higher_full_parts` — product of r-full parts beats n^(1+ε) i.o. | VARIANT_ONLY |
| 409 | **open** | — / open (no fc entry) | `parts.i` — refutes misformalized upstream (no constant iteration count) | MISFORMALIZATION REFUTATION |
| 723 | **open** | open / open | `variants.prime_power_is_projplane_order` — prime-power order ⇒ plane EXISTS | VARIANT_ONLY (reverse direction of the open question "plane ⇒ prime power") |
| 750 | solved | solved / solved | `variants.c_gt_quarter` | already solved in registry |
| 775 | solved | solved / solved | `variants.moon_moser` | already solved in registry |
| 816 | solved | solved / solved | `variants.complete_bipartite` | already solved in registry |
| 834 | solved | — / solved | `parts.ii` | already solved in registry |
| 835 | **open** | open / open | `johnsonGraph_18_9_chromaticNumber` — χ(J(18,9)) ≥ 11 > k+1=10 (k=9 instance) | VARIANT/INSTANCE_ONLY (shows χ≠k+1 for k=9; the existence question over all k>2 stays open) |
| 1000 | solved | solved / solved | `variants.limsup_eq_one`, `variants.not_tendsto_zero` | already solved in registry |
| 1008 | solved | solved / solved | `variants.lower_bound` | already solved in registry |
| 1010 | solved | solved / solved | `variants.rademacher` | already solved in registry |
| 1026 | solved | solved / solved | `variants.upper_bound` | already solved in registry |
| 1048 | solved | solved / solved | `variants.diam_ge_two_is_best` | already solved in registry |
| 1098 | solved | solved / solved | `variants.upper_bound` | already solved in registry |
| 1119 | **conflict** | **solved / independent** | `variants.erdos_wetzel` | CONFLICT — registry guidance: sources disagree, read evidence first |
| 1121 | solved | solved / solved | `variants.higher_dimension` | already solved in registry |
| 1136 | solved | solved / solved | `variants.mueller`, `variants.multiples_of_three`, `variants.upper_bound` | already solved in registry |
| 1148 | solved | solved / solved | `variants.weaker` | already solved in registry |
| 1180 | solved | solved / solved | `variants.optimal` — refutes misformalized upstream variant | already solved in registry; our artifact is a misformalization refutation |
| 1193 | solved | — / solved | `parts.i`, `parts.ii` | already solved in registry |

**Counts:** `erdos_checked=23` · registry open=7 (10, 142, 319, 367, 409, 723, 835) · solved=15 · conflict=1 (1119) · **`erdos_open_full_match=0`** · **`erdos_open_variant_match=4`** (10, 367, 723, 835 — valid variant/instance artifacts against registry-open problems) · 3 further open problems (142, 319, 409) carry only misformalization refutations, which do **not** count as variant matches of the true problem · **`erdos_already_solved=15`** (+1 conflict whose formal_conjectures source says solved).

## 3. OEIS intersection

`list_problems` **does** support `collection` + `status` filters (verified: OEIS open total=406, solved total=230, any=636; full pagination fetched — 399 unique A-numbers in the registry OEIS collection). Our local holdings: **112 OEIS result dirs = 110 unique A-numbers** (`oeis-a*` ×110 incl. `a057566`/`a057566b` sharing one number, plus `oeisa51903-conjecture2/3`).

**Result: ZERO overlap.** No local A-number appears in the registry's 406 open or 230 solved OEIS entries; `check_problem "A001040"` returns no matches. Cause: the registry's OEIS collection is a small upstream subset (sequences carrying conjecture entries in the source DB), not the full OEIS — so our 112 Lean-verified OEIS conjecture results are invisible to it, and `oeis_open_matches=0` (no registry-open OEIS problem duplicates any of our holdings; equally, no registry-solved OEIS entry contradicts them).

## 4. The T1–T4 false-bedrock sieve

- **T1 — query-budget artifact (CONFIRMED as artifact, now peeled).** W18-AP2's "no match" verdict rested on zero `check_problem` calls. With 23 exact calls the bedrock is real data: 15 solved / 1 conflict / 7 open among our numbers. Any future "registry says nothing about our holdings" claim without per-problem `check_problem` is invalid by construction.
- **T2 — representation check (CONFIRMED: two distinct layers).** The registry status tracks the **main problem statement** per source; our Lean artifacts prove formal-conjectures **variant/part statements** (`erdos_10.variants.grechuk_example`, `erdos_723.variants.prime_power_is_projplane_order`, …). Hence registry "open" (erdos-10, erdos-723, erdos-835) coexists with our verified variant proofs — no contradiction, and **zero overclaiming**: none of our artifacts is a FULL_STATEMENT_SOLVE of a registry-open problem (`erdos_open_full_match=0`). Four artifacts (142, 319, 409, 1180) additionally document that the upstream formal-conjectures statements themselves were **misformalized** — they refute the formalization, not the mathematics.
- **T3 — dual question (ANSWERED: multi-source registry, not an fc mirror).** AutoPrize MCP aggregates per-source statuses (`status_by_source`: `formal_conjectures`, `erdosproblems_db`). Evidence: erdos-1119 is `conflict` (fc=solved vs edb=independent); erdos-367/409/834/1193 carry edb status with **no** formal_conjectures entry at all. "Open" in the registry means open in every tracked source that has a machine-readable statement — it is a registry of open statements cross-referenced against formal-conjectures declarations, not a declaration mirror.
- **T4 — verified bedrock verdict.** With exact data in hand: **0 FULL_STATEMENT_SOLVE overlaps** with registry-open problems; 4 VARIANT/INSTANCE-level artifacts against open problems (10, 367, 723, 835 — each honestly labeled, none overclaimed); 3 misformalization refutations on open problems (142, 319, 409); 15 registry-solved numbers where our artifacts are independent formal proofs of known results; 1 conflict (1119 — read `get_evidence` before any future work on it); 0 OEIS overlaps. **Nothing is warranted for reporting** — and per guardrails, `report_attempt` was never called. The bedrock is now **verified**, replacing W18-AP2's budget artifact.

## 5. Top actionable hits

None requiring action. The only forward-looking note: erdos-1119's `conflict` status (formal_conjectures=solved, erdosproblems_db=independent) means any future Erdős-1119 work should first read `get_evidence` per registry guidance. No submission of any kind was made.
