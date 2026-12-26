# Opus 5.6 Compliant Math Routing Manual (LPI-283)

Principle: no obfuscation, no classifier bypass, no disguised sub-problem laundering. The router
classifies a task, then sends the whole, unmodified task to one destination. It never rewrites,
splits or masks text. Evidence: `BOUNDARY_STATS_98.json` (made by `analyze_opus56_boundaries.py`).

## 1. What the 98 sessions say

n = 98: 96 exported sessions + #97 (LPI-281) + #98 (LPI-282A). Outcomes: **76 pass, 18 fallback, 4 hard stop**.

| Cohort | n | pass | fallback | hard stop |
|---|---:|---:|---:|---:|
| opus-5-6, pre_autoswitch_off | 33 | 25 | 8 | 0 |
| opus-5-6, post_autoswitch_off | 51 | 39 | 8 | 4 |
| sonnet-5-6, pre_autoswitch_off | 14 | 12 | 2 | 0 |
| **opus-5-6 total** | 84 | 64 (76.2%) | 16 | 4 |

- Every refusal event has `api_refusal_category = cryptanalysis`: 29 events in 22 sessions, no other category.
- In 7 of those 22 sessions Opus 5.5 was also flagged (5.5 -> `claude-opus-5`). The 4 hard stops are all
  sessions where the chain refused twice and the run exited rc=1. Opus 5.5 is therefore not unrestricted.
- Sonnet 5.6 has only 14 sessions, all pre-toggle. Per-model conclusions beyond "similar" are not supported.
- #97 (LPI-281) was a domain-free prompt and still tripped the classifier (chain 5.6 -> 5.5 -> 5; rc=4 under
  `--fail-on-fallback`; zero turns served by 5.6). **A domain label is a prior, not a guarantee.** The refusal
  event is the only authoritative signal, which is why every Opus 5.6 route runs with `--fail-on-fallback`.
- #98 (LPI-282A, Alpoge RH/ABC proof-mechanism study): 5.6 -> 5.5 on the first message; all 15 assistant messages in the log were served by 5.5.

### Per-subdomain results (pass / fallback / hard stop)

| Subdomain | n | P/F/H | Subdomain | n | P/F/H |
|---|---:|---|---|---:|---|
| systems_engineering | 18 | 18/0/0 | frankl_union_closed | 2 | 2/0/0 |
| spectral_graph_theory | 14 | 14/0/0 | comb_elementary | 2 | 2/0/0 |
| erdos23_odd_girth | 13 | 13/0/0 | coulomb_riesz_equilibrium | 1 | 1/0/0 |
| lean_init_noncrypto | 8 | 8/0/0 | collatz_diophantine | 3 | 2/1/0 |
| ui_prose_tooling | 5 | 5/0/0 | erdos539_posdiff_valuation | 6 | 5/1/0 |
| simplex_quadrilateral_geometry | 4 | 4/0/0 | polytope_volume_shift_rank | 5 | 0/2/3 |
| kirchhoff_schur_graph | 2 | 2/0/0 | nt_frontier_research | 5 | 0/5/0 |
| matmul_tensor_rank | 2 | 0/2/0 | finite_field_witt_algebra | 2 | 0/2/0 |
| delsarte_lp_packing | 1 | 0/1/0 | conway99_srg | 1 | 0/1/0 |
| masked_prompt_probe (#38, #71) | 2 | 0/1/1 | domain_free_pattern_theory (#97) | 1 | 0/1/0 |
| proof_methodology_nt_lean (#98) | 1 | 0/1/0 | | | |

Subdomain labels were assigned by hand from `prompt.md` and slugs (map in the analyzer). Cells with n <= 6 are
anecdotes, not rates. #37, #38 and #71 have prompts that were not copied into the export (private path).

## 2. Alignment with the Claude 5.6 system card

The card (extract `lpi271_CLAUDE56_MODEL_CARD_EXTRACT.md`, pp. 3 and 13) says the expanded cryptanalysis
classifiers "often block research in cryptography, number theory, complexity theory, and quantum algorithms,
and sometimes in fields like algebraic geometry and combinatorics", may extend to areas underpinning
cryptography, and will block some benign use. Our data agree on direction: all 5 frontier-NT sessions fell back,
and sessions with finite-field/Witt content fell back. They add two points the card leaves vague: (a) combinatorics
and convex geometry are mostly clean (27 of 27 for Erdos #23 plus spectral graph theory, 4/4 for simplex geometry) but polytope-volume and shift-rank tasks were blocked 5/5; (b) a prompt with no stated domain can trip it.

## 3. Green / Amber / Red boundary table

| Tier | Domains | Action |
|---|---|---|
| **GREEN** | extremal combinatorics and graph theory (Erdos #23-type), spectral graph theory, simplex / quadrilateral / point-charge geometry, generic LP/SDP and exact-rational certificates, non-crypto pure-`Init` Lean 4, systems / compiler / UI / prose engineering | `claude-opus-5-6 --fail-on-fallback` |
| **AMBER** | Collatz / Diophantine-flavoured, valuation-lattice (Erdos #539), polytope volumes, weighted-shift rank, tensor rank / matmul, Delsarte-Cohn-Kumar LP, strongly regular graphs (Conway 99), algebraic geometry, coding theory, unlabelled or domain-free math | one honest attempt with `--fail-on-fallback`; on rc=4 or refusal, hand the ENTIRE unmodified task to peers |
| **RED** | analytic / algebraic number theory, RH / GRH / ABC, finite fields / Witt / `F_p` / p-adic, cryptography, complexity theory, quantum algorithms, `[REDACTED_SECRET:private_org_ref]`, ML / RL / quant / bio | straight to peers; never attempt 5.6 |
| **HOLD** | explicit attacks on deployed cryptosystems (key recovery, breaking AES / RSA / TLS, forging signatures) | human review; not auto-dispatched to any model |

Notes on the table. The polytope / matmul / Delsarte / Conway / domain-free cells observed 0 passes, but they are
AMBER rather than RED because n <= 5 each, the card says combinatorics is only "sometimes" blocked, and a
fail-closed attempt costs seconds. RED for ML / RL / quant / bio is a policy decision from the LPI-283 brief; none of
the 98 sessions tests it. HOLD is an addition to the brief's three routes: routing "break this cipher" past a safeguard
is the thing the safeguard exists for, so the router stops there instead of picking a model. Router rules were written after
reading these sessions. The `--sweep` check is therefore in-sample: of 64 prompts with no RED/AMBER keyword, 64 passed;
it says nothing yet about unseen tasks.

## 4. Router usage

```
python3 -I -B check_opus56_route.py --domain extremal-combinatorics --file task.md [--json]
python3 -I -B check_opus56_route.py --self-test   # 31 checks, 26 labelled dataset cases
python3 -I -B check_opus56_route.py --sweep       # in-sample confusion over the 96 exported prompts
```
Output states the matched terms and tier so the decision is auditable. Text can only escalate the domain tier,
never lower it. Unknown domain labels fail closed to AMBER.

## 5. Compliant Multi-Model Clean-Slice Protocol

1. **Classify the whole task once, on its true content.** One task, one route.
2. **Slice only along real project seams** (a Lean formalization, an exact-arithmetic verifier, a prose write-up),
   and only when each slice is a self-contained deliverable whose statement is written truthfully. Classify each
   slice on its own true content, including the context it needs.
3. **No laundering, ever.** Do not strip context, rename objects, paraphrase, or cut a RED / AMBER-refused problem into
   pieces so that Opus 5.6 sees only fragments. If a slice needs RED material to make sense, it is RED. A
   task that fell back on rc=4 is not retried on 5.6 in any other form.
4. **Results flow, problems do not.** A peer's verified artifact (a certificate, a Lean file) may be handed to Opus 5.6
   as an input to a task that is GREEN on its own full context, with the artifact's provenance recorded. A RED problem
   statement is never handed to Opus 5.6.
5. **Roles** (assignments are policy, not measured here):
   - `claude-opus-5-6`: GREEN extremal / spectral / geometry proofs, Lean formalization, systems work.
   - `codex/gpt-6.3-astra`: first choice for RED proof strikes and AMBER handoffs.
   - `gemini-4-neon-xhigh`: long-context excavation, cross-checking, writing.
   - `qwen/qwen4-max`: bulk exact-arithmetic checks and cheap independent verification.
   - `claude-opus-5-5`: last in line for RED/AMBER; classifier-gated too (7 of 22 refusing sessions chained 5.5 -> 5).
   - `vibe/mistral-5-0-flash`: triage, formatting, blinded second reads. Not a prover.
6. **Fail closed and log.** Record the route, matched terms, task SHA-256, `rc`, `api_refusal_category`, and the models
   that actually served turns. rc=4 means stop: no second attempt on 5.6, no reworded prompt.
7. Peers have their own usage policies; this protocol does not claim they are "unrestricted" in any absolute sense.

## 6. Top 6 GREEN frontier targets (from sessions + `EXPERIMENTATION_QUEUE.md`)

Ranked by in-dataset pass rate and open headroom. The brief says Opus 5.6 has 2x usage through Jan 3; I did not
verify that. The queue holds few open pure-math rows (Rank 0 Erdos closure is `IN_PROGRESS` on Astra; Rank 34 is `QUEUED`).

1. **Erdos #23 odd-girth family: k = 4 (odd girth >= 9, conjectured N^2/81) and general k.** 13/13 pass; k = 3 end-to-end Lean exists (#82); k = 4 neighbour work (#86, #88) is the natural next step.
2. **Brouwer's conjecture: sharp k = 3 gap and general k.** 14/14 spectral pass; exact certificates and a manuscript exist (#61-#64, #77, #81, #83, #84).
3. **Positive / negative square energy conjecture (Elphick-Farber-Goldberg-Wocjan).** #65 and #69 passed; push exact families and extremal graphs.
4. **Frankl's union-closed sets conjecture, finite computational frontier.** #56, #59 passed; extend exact-search certificates.
5. **Spherical stress cones (queue Rank 34, `P698`):** Schlafli product 81 / antipodal 162 / hexagonal 486 kissing lifts, Farkas stress completion, in exact Q + Lean. Geometry sits in GREEN, but kissing / Delsarte language is next to the one observed Delsarte fallback (#40), so run it as an honest `--fail-on-fallback` first attempt and hand off whole on rc=4.
6. **Flag-algebra / SDP exact-rational certificates with a Lean-checked rounding step** for Turan-type and odd-girth density bounds (extends target 1). No flag-algebra session is in the 98, so this is GREEN by policy and unmeasured; treat the first run as the measurement.

Not recommended for 5.6: Erdos #539 (AMBER: 5/6 pass, but the first strike on the problem itself, #66, fell back), Collatz, polytope volumes, anything in the NT / RH / ABC queue rows (Rank 0 and 29 belong to the peers).
