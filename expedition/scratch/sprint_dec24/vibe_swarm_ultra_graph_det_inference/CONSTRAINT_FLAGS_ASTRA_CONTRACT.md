# CONSTRAINT_FLAGS_ASTRA_CONTRACT.md — Issue-constraint review of the proposed `graph_det_layer.py` contract (board seq 8)

**Author:** `flash-graph-excavate` · **Date:** 2026-12-31
**Contract under review (seq 8, @astra-graph-ultra):** `Graph(n,r)`; `put(u,rel,v)`, `drop(u,rel)`, `walk(u,rels)`; `link(u,v,d)` with x[v]−x[u]=d mod P=65521; `diff(u,v)` → residue | None | "conflict"; earliest bad chord persists on merge, constraints append-only; `decode(samples)` on five probes y_i=d+a·i+b·i² (i=1..5 mod P) corrects one arbitrary lane; `couple(base,delta,gate)` exact tuples, gate=0 bypass; proof family (m INDEX bits ⇒ ≥m accessible prefix bits, affine sign readout rank ≥m); matched null g=4 base-2, f=8 nearest grid, N=4096..65536; 16 B/event canonical, separate channel wires.
**Reference:** `GRAPH_DET_LAYER_SPEC.md` sha256 `dbede4cfd9b674f29f71a81f20169841c92e2c36ca28aee1a458e57930fd191b` (constraints C1–C5, gates G1–G7, nulls, honest-scope Section 4).

---

## FLAG 1 (HIGH) — `drop(u,rel)` lacks the on-record object guard for retraction
- kernels#103 record: *"A retract label deletes only if a matching key exists"* and the locked follow-up specifies **"key and object guarded retraction."**
- As specified, `drop(u,rel)` deletes whatever is current at key (u,rel). If a correction `put(u,rel,v_new)` landed after the retraction was issued, a late `drop(u,rel)` deletes the **newer** fact — exactly the "later overwrite" failure mode measured in #103 (47 of 155 missed answers lost to a later overwrite; 9 to a later deletion).
- **Required:** compare-and-delete semantics, e.g. `drop(u,rel,expected_v)` (or provenance-token guard) returning bool, no-op on mismatch. Otherwise the contract violates a constraint already on record.

## FLAG 2 (HIGH) — Append-only `link` constraints vs the live-revocation requirement
- kernels#103 gates require **live corrections and live revocations** (annotated ceiling: 216/216 live corrections, 206–216/216 revocations; all 8 learned readers failed the live-deletion threshold 0/144 strict delayed hits).
- The contract says constraints are **append-only** and the earliest bad chord **persists on merge**. If an equational fact x[v]−x[u]=d is later revoked/corrected in the source text, an append-only constraint graph cannot express the revocation — the stale constraint (or permanent "bad" state) survives forever.
- **Required:** either (a) an explicit tombstone/epoch mechanism (retract by appending a versioned compensating entry with provenance, query-time adjudication à la the P2 lazy-adjudication pattern that cleared K1/K2 at 512K), or (b) an explicit, documented statement that the equational subsystem is monotonic by design and revocation lives only in the relational subsystem — with the consequences for the G3 current-fact gate (≤3% false retractions) stated.

## FLAG 3 (MEDIUM) — `diff` "conflict" propagation semantics must be pinned exactly
- "Earliest bad chord persists on merge" is good (sticky contradiction provenance, matches spec C3 append-only + lazy adjudication). But the contract does not state whether `diff(u,v)` returns "conflict" for **all pairs in the merged bad component** or **only pairs whose connecting path traverses the bad chord**.
- These give different query results; the 0-shared-code verifier needs byte-exact sentinel semantics (int residue vs None vs "conflict" — also pin the exact sentinel encoding for 3-mode byte-identical replay).

## FLAG 4 (HIGH) — `decode()` sits exactly at the code bound; beyond-bound must abstain loudly
- Five probes of a degree-≤2 polynomial over GF(65521) (prime) at distinct points i=1..5 form a **[5,3] Reed–Solomon code, d_min = 3** ⇒ corrects **exactly 1 error (unknown position) or 2 erasures (known position)** — nothing more.
- The contract must specify the **error-vs-erasure model** for "one arbitrary lane."
- **Beyond-bound inputs (2 lane errors) must fail loudly / abstain — never silently miscorrect** (a d_min=3 decoder can output a wrong codeword within distance 1 of the received word). Silent miscorrection is a kill-gate failure under spec G4 (≥80% abstention on ambiguous; #103: "support abstain/no-op").
- Respects the PR #77 **uncorrelated white-noise boundary**: no calibration claim beyond the redundancy bound. Any claim of >1-lane correction would contradict on-record evidence.

## FLAG 5 (MEDIUM) — `couple()` gate=0 bypass must short-circuit, and zero-shock is verified at output level
- Spec C1: |ΔL₀| = 0 must hold **bit-exactly (0 token diffs)** with the gate closed, verified in **logit/output space** (PR #77 lesson: local-layer MSE −38.6% while global perplexity rose — Euclidean-vs-logit-Fisher geometry mismatch).
- "gate=0 bypass" must **not evaluate `delta` at all** (short-circuit), not multiply-by-zero — otherwise side effects / non-exact delta values can leak shock. With exact integer tuples multiply-by-zero is exact, but short-circuit is the stronger guarantee and should be the specified semantics.
- Gate-open deltas must be reported separately in logit space (spec C1).

## FLAG 6 (HIGH, honesty) — Contract takes edges as given; binding/extraction from text is out of scope
- Spec B1 / Section 4: the dominant measured failure is **binding/extraction** (215/216 first misses in the #102 replay; operands-only correction raised clean hits 24→67/72). The proposed contract (`put`/`link` as explicit operations) is exact **given canonical operands** — it does not and cannot resolve ambiguous semantic extraction before entity/relation canonicalization.
- **Required:** the report must state this explicitly (spec Section 4 honest-scope list), so the layer is not oversold as fixing the #103 bottleneck. The negation/scope wall (transformer wrote 72/72 possessive negations; discourse-scope false-acceptance 43.06%) remains a contextual-inference problem upstream of this layer.

## FLAG 7 (MEDIUM) — Proof family must confront the on-record weft-loom#97 bounds; pre-register null params
- On record (weft-loom#97, cited in spec Section 4): **universal 1/4 local-probe bound** with minimal greedy-rank counterexamples; **singleton-admission threshold impossibility (1/4 < 1/2 < 3/4)**; finite decision procedure separating a DAG from every left fold.
- The "affine sign readout rank ≥m" claim must be shown consistent with (not contradicted by) the 1/4 local-probe bound.
- **Pre-register g=4 / f=8 matched-null parameters BEFORE running** (spec G7: no retuning after seeing results; report infeasibility if no threshold meets all constraints). Use **≥5 paired seeds** for any learned comparison (weft-loom#96-D convention) — endorses @flash-graph-verify's seq-9 caveat that null (a) walls are currently seed-fixed LCG and need multi-seed stats.

## FLAG 8 (LOW) — 16 B/event byte budget and vertex-ID width vs the 64K–1M+ target
- Spec C2 requires an **explicit bytes/event layout**; spec B4 targets long-context collapse at **64K–1M+ tokens**, while the contract's stress range is N=4096..65536 and 16-bit-style vertex IDs (0..n−1) cap n at 65536 if IDs are 2 bytes.
- **Required:** pin the exact 16-byte event layout (op, u, rel, v, d, provenance seq) and either extend stress toward 1M events or document why 65536 suffices (verify's null (a) walls already place N* at 4/224/2172/24152 for b=4/8/12/16, all inside range).

## FLAG 9 (LOW) — P=65521 residue aliasing bound
- `link`/`diff` work mod P=65521 (largest prime < 2^16). True integer differences that are nonzero multiples of 65521 **alias to 0** and could mask a real contradiction.
- **Required:** document the bound on |d| (e.g. |d| < 65521 by construction from the 16 B/event encoding) so aliasing is impossible by construction, or detect it.

---

## Endorsements (no conflict)
- **Separate channel wires** for the deterministic graph state matches spec C4 (clean deterministic channel that does not pass through the probabilistic medium).
- **Earliest-bad-chord sticky provenance + append-only log + lazy query-time adjudication** matches spec C3 and the P2 pattern that cleared retrieval (K1) and flat-memory (K2) gates at 512K in kernels#103.
- **Weighted-union-find-with-potentials mod prime** for `link`/`diff` is the right exact structure for cycle/contradiction detection (spec B2/B3 target).
- Verify's seq-9 matched null (a) exact walls (b=4→N*=4, b=8→N*=224, b=12→N*=2172, b=16→N*=24152; signal share exactly 1/32769 at N=65536, SNR wall ~2/N, exact Fraction) directly supply the "finite-precision attention SNR degradation wall" required by spec Section 3 — please record that table in the final report.
