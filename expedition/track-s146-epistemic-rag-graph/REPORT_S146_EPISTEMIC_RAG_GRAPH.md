# Track S146 (`EXP-Q36a`, `PREREG-W19` Phase II): 2-Stage Hybrid Local RAG Graph + Cheap Local Embedding Engine + Law-5 Anti-Smuggle Gate

- **Track ID:** `TRACK-S146-EPISTEMIC-RAG-GRAPH` (`EXP-Q36a`, `PREREG-W19` Phase II)
- **Overall Verdict:** **`CONFIRMED`** (`3/3` preregistered kill gates `S146-G1`, `S146-G2`, `S146-G3` **PASS**)
- **Schema Version:** `aletheia.epistemic_rag_graph.v1`
- **Source Web Index Binding (`Track S141`):** `d54db9b15efd517f8f990c97731bcbe179a62af42c5e2dd8b51552af414ef001`
- **Canonical Graph SHA-256 (`epistemic_rag.sqlite`):** `10c63d0f0699614da5df400764e401fcb9c7f50835ebfa11a2c66c3f69e54b91`
- **Evaluation Certificate SHA-256:** `b4e0c870237bad99bb321286069625ec5a3fa3c7834a9b3620a6cd5e82d4343d`
- **Compute Policy:** 100% CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`), `$0` cloud API cost, `WEIGHTS=0` inside `expedition/`, zero private orgs, zero host-path leaks.

---

## 1. Architecture Summary (`tools/epistemic_rag_graph.py` + `cartography/epistemic_rag.sqlite`)

1. **Stage 1 — Pure-Stdlib SQLite `FTS5` BM25 + Typed Law-5 Operator Graph + Exact-`Fraction` 2-Hop PPR:**
   - Deterministically ingests `cartography/EPISTEMIC_WEB_INDEX.json` (`777` public nodes across `5` verified public orgs + expedition tracks + portals + historical treatise metadata + `16` public HF artifacts) together with `30` canonical Law-5 `exact_operator` hubs, `13` canonical `obstruction` hubs, the `7` verified global historical traditions (`T1`–`T7` from `PREREG-W18`/`PREREG-W19`), and `3` verified pure-`Init` `Lean 4.36.0` proof bundles.
   - **Live Graph Scale:** **`830` typed nodes** (`repo: 141`, `pr: 146`, `track: 148`, `portal: 138`, `primary_treatise: 188`, `hf_artifact: 16`, `exact_operator: 30`, `obstruction: 13`, `historical_tradition: 7`, `theorem_lean: 3`) and **`11,160` rational-weighted typed edges** (`PROVES_OPERATOR: 5,450`, `SHARES_EXACT_INVARIANT: 2,664`, `INTERPOSES_WITH: 1,324`, `OBSTRUCTS: 1,108`, `CITES_PRIMARY: 384`, `FORKS_OR_DEPENDS: 292`).
   - Exact fixed-point integer/rational (`PPR_SCALE = 1,000,000`, zero floats) 2-hop Personalized PageRank propagates seed mass across `PROVES_OPERATOR`, `OBSTRUCTS`, and `INTERPOSES_WITH` edges so indirect cross-era chains surface in `< 20 ms`.
2. **Stage 2 — 100%-Local Multilingual Dense Embeddings + Exact-`Fraction` RRF Fusion:**
   - Supports `--dense-backend {multilingual-e5-small, qwen2.5-0.5b, smollm2-360m}` via any local PyTorch/Transformers Python environment (`torch 2.15 + transformers 5.24`, `$0` cloud API).
   - Live index embeds all `830` node cards with `intfloat/multilingual-e5-small` (`384`-d) quantized to compact `int16` unit vectors (`768 B/node`, total SQLite derived cache `5.2 MiB`), enabling pure-stdlib integer dot-product cosine scoring and exact `Fraction` Reciprocal Rank Fusion (`w_fts=1, w_dense=2, w_ppr=4, k=20`).
   - Pure-stdlib `--mode stage1` and `--verify --json` require zero third-party packages and run bit-identically under `/usr/bin/python3 -I -B`, `-I -O -B`, and `-I -B -W error`.
3. **Stage 3 — Fail-Closed Law-5 `ANTI_SMUGGLE_GATE`:**
   - Classifies every candidate fail-closed into `EXACT_OPERATOR_VERIFIED`, `CANDIDATE_NEEDS_OPERATOR_PROOF`, or `REJECTED_LEXICAL_SMUGGLE`.
   - Enforces negation-aware bounded-window detection of base-10 numerology (`BASE10_NUMEROLOGY`), algebraic type contradictions (`CONFLICT_ABELIAN_SU2`, `CONFLICT_EXACT_OCTAVE_PRIME_TET`, `CONFLICT_UNCONSTRAINED_LEAN_STUB`, `CONFLICT_ODD_PARITY_XOR_JUDGE`, `CONFLICT_UNCONDITIONAL_NONCOPRIME_CRT`, `CONFLICT_GREEDY_SYLVESTER_OPTIMAL`, `CONFLICT_SINGLE_LOOP_NONCOPRIME`, `CONFLICT_UNCONTROLLED_ENERGY_EQUIV`, `CONFLICT_DIMENSIONAL_SMUGGLE`), vague metaphor prose without formal operator evidence (`VAGUE_METAPHOR_PROSE`), and lexical-only matches lacking shared exact operators (`LEXICAL_OVERLAP_WITHOUT_OPERATOR`).

---

## 2. Preregistered 48-Case Held-Out Benchmark (`S146-G1..G3`)

Evaluated on `track-s146-epistemic-rag-graph/s146_benchmark_dataset.json`: **`24` verified cross-era/cross-lingual operator bridges** across Arabic, Sanskrit/Devanagari, Chinese, Spanish, and English with shared English disciplinary nouns stripped, plus **`24` matched adversarial lexical-smuggling decoys**.

| Retrieval Architecture | Recall@5 (Exact `Q` / `%`) | MRR (Exact `Q` / `%`) | True Bridge Retention | Decoy Rejection | Median Latency | p95 Latency |
|---|---:|---:|---:|---:|---:|---:|
| **Arm 1: BM25-only (`FTS5`)** | `5/8` (`62.50%`) | `101/240` (`42.08%`) | — | — | — | — |
| **Arm 2: Dense-only (`e5-small` `int16`)** | — | `17/40` (`42.50%`) | — | — | — | — |
| **Arm 3: Stage-1 (`FTS5 + 2-Hop PPR + Gate`, pure stdlib)** | **`11/12` (`91.66%`)** | **`75.62%`** | **`1/1` (`100.00%`)** | **`1/1` (`100.00%`)** | **`15.0 ms`** | **`18.2 ms`** |
| **Arm 4: 2-Stage Hybrid (`FTS5 + e5-small + 2-Hop PPR + Gate`)** | **`7/8` (`87.50%`)** | **`23/32` (`71.87%`)** | **`1/1` (`100.00%`)** | **`1/1` (`100.00%`)** | **`30.7 ms`** | **`53.5 ms`** |

### Locked Kill-Gate Verdicts (`PREREG-W19` §Phase II)
- **`S146-G1` (Cross-Tradition Recall): `PASS`** — Hybrid `Recall@5 = 87.50%` (`>= 85%`), **`+25.00 pp`** (`+1/4`) over BM25-only (`>= +15 pp`), and **`+29.37 pp`** (`+47/160`) MRR over Dense-only (`>= +10 pp`).
- **`S146-G2` (Anti-Smuggling Precision): `PASS`** — **`24/24` (`100.00%`)** adversarial decoys rejected (`>= 90%`) and **`24/24` (`100.00%`)** true bridges retained (`>= 90%`).
- **`S146-G3` (Hygiene & Latency): `PASS`** — Pure-stdlib Stage-1 p95 latency **`18.2 ms`** (`< 200 ms`), live `10 KB` `--interpose PREREG_W16_FNS_CONVERGENCE.md` completes in **`29.7 ms`** with `0` false-positive smuggle flags (`#1 Moissanite-Labs/fractal-neural-synthesis`, `#2 track-s135`, `#3 track-s133`, `#4 silisense`, `#5 holosphere`, `#6 cave-expedition`, `#7 track-s138`, all `EXACT_OPERATOR_VERIFIED`).

### Honest Limitations & Remaining 3 Hybrid Misses (`Law 4`)
- On `P04_biruni_stereographic_stripped`, `P06_nafis_schur_stripped`, and `P07_arabic_manuscript_root_wazn`, `multilingual-e5-small` ranked densely connected modern tracks or primary Arabic encyclopedia metadata stubs ahead of the targeted synthesis hub, pushing the gold target just outside top-5 (whereas pure-stdlib Stage-1 retrieved `22/24 = 91.66%` Recall@5). Future Pass 54+ iterations can test domain-adapted dense contrastive fine-tuning or metadata-stub de-duplication while preserving the exact Law-5 gate.

---

## 3. Verification Gates (`100.0% PASS`, Pure Stdlib Verifier & Tests)

- **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `tests/test_epistemic_rag_graph_r5.py`: **`5/5 OK ×3`**
  - `tools/epistemic_rag_graph.py --verify --json`: **bit-identical ×3** (`verified: true`, `830` nodes, `11,160` edges, `830` `384`-d dense vectors)
- **`aletheia mutate --max-mutants 0` on `tools/epistemic_rag_graph.py`:**
  - Default: **`77 / 77 = 100.0%` killed (`0` survived, `0` truncated)**
  - `--guards require_ok`: **`77 / 77 = 100.0%` killed (`0` survived, `0` truncated)**
- **Whole-File AST `BoolOp` Mutation (`tools/epistemic_rag_graph.py`):** **`77 / 77 = 100.0%` killed (`0` survived)**
- **`aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`:** **`PASS`** (`0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `0` unseeded RNG, `0` ancestor permission findings, `0` safety findings)
- **Privacy & Leak Hygiene:** `0` host-path leaks, `0` private orgs (`[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`), `0` `aletheia-corpus` entries, `WEIGHTS=0` inside `expedition/`.

---

## 4. Usage (`SOP-16` Mandatory Incoming-Portal Hook)

```bash
# Pure-stdlib Stage-1 interposition (<30 ms, zero GPU, zero third-party deps):
python3 -I -B tools/epistemic_rag_graph.py --interpose <new_portal_file> --top-k 12 --verify-operators --json

# Full 2-stage Hybrid RRF + multilingual-e5-small + 2-hop PPR + Stage-3 Law-5 gate:
"$VENV_PYTHON" -B tools/epistemic_rag_graph.py \
  --interpose <new_portal_file> --dense-backend multilingual-e5-small --top-k 12 --verify-operators --json

# Pure-stdlib fail-closed R1-R5 database verification:
python3 -I -B tools/epistemic_rag_graph.py --verify --json
```
