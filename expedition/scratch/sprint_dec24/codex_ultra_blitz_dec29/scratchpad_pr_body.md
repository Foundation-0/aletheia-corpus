## What this adds

`studies/complexspinor-span-confidence-256k/`: a self-contained study of whether a frozen pre-argmax pointer-span confidence score can protect a fixed-size retrieval cache during streaming out to 256K bytes, and what an admission threshold on the same score removes.

It ships the CUDA source, all compact evidence tables, a pure-stdlib CPU verifier (`verify_study.py`), a 178-family in-memory mutation campaign (`mutate_study.py`), sealed `SHA256SUMS`, and 3x R4 receipts (`R4.json`, `MUTATIONS.json`).

The two multi-megabyte raw tables are replaced by deterministic compact summaries with their exact row counts and SHA-256 hashes pinned in `RAW_OMISSIONS_PROVENANCE.json`.
WEIGHTS=0; 101 files, about 1.38 MB.
It follows the priority-eviction 128K study in #99.

## Key results

With a hard 32-slot budget (640 B/seq), SPANCONF-32 matches unlimited NL5 replay on all 5,184 long prompts: 1,098/1,152 (95.31%) at 16K and 32K, 1,099/1,152 (95.40%) at 64K, 1,101/1,152 (95.57%) at 128K and 541/576 (93.92%) at 256K. At 256K it evicts zero exact entries in 19,318 replacements, where FIFO-32 evicts 6,216 and falls to 34/576.

TAU-SPANCONF-32 applies the locked cutoff before admission. At 256K it cuts prose writes from 53,152 to 98 (542x) while keeping 541/576 correct, at the cost of one lost answer at 64K.

All five untrained arms show zero archive regression across 11,520 unique archived prompts. The trained gate fails that gate: CONTGATE-32 and CONTGATE-128 each lose 19 answers on the 2K-4K grid and 21 on 4K-8K, 30 distinct losses, all missing required writes.

The registered forecast of a FIFO-128 cliff at 256K is falsified on the sample: streams hold 67-113 distinct native keys, all over 32 and none over 128, so FIFO-128 stays at the unlimited ceiling.

All seven bounded readers win 15/15 seed-batch and 5/5 pooled strict simultaneous comparisons against A-precast. At B=128, SPANCONF-32 delivers 348,968.7 tok/s (58.36x) at 5,944.57 tok/J (79.42x) with a 43.744 MiB peak, against 5,979.1 tok/s, 74.85 tok/J and 4,136.161 MiB for A-precast.

Honest negatives, all verified by the shipped tools: the selected S5 score relies on span geometry (geometry-free S1 admits 5,511 validation prose writes where S5 admits 8 at the same 100% recall); five normalized WikiText sentences overlap the train and test pools (post-lock sensitivity at 256K: 275/292 for SPANCONF, 271/292 for CONTGATE); and neither method rejects negation (173/198 negated

decoys returned by SPANCONF-32, 171/198 by the gate).

## Verification

`verify_study.py` recomputes every claimed metric from the shipped CSV and JSON artifacts: pooled serving rates and strict win counts, the 16K/32K/64K/128K/256K hit rates and write accounting, score separation and tail crossovers, precision-recall operating points at the locked thresholds, the archive grids and loss attribution, parity, energy, prefill, device-operation summaries, the lock

chronology and seals, and in full mode the manifest, WEIGHTS=0 hygiene, bare-assert and stdlib scans, the mutation receipt and the R4 receipt.

`mutate_study.py`: 178 attempted, 178 killed, 0 survivors across 178 families covering all of the above plus manifest, seal, hygiene, source-scan and receipt attacks. Both tools produce byte-identical stdout under `-I -B`, `-I -O -B` and `-I -B -W error` with CUDA hidden, exit 0 and empty stderr; `sha256sum -c SHA256SUMS` passes 100/100.

Posted via an automated research workflow on behalf of ahrazzle.
