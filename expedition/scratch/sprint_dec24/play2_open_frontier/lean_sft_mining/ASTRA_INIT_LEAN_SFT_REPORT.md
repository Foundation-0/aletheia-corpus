# Init-only Lean 4.37.1 proof exercises

**All three gates passed.** Staged locally in `~/hf-releases/init-lean-437-sft-v1/` for blinded audit. Nothing was uploaded.

| Gate | Evidence |
| --- | --- |
| K-1 | 2,721 exercises on 553 theorems in 35 modules. All five tasks occur in each split. 287 theorems support all five. |
| K-2 | 2,721 of 2,721 restored the exact source bytes. No forbidden axioms or theorem IDs shared across splits. |
| K-3 | 553 of 553 mutations failed in Lean. All 35 restored modules compiled. Independent whole-file trials reproduced 19 of 19 split and mutation combinations, including the diagnostics. |

The release contains 553 full proofs, 443 continuations, 501 hinted proofs, 671 intermediate lemmas and 553 repairs. Intermediate tasks hide 519 typed local facts and 152 earlier helper declarations.

Train has 1,307 rows on 277 theorems. Validation has 597 on 120. Test has 817 on 156. Validation holds out five Eim1Cert modules and shares imported foundations with training. LubellRigidity is the entire test study.

## Census and trust boundary

LubellRigidity has 17 modules, 2,989 lines and 186 written theorems. Its hashes match Foundation-0/math0 revision `f8dc5e401f850b96ea20ad095d327e1253dafb0a`. Eim1Cert has 30 modules, 6,533 lines and 480 written theorems. Its sealed local manifest identifies the contribution. It has no separate Git revision in this build.

Both libraries pin 4.37.1. The local definition checkout pins 4.36.0 and was excluded. The release uses math0's Apache-2.0 terms for both project contributions. Confirm the unpublished snapshot's attribution during the release audit.

Each package root passed `leanchecker --fresh` with all imports. The separate audit checked 2,915 constants. Of 666 written theorems, 144 need no axioms, 354 use only propext, 3 use only Quot.sound and 165 use both. No sorry, admit, native_decide, custom axiom or choice dependency passed. Generated declarations do not count towards scale.

## Why these proofs differ from Mathlib exercises

**T1.** The median guarded file compile took 0.759 s including admission. Reusing the state before a declaration reduced the work to one command, with a median of 6.51 ms across 591 mutation trials. No matched Mathlib run supports a speed ratio.

**T2.** A small import tree alone cannot rule out choice. A tactic can call a lemma whose proof depends on choice. Both studies supply arithmetic helpers, and the audit checks the resulting dependencies.

**T3.** Of 501 hinted proofs, 358 cite a written theorem in the study and 291 cite one in the same module. A row split could expose those answers through earlier context. Module grouping keeps that context together.

**T4.** The resulting tasks favour local arithmetic and finite constructions. Two studies cannot measure transfer to Mathlib automation. No training or generalisation result is claimed.

The miner, six tests and receipts are in `deliverable/`. All three Python modes agreed. Both manifests verified, both prose checks returned 0/0, and offline loading matched the JSONL and Parquet counts. [Riemann-8K, arXiv:2612.32252](https://arxiv.org/abs/2612.32252) inspired the task design only. No code or data was copied.
