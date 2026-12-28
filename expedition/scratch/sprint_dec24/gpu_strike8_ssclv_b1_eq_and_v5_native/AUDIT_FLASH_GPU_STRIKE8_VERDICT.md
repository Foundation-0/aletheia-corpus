# Audit flash verdict

VERDICT: PASS

Scope: independent blinded 7-gate re-verification of the deliverable package. CPU-only throughout; the deliverable was treated as read-only and all checks ran on a temporary copy that was deleted afterward. No GPU was touched. Companion receipt numbers match the deliverable exactly.

Defects: zero R1 (blocker), zero R2 (major). One R3 (minor): the uncontrolled-board, board-only power disclaimer appears in RESULTS.md and in all 18 raw telemetry files but not in README.md; the audit plan asked for it in both documents.

| Gate | Result | Evidence |
| --- | --- | --- |
| 1 Manifest and hygiene | PASS | 101 manifest entries, 102 files on disk (the manifest excludes itself); hash check exit 0; zero weights, ELF binaries, shared objects, bytecode caches, host paths, tracking IDs and model or agent names (library names appear only in the reference-environment line) |
| 2 CPU replay, 3 modes | PASS | All three modes exit 0; stdout byte-identical across modes; SHA-256 0fb873ea49d3fdefb64df3830de963734a546e6fea62c061bf0a8be1e4876c79 matches the expected value; full script exit 0 |
| 3 CUDA compile | PASS | All 3 kernel files compile for sm_86 under -Wall -Wextra -Werror -Wconversion with exit 0 and zero warnings; zero conditional-graph calls |
| 4 AST security | PASS | 19 Python files parsed; 0 bare asserts, 0 nested-loop variable shadowing, 0 shell=True, pickle, builtin eval/exec, unsafe yaml.load, mktemp, bare except or duplicate imports; 4 heuristic hits were model .eval() mode calls and list-form subprocess use |
| 5 Telemetry and numbers | PASS with R3 | Independently recomputed from raw JSON: 384/384 tokens and 72/72 cache states; 0.895025x speed and 0.901140x efficiency; batch-1 1.255877-1.259455x speed with 0/6,144 flips and 15/15 warmed rounds; batch 64 about 1.20x FAIL, batch 2,048 1.3165-1.3193x PASS; decision KL 0.023902 with 122 vs 123 matches; fusion KL 0.02940090, Top-1 90.5273%, raw PPL 28.8245 vs 28.4251; dense KL 0.06512224, Top-1 88.0859%; peak 5,391 MiB (5.26 GiB) within the 5.8 GiB cap; zero live bytes and 2 MiB exit memory on all 18 stages; disclaimer missing from README.md (R3) |
| 6 Prose gate | PASS | 0 errors and 0 warnings on README.md and RESULTS.md under --dupes --strict |
| 7 Why-peel | PASS | All five findings peeled through the T1-T4 sieve; three concrete falsifiable next experiments proposed in the companion document |

Shipping recommendation: ship after adding the one-line uncontrolled-board disclaimer to README.md. Every headline number reproduces exactly from the raw telemetry, the package is internally consistent, and the blinding holds. The R3 gap is documentation completeness, not data integrity.
