# Door 57 staging and replay

These are local QEC Challenge **code-tier** drafts. No PR was opened and nothing was pushed. The package records @ahrazzle as the responsible account from the authenticated GitHub login, and GPT-6 in Codex as the search model and harness. Confirm attribution before filing. The [report](DOOR57_QLDPC_WAVE3_REPORT.md) gives the comparison date, the exact scope and the strongest entries.

## Contents and integrity

Start at this directory. Verify the evidence before regenerating anything. The working checkouts, binaries, host logs, ZIP files and Python caches are outside the file manifest. The ZIP files have separate digests in `ARCHIVES_SHA256SUMS`. The smaller archive has only the patch and filing materials for each code.

```bash
sha256sum -c SHA256SUMS
source env.sh
bash build.sh
python3 audit.py
python3 -I -B verify_door57_qldpc_exact.py --standalone
```

This part is offline. It needs Bash, Python 3.11 or newer and GCC or Clang with the bit-count builtins. The programs are single-threaded. The environment disables CUDA and limits threaded libraries. The release audit compares each new C transcript with the saved result apart from timing, checks the independent outputs, patch payloads, receipts and comparison arithmetic. Running the standalone verifier recomputes the lower bounds from just the submission JSONs. For the detailed proof and the input format see [PROOF.md](PROOF.md).

For each slug, `candidates/<slug>/` contains a canonical schema 0.2 CSS document in `codes/`, an upstream solver certificate in `certs/`, a reproduction note in `notes/`, an extended local `exact.json`, a proposed `TITLE.txt` and a `PR.md` body. The corresponding `patches/<slug>.patch` adds only those first three files. Each patch starts from the same clean base and is intended for a separate PR. The candidate folders and patches are alternative ways of accessing the same three files. Only the 15 inputs in `selection.txt` were staged. Other search files are intermediate results.

## Reproduce the verification

Work on a copy to preserve the recorded receipts. The original workspace uses `.work/main` at the revision below and the existing Wave 2 Python environment selected by `env.sh`. A fresh extraction can provision the same upstream source with Git and uv as follows.

```bash
source env.sh
mkdir -p .work
git -c pack.threads=1 clone --no-checkout https://github.com/unitaryfoundation/qldpc-challenge.git .work/main
git -C .work/main -c checkout.workers=1 switch --detach dbd3b361c63cfc24e0abc45ee9a2d1b05fa59025
export UV_CONCURRENT_BUILDS=1 UV_CONCURRENT_INSTALLS=1
(cd .work/main && uv sync --frozen --extra research && make fast)
export PYOFF="$PWD/.work/main/.venv/bin/python"
```

To repeat all exact checks, mutation tests, the official per-code verifier and the optional matched peer searches, use the following commands from the evidence root.

```bash
source env.sh
bash build.sh
python3 test_exact_c.py
python3 test_verify_door57.py
bash r4.sh
"$PYOFF" replay.py
"$PYOFF" official.py
bash pairs.sh
python3 verify_peers.py > .work/peer-replay.jsonl
```

The [official receipts](results/official/receipts.csv) record exit codes, wall times, SHA-256 hashes and upstream revision. The official CLI validates the witness upper bounds and runs its normal refutation pass. The separate certificate check verifies the file schema and association. The [formula replay](results/replay.txt) checks the submitted matrices against independent expansion of the constructions or recorded transformations, compares C witnesses and every cap, and calls the upstream verification API with the certificate to check the matching lower bounds. The API trusts a solver certificate at that level. Neither it nor the heuristic refutation pass substitutes for redoing the exhaustive proof. Replays may have different runtimes and randomized CLI seeds.

## Reproduce discovery

The search used the frozen `results/search_thresholds.csv` and [initial snapshot](results/search_snapshot.json). Its discovery targets remain separate from the later release inventory.

```bash
source env.sh
bash build.sh
python3 groups.py > .work/tables
.work/search 128 570057 < .work/tables > .work/2bga.jsonl 2> .work/2bga.csv
cmp .work/2bga.csv results/2bga.csv
cmp .work/2bga.jsonl results/2bga.jsonl
cc -O3 -std=c11 cpm/lift.c -o .work/lift
python3 cpm/target12.py > .work/d12.jobs
.work/lift < .work/d12.jobs > .work/cpm12.txt 2> .work/cpm12.log
cmp results/cpm12.log .work/cpm12.log
cmp results/cpm12.txt .work/cpm12.txt
```

See the [lifted-product replay](lp/README.md) and [permutation-block replay](cpm/README.md) for the other deterministic screens. The two empty hit files are expected. Shortening and contraction choices are frozen in `recipes/` so the question of which choices were made does not depend on rerunning exploratory searches. `package.py` regenerates matrices, witnesses, layouts and certificates from the selection and rewrites timings. Use `replay.py` for read-only reproduction.

## Freshness and filing checklist

- [x] Read the actual upstream submission schema and scripts. Inspect main and all open PR diffs by Git blob. Compare the official CSS cell and the CSS frontier across every locality, and include all claimed distances. See [inventory conventions](results/inventory/README.md).
- [x] Check for slug conflicts, four-parameter ties, official fingerprints, graph warnings and certified side-by-side placements. Check the entire batch for internal conflicts. Run upstream candidate validation and the enforced frontier script. The candidate validator was run without repeating the separately executed CLI refutation.
- [x] Obtain exact X and Z bounds, all 240 adversarial rejections, and the per-code CLI, formatting and certificate receipts. Check all six [matched peer audits](results/peers/) and their [peer minima](results/exact_peers.jsonl).
- [x] Apply-check each patch separately, test prose, authorship, added blobs, family tags and submission scope, then check the combined tree for size, consistency and orphaned files. See [status](results/staging/status.csv).
- [ ] Immediately before filing, refresh main and all open PRs. Recheck changes to the verifier and all comparator references, update the dated PR drafts as needed, and withhold any new conflict. Use one independent branch per code.
- [ ] Follow the current [QEC Challenge submission instructions](https://github.com/unitaryfoundation/qldpc-challenge/blob/31ccd0826fc99ba045bf4f05dd33433653328d9a/SUBMIT.md). Run the normal submit validation, the full deep gate and the body preflight for each intended PR. Preserve each solver certificate, layout, both witnesses and the provenance. Supply the appropriate matched audit with `--peer-audit` for a distance-only gain. Do not claim a randomized survival count from the exact search. No submit command, full deep gate, full preflight or hosted CI result is included here.

For a read-only freshness query run `"$PYOFF" inventory.py current`. A changed listing returns one. To regenerate the comparison and local staging receipts, run `bash fresh.sh` on a copy. It uses Git and an authenticated GitHub CLI, compares the solver-facing upstream sources between revisions, and stops on a difference for review. The scratch checkouts under `.work/` are disposable. For a local patch rehearsal in a separate clean checkout, the following example leaves the source tree unchanged.

```bash
slug=150-30-11-b
git -C .work/stage apply --check "$PWD/patches/$slug.patch"
```

The full `./qldpc gate codes/<slug>.json` and `./qldpc preflight --body-file <absolute-body-path>` belong on the actual individual submission branch. Main and open PRs can change between staging and filing. No circuit schedule, circuit fault distance or logical failure rate is certified.
