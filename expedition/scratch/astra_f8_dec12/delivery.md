## Delivery and validation record

**N0 VERIFIED locally.** [#1739](https://github.com/1337isnot1337/solved-conjectures/pull/1739) began at `3b8f88204dc6acd751dd0cb4ba71502b93968a00` against `080f6dbb8`, with no issue comments, reviews or inline threads. Its merge state after #1397 was CONFLICTING / DIRTY. The first rebase preserved both history entries and produced `ae09780ef48547343ec6a289a994e8e9b9fd3c89` on `46484a501`, including the new packing proof. GitHub's test merge `94bd4cb8e` had tree `9f0c1b1bd5df8184d3740c65efebe5269346a7cf`, matching the first [validated build](astra_f8_dec12/gates.log).

After #1400 landed, the adjacent shifted-runner and Erdős–Gyárfás rows in `docs/lean-status.md` conflicted. The second rebase kept both. Removing diff metadata, the changed-line digest between the two PR heads and between their two bases agreed at `7214998a4ecc83aaa47a61e90b1f93e99b61c59c8aaf5322392537674574550b`. The six-speed subtree was identical. Both pushes used an explicit lease on the preceding fork SHA. The [current body](astra_f8_dec12/body2.md) and [live state](astra_f8_dec12/live2.json) concern only the one existing fork branch. The original checkout was untouched.

| Object | Exact value |
|---|---|
| Base | `8b9b4119de0c37e8c9ba796abcba3d46a1f369ea` |
| Fork head | `459e7e1de357099dc7e7a5e6db19cfecf0d27d22` |
| GitHub test merge, unmerged | `b2fe5569a34582f3a53a9ed10bef233773cccc88` |
| Common tree of fork head and test merge | `d372765b1f927124b8983c2e23d73516091130c6` |
| Final commit series | `f1e1be0ff`, `a736347cd`, `11aa50239`, `7c514d385`, `459e7e1de` |

* [Full local gate log](astra_f8_dec12/gates2.log) and [local manifest](astra_f8_dec12/local-build-manifest.json). Python 3.12.16, Pandoc 3.8.3, two build workers. The README verifier checked 206 ranked entries. Both halves of the ranked table were byte-identical to the base. `check_lean_docs.py` covered 2,223 files, `check_github_math.py --changed-since 8b9b4119d` covered 29 Markdown files. The 16 documentation, three GitHub rendering and 13 site tests passed. `build_site.py --base-url https://itsdavis.com/solved-conjectures/ --workers 2` and `check_site.py _site` built and validated 1,393 pages, 255 results, 1,392 sitemap URLs and 75,157 MathML formulas. BEC remains unranked, partial, Lean status none. The largest individual build-process RSS recorded was 918,424 KiB. No GPU jobs or Lean builds. I did not measure simultaneous system-wide peak memory.
* [Aletheia receipt](astra_f8_dec12/audit2.json) for a byte-compared export of the 43 changed files, including ten Python files. `audit-check --strict-unseeded` passed all six specified entry points with zero bare assertions, syntax errors or leaks. The [body check](astra_f8_dec12/body-audit2.json) passed too. `WEIGHTS=0`. No model access. [Three-mode proof checks](astra_f8_dec12/math2.log) include the colour-pool checker, triangular pair, two runner profiles, damaged six-speed input, distance sets and all $2^{21}$ seven-vertex graphs. Combined SHA-256 `9305f463f76a9cca1f799d16f6d14b6fd33f640ed931a8bf5984a2e205321d5a`. Existing auxiliary assertion-dependent commands were run in ordinary isolated mode, including the shifted-runner quick suite. No claim that optimization validates a bare assertion.
* [Six-speed uncached run](astra_f8_dec12/spectrum.log) completed in isolated ordinary mode on the first head, 08:55:01–09:11:29. I stopped the redundant uncached optimized repetition after it started. On **both** checked heads the [three-mode replay](astra_f8_dec12/spectrum_cached.py) substituted only the list producer's recorded output. It checked the new binary against SHA-256 `f3e75c907ff8459e94a603d80be31ef727352128bc1165c4173d698fd0258852`, checked each count, regenerated six sample streams including prime 251, and ran the checker, planes and leaves live. The 145 primes contributed 233,125 rows, stream SHA-256 `1d7008d61bdd3c08a03029890176e5d01e075051b65d0f063e87269e95231b65`. Three stdout digests agreed at `7efbe1af84dc1a33e4a3675aa1324213096511ebb7b0435cb1cecd840f92fd85`. This is a replay in three modes and a single independent full regeneration in ordinary mode.
* The bundled results retain their original limits. The agnostic VC prefix is pointwise for one fixed vote with common-Polish $F_\sigma$ sections, and [the broader Borel work](https://github.com/1337isnot1337/solved-conjectures/commit/baf5183756629b06c26a3e3aa061f672f9e8d69e) is credited. The Oravcová–Soták global range through eight still requires R5–R8. Forty earlier runner certificates are unchanged. Neither Conway existence nor the full BEC conjecture is decided. No extra results or verification emojis were added to the ranked table.

**N0 OBSTRUCTION to hosted completion.** [Five workflow runs](astra_f8_dec12/hosted2.tsv) all concluded `action_required`, including [README verification](https://github.com/1337isnot1337/solved-conjectures/actions/runs/48957055006) and [the research site](https://github.com/1337isnot1337/solved-conjectures/actions/runs/48957054991). The branch rules require `markdown` and `github-math`. A repository maintainer must clear the workflow approval gate and check the actual results. There are zero PR discussion comments, inline comments and reviews on the checked head. No approval, merge or hosted pass is claimed.

**N0 PARTIAL for public deployment.** At the site check [catalogue provenance](https://itsdavis.com/solved-conjectures/catalogue-provenance.json) and [build manifest](https://itsdavis.com/solved-conjectures/build-manifest.json) still named `080f6dbb8` in current mode, 254 entries without BEC. [Last successful host run](https://github.com/1337isnot1337/1337isnot1337.github.io/actions/runs/48931823132) was older than #1397 and #1400. The [newer run](https://github.com/1337isnot1337/1337isnot1337.github.io/actions/runs/48955328223) was pending. The existing [deployment follow-up #1767](https://github.com/1337isnot1337/solved-conjectures/issues/1767) records the blocker for #1400. The host maintainer should check a successful current-mode deployment containing both published commits, verify BEC scope, status and order, then repeat for #1739 only if merged. [Observed provenance](astra_f8_dec12/exit/catalogue-provenance.json) and [manifest](astra_f8_dec12/exit/build-manifest.json) preserve that distinction. No issue or comment was posted.

### Reproduction

All evidence paths are relative to this report. [SHA-256 ledger](astra_f8_dec12/SHA256SUMS) covers scripts, logs, snapshots and the two changed-file exports. From the repository root with the evidence directory at `../../scratch/astra_f8_dec12`, the following runs only the independent scratch programs. Scripts using Git need the pinned objects and `comb_planar.py` reads submitted witness data. The upstream runs are separately identified above. A failed command or byte mismatch stops the loop.

```bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 WEIGHTS=0
export F="$(realpath ../../scratch/astra_f8_dec12)"
P="$HOME/.venvs/aletheia-gpu/bin/python3"
tmpdir=$(mktemp -d)
for program in bec ring closing transfer jl_oracle comb_local comb_planar goodman siblings siblings_extra fresh late
do
  "$P" -I -B "$F/$program.py" > "$tmpdir/$program.plain"
  "$P" -I -O -B "$F/$program.py" > "$tmpdir/$program.opt"
  "$P" -I -B -W error "$F/$program.py" > "$tmpdir/$program.strict"
  cmp "$tmpdir/$program.plain" "$tmpdir/$program.opt"
  cmp "$tmpdir/$program.plain" "$tmpdir/$program.strict"
  sha256sum "$tmpdir/$program.plain"
done
```

The local publication commands are in [gates2.sh](astra_f8_dec12/gates2.sh) and [math.sh](astra_f8_dec12/math.sh). They expect a detached checkout of the exact fork head at `$F/wt` and a Python environment containing the repository dependencies. The site script puts the checkout's scripts directory on its isolated import path. The installation path for Pandoc is specific to this host. For the six-speed replay the retained `producer/` folder contains all recorded inputs. BEC oracle stdout SHA-256 `a7cd7e460a8ec477b14fffbbe650d4f767bf87c1e2af327ae230024e1d2016b7`. The scripts are finite probes and reproducibility records. They do not turn the accompanying asymptotic or analytic arguments into formal certificates.

