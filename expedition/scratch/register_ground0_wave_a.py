#!/usr/bin/env python3
"""Register the 5 Wave A pure-Init Lean 4.36.0 packages in Foundation-0/ground0."""
import argparse
import hashlib
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path.home() / "Projects" / "expedition" / "publish" / "ground0"

ORACLE_DESC = {
    "C11": "compiled and executed C11 reference implementation",
    "CUDA": "measured on GPU hardware",
    "Lean4": "machine-checked by the Lean kernel",
    "empirical": "measured against real-world data or instrumentation",
    "exact-Q": "exact rational / integer certificate, no floating point",
    "methodology": "documented, replayable process rather than a numeric oracle",
}


def canonical(obj) -> str:
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def list_pkg_files(repo_dir: Path, pkg_rel: str) -> list[str]:
    base = repo_dir / pkg_rel
    out = []
    for p in sorted(base.rglob("*")):
        if not p.is_file():
            continue
        if ".lake" in p.parts or "__pycache__" in p.parts or p.suffix in {".pyc", ".olean"}:
            continue
        out.append(p.relative_to(repo_dir).as_posix())
    return sorted(set(out))


def git_commit_dates_utc(repo_dir: Path, sha: str) -> tuple[str, str]:
    r = subprocess.run(
        ["git", "-C", str(repo_dir), "show", "-s", "--format=%at %ct", sha],
        capture_output=True,
        text=True,
        check=True,
    )
    at, ct = (int(x) for x in r.stdout.strip().split())
    fmt = "%Y-%m-%dT%H:%M:%SZ"
    return (
        datetime.fromtimestamp(at, tz=timezone.utc).strftime(fmt),
        datetime.fromtimestamp(ct, tz=timezone.utc).strftime(fmt),
    )


def make_entry(
    *,
    slug: str,
    title: str,
    topic_folder: str,
    origin_repo: str,
    sha: str,
    author_utc: str,
    committer_utc: str,
    pr_num: int,
    key_files: list[str],
    theorem_count: int,
    summary: str,
    verification_summary: str,
    novelty_scope: str,
    license_spdx: str = "MIT",
) -> dict:
    kf = sorted(set(key_files))
    return {
        "author_date_utc": author_utc,
        "committer_date_utc": committer_utc,
        "key_file_permalinks": [f"https://github.com/{origin_repo}/blob/{sha}/{f}" for f in kf],
        "key_files": kf,
        "license": license_spdx,
        "merge_status": "pull-request-head-pending-merge",
        "novelty_scope": novelty_scope,
        "novelty_tier": "N1",
        "oracle_type": "Lean4",
        "origin_commit_sha": sha,
        "origin_commit_url": f"https://github.com/{origin_repo}/commit/{sha}",
        "origin_ref": f"pull/{pr_num}/head",
        "origin_repo": origin_repo,
        "original_published_utc": author_utc,
        "preservation_label": "preservation-critical",
        "preservation_tag": f"preserve/ground0/{slug}",
        "preservation_tag_url": f"https://github.com/{origin_repo}/releases/tag/preserve/ground0/{slug}",
        "pull_request_url": f"https://github.com/{origin_repo}/pull/{pr_num}",
        "slug": slug,
        "summary": summary,
        "theorem_count": theorem_count,
        "title": title,
        "topic_folder": topic_folder,
        "verification_summary": verification_summary,
    }


def render_topic_entry_md(e: dict) -> str:
    repo = e["origin_repo"]
    sha = e["origin_commit_sha"]
    pr_url = e["pull_request_url"]
    pr_num = pr_url.rsplit("/", 1)[-1]
    state_line = f"pending merge ([`{repo}#{pr_num}`]({pr_url}), ref `{e['origin_ref']}`)"
    lines = [
        f"## {e['title']}",
        "",
        f"- **Slug:** `{e['slug']}`",
        f"- **Original Published Date & Time (ISO-8601 UTC):** `{e['original_published_utc']}`",
        f"- **Author date (UTC):** `{e['author_date_utc']}` &nbsp;|&nbsp; **Committer date (UTC):** `{e['committer_date_utc']}`",
        f"- **Originating commit:** [`{sha}`]({e['origin_commit_url']})",
        f"- **Preservation tag:** [`{e['preservation_tag']}`]({e['preservation_tag_url']})",
        f"- **Preservation label:** `{e['preservation_label']}` (`#B60205`)",
        f"- **Origin repository:** [`{repo}`](https://github.com/{repo}) (public)",
        f"- **Publication state:** {state_line}",
        f"- **Originating license (SPDX):** `{e['license']}`",
        f"- **Novelty tier:** `{e['novelty_tier']}` &nbsp;|&nbsp; **Oracle:** `{e['oracle_type']}` - {ORACLE_DESC[e['oracle_type']]}",
        f"- **Theorems indexed:** {e['theorem_count']}",
        "",
        f"**Discovery.** {e['summary']}",
        "",
        f"**Verification.** {e['verification_summary']}",
        "",
        f"**Law-4 novelty and scope.** {e['novelty_scope']}",
        "",
        "**Key files at the originating commit.**",
        "",
    ]
    for kf, url in zip(e["key_files"], e["key_file_permalinks"]):
        lines.append(f"- [`{kf}`]({url})")
    lines.append("")
    lines.append("---")
    lines.append("")
    return "\n".join(lines)


def update_topic_readme(folder: str, all_entries: list[dict], new_entries: list[dict], total_theorems: int) -> None:
    path = ROOT / folder / "README.md"
    txt = path.read_text(encoding="utf-8")

    # 1. Update entry count in blockquote header
    import re
    txt = re.sub(
        r"(> Topic `" + re.escape(folder) + r"` of \[Ground Zero\]\(https://github\.com/Foundation-0/ground0\)\. )\d+( verified public entries\.)",
        rf"\g<1>{len(all_entries)}\g<2>",
        txt,
        count=1,
    )

    # 2. Update or insert pure-Init theorem count banner
    banner_re = re.compile(r"\*\*Pure-Init Lean 4\.36\.0 theorems in this topic: \d+\.\*\*")
    banner = f"**Pure-Init Lean 4.36.0 theorems in this topic: {total_theorems}.**"
    if banner_re.search(txt):
        txt = banner_re.sub(banner, txt, count=1)
    else:
        txt = txt.replace("\n## Contents\n", f"\n{banner}\n\n## Contents\n", 1)

    # 3. Rebuild Contents table from sorted all_entries
    table_lines = [
        "## Contents",
        "",
        "| # | Result | First published (UTC) | Tier | Oracle |",
        "| ---: | --- | --- | --- | --- |",
    ]
    for idx, e in enumerate(all_entries, 1):
        suffix = " (pending merge)" if e["merge_status"] == "pull-request-head-pending-merge" else ""
        table_lines.append(
            f"| {idx} | [{e['title']}](#{e['slug']}){suffix} | `{e['original_published_utc']}` | `{e['novelty_tier']}` | `{e['oracle_type']}` |"
        )
    new_table = "\n".join(table_lines) + "\n\n---"
    txt = re.sub(r"## Contents\n\n\| # \|[\s\S]*?\n\n---", new_table, txt, count=1)

    # 4. Append new entry sections before the footer
    footer_marker = "\n\nMachine-readable metadata for every entry above:"
    if footer_marker not in txt:
        raise RuntimeError(f"Footer marker missing in {folder}/README.md")
    new_blocks = "\n".join(render_topic_entry_md(e) for e in new_entries)
    txt = txt.replace(footer_marker, "\n\n" + new_blocks + footer_marker.lstrip("\n"), 1)
    path.write_text(txt, encoding="utf-8")


def regenerate_index_md(manifest: dict) -> None:
    entries = manifest["entries"]
    topics = manifest["topics"]
    total_entries = manifest["entry_count"]
    total_theorems = manifest["theorem_count_total"]
    repos = manifest["public_origin_repos"]
    on_main = sum(1 for e in entries if e["merge_status"] == "on-main")
    pending = total_entries - on_main

    chrono = sorted(entries, key=lambda x: (x["original_published_utc"], x["slug"]))
    lines = [
        "# Ground Zero - Master Index",
        "",
        f"{total_entries} verified public entries - {total_theorems:,} pure-Init Lean 4.36.0 theorems - {len(repos)} originating public repositories.",
        "",
        "All timestamps are the originating commit's author date in ISO-8601 UTC, which is the first-publication timestamp recorded for the result. Committer dates are preserved separately in the provenance metadata. Every commit link below is a full 40-character SHA.",
        "",
        f"{on_main} of the {total_entries} entries are anchored on their originating repository's `main` branch (including the first five squash-merged theorem packages); the other {pending} are pinned at open pull-request heads and marked pending merge.",
        "",
        "## Chronological index",
        "",
        "| First published (UTC) | Result | Topic | Origin repository | Originating commit | Preservation tag | Tier | Oracle | State |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for e in chrono:
        folder = e["topic_folder"]
        num = folder.split("-", 1)[0]
        repo = e["origin_repo"]
        sha = e["origin_commit_sha"]
        tag = e["preservation_tag"]
        state = "main" if e["merge_status"] == "on-main" else f"pending - {e['origin_ref']}"
        title = e["title"] + (" (pending merge)" if e["merge_status"] != "on-main" else "")
        lines.append(
            f"| `{e['original_published_utc']}` | [{title}]({folder}/README.md#{e['slug']}) | [`{num}`]({folder}/README.md) | "
            f"[`{repo}`](https://github.com/{repo}) | [`{sha}`]({e['origin_commit_url']}) | "
            f"[`{tag}`]({e['preservation_tag_url']}) | `{e['novelty_tier']}` | `{e['oracle_type']}` | {state} |"
        )

    lines.extend(["", "## Topical index", ""])
    for t in topics:
        folder = t["folder"]
        num = folder.split("-", 1)[0]
        te = [e for e in entries if e["topic_folder"] == folder]
        te.sort(key=lambda x: (x["original_published_utc"], x["slug"]))
        th_note = f", {t['theorem_count']:,} pure-Init Lean 4.36.0 theorems" if t["theorem_count"] > 0 else ""
        lines.append(f"### {num} - {t['title']}")
        lines.append("")
        lines.append(f"Directory: [`{folder}`]({folder}/README.md) - {len(te)} entries{th_note}.")
        lines.append("")
        lines.append("| First published (UTC) | Result | Origin repository | Originating commit | Preservation tag | Tier | Oracle |")
        lines.append("| --- | --- | --- | --- | --- | --- | --- |")
        for e in te:
            repo = e["origin_repo"]
            sha = e["origin_commit_sha"]
            tag = e["preservation_tag"]
            title = e["title"] + (" (pending merge)" if e["merge_status"] != "on-main" else "")
            lines.append(
                f"| `{e['original_published_utc']}` | [{title}]({folder}/README.md#{e['slug']}) | "
                f"[`{repo}`](https://github.com/{repo}) | [`{sha}`]({e['origin_commit_url']}) | "
                f"[`{tag}`]({e['preservation_tag_url']}) | `{e['novelty_tier']}` | `{e['oracle_type']}` |"
            )
        lines.append("")

    repo_counts = {}
    for e in entries:
        repo_counts[e["origin_repo"]] = repo_counts.get(e["origin_repo"], 0) + 1
    lines.extend([
        "## Originating repositories",
        "",
        f"All {len(repos)} repositories below were confirmed public (`isPrivate == false`) before being linked or tagged. Each carries the `preservation-critical` label (`#B60205`).",
        "",
        "| Repository | Entries | Preservation tags |",
        "| --- | ---: | ---: |",
    ])
    for repo in repos:
        c = repo_counts.get(repo, 0)
        lines.append(f"| [`{repo}`](https://github.com/{repo}) | {c} | {c} |")
    lines.extend(["", "Back to the [overview](README.md) - [preservation policy](PRESERVATION_POLICY.md).", ""])
    (ROOT / "INDEX.md").write_text("\n".join(lines), encoding="utf-8")


def update_root_readme(manifest: dict, cont_sha: str, cont_pr: int, math0_sha: str, math0_pr: int) -> None:
    path = ROOT / "README.md"
    txt = path.read_text(encoding="utf-8")
    total_entries = manifest["entry_count"]
    total_theorems = manifest["theorem_count_total"]
    n1 = manifest["novelty_tier_counts"].get("N1", 0)
    n2 = manifest["novelty_tier_counts"].get("N2", 0)
    oracles = manifest["oracle_type_counts"]
    topics_by_folder = {t["folder"]: t for t in manifest["topics"]}

    # Replace top section cleanly up to "## Topic directory"
    topic_idx = txt.index("## Topic directory")
    footer_idx = txt.index("## The 4-layer Commit Preservation Protocol")

    top = f"""# Ground Zero

**A permanent, cryptographically anchored ledger of verified theorems, formal proofs, architectures and discoveries.**

Ground Zero hosts no research of its own. It indexes work that is already public, and pins every indexed result to the exact originating commit that first published it in the repository where that work actually lives. Each anchor is a full 40-character commit SHA with its original UTC timestamps, an annotated Git tag, a repository label and a commit comment - so a result can be found, cited and re-verified long after branches move.

## At a glance

| Measure | Count |
| --- | ---: |
| Verified public breakthroughs indexed | **{total_entries}** |
| Pure-Init Lean 4.36.0 theorems indexed | **{total_theorems:,}** |
| Topic directories | {manifest['topic_count']} |
| Originating public repositories | {len(manifest['public_origin_repos'])} |
| Originating organizations | 6 |
| Annotated preservation tags | {total_entries} |
| Novelty tiers | `N1` x {n1}, `N2` x {n2} |

The {total_theorems:,} indexed declarations are kernel-checked in Lean 4.36.0 with **no Mathlib and no external Lake packages**: every declaration depends on at most `[propext, Quot.sound]`, with zero `sorryAx` and zero `Classical.choice`. They are distributed across ten packages:

- **212** - [`boltzmann-lumpability-metashield`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/formal-claims-audit`
- **255** - [`coxeter-pi-dichotomy-nonade`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum` (pending merge)
- **266** - [`kahler-schur-ptkrein`](04-kahler-geometry-bregman-and-pt-krein/README.md) in `Foundation-0/continuum`
- **203** - [`pi-packing-covering-dichotomy`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum`
- **230** - [`schur-steklov-galois`](03-steklov-schur-and-spectral-galois-descent/README.md) in `Foundation-0/continuum`
- **31** - [`series-parallel-resistance-lean`](06-combinatorics-quotient-lp-and-formal-mathematics/README.md) in `Foundation-0/math0` (pending merge)
- **292** - [`strassen-spectrum-dsi`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/math0`
- **191** - [`transverse-dag-smooth-theory`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/continuum` (pending merge)
- **702** - [`trig-creal-niven-engine`](02-continuum-foundations-and-constructive-limits/README.md) in `Foundation-0/continuum` (pending merge)
- **228** - [`wall-breaker-adelic-dtn`](02-continuum-foundations-and-constructive-limits/README.md) in `Foundation-0/continuum` (pending merge)

### Publication state of the theorem packages

Five theorem packages (`1,203` declarations) are **squash-merged to `main`** in their originating repositories, each anchored at its merged `main` commit. Five additional theorem packages (`1,407` net distinct declarations; `trig-creal-niven-engine` incorporates and supersedes the earlier 416-declaration Pisot-period baseline with zero double-counting) are anchored at their audited **open pull-request heads** (`pull-request-head-pending-merge`) with Layer 2 annotated tags and Layer 3 anchor comments in place. Overall, 78 of 83 entries are published on `main` and 5 are pinned at open pull-request heads.

| Package | Pull request | Anchored commit | State |
| --- | --- | --- | --- |
| `boltzmann-lumpability-metashield` | [Foundation-0/formal-claims-audit#21](https://github.com/Foundation-0/formal-claims-audit/pull/21) | [`6b1347dd72201e31c724f8684cba6c341bae793b`](https://github.com/Foundation-0/formal-claims-audit/commit/6b1347dd72201e31c724f8684cba6c341bae793b) | on `main` |
| `kahler-schur-ptkrein` | [Foundation-0/continuum#31](https://github.com/Foundation-0/continuum/pull/31) | [`43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd`](https://github.com/Foundation-0/continuum/commit/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd) | on `main` |
| `pi-packing-covering-dichotomy` | [Foundation-0/continuum#32](https://github.com/Foundation-0/continuum/pull/32) | [`d02c95b9885e0f3af26aae043f353433c181da2f`](https://github.com/Foundation-0/continuum/commit/d02c95b9885e0f3af26aae043f353433c181da2f) | on `main` |
| `schur-steklov-galois` | [Foundation-0/continuum#30](https://github.com/Foundation-0/continuum/pull/30) | [`d12fcf82f43f3469941b46ed742c32fb6355cc4a`](https://github.com/Foundation-0/continuum/commit/d12fcf82f43f3469941b46ed742c32fb6355cc4a) | on `main` |
| `strassen-spectrum-dsi` | [Foundation-0/math0#74](https://github.com/Foundation-0/math0/pull/74) | [`df559baf3167ea8a11d01676673445474a88f3d9`](https://github.com/Foundation-0/math0/commit/df559baf3167ea8a11d01676673445474a88f3d9) | on `main` |
| `coxeter-pi-dichotomy-nonade` | [Foundation-0/continuum#{cont_pr}](https://github.com/Foundation-0/continuum/pull/{cont_pr}) | [`{cont_sha}`](https://github.com/Foundation-0/continuum/commit/{cont_sha}) | pending (`pull/{cont_pr}/head`) |
| `series-parallel-resistance-lean` | [Foundation-0/math0#{math0_pr}](https://github.com/Foundation-0/math0/pull/{math0_pr}) | [`{math0_sha}`](https://github.com/Foundation-0/math0/commit/{math0_sha}) | pending (`pull/{math0_pr}/head`) |
| `transverse-dag-smooth-theory` | [Foundation-0/continuum#{cont_pr}](https://github.com/Foundation-0/continuum/pull/{cont_pr}) | [`{cont_sha}`](https://github.com/Foundation-0/continuum/commit/{cont_sha}) | pending (`pull/{cont_pr}/head`) |
| `trig-creal-niven-engine` | [Foundation-0/continuum#{cont_pr}](https://github.com/Foundation-0/continuum/pull/{cont_pr}) | [`{cont_sha}`](https://github.com/Foundation-0/continuum/commit/{cont_sha}) | pending (`pull/{cont_pr}/head`) |
| `wall-breaker-adelic-dtn` | [Foundation-0/continuum#{cont_pr}](https://github.com/Foundation-0/continuum/pull/{cont_pr}) | [`{cont_sha}`](https://github.com/Foundation-0/continuum/commit/{cont_sha}) | pending (`pull/{cont_pr}/head`) |

Each merged package landed by squash, so its annotated `preserve/ground0/<slug>` tag pins the merged `main` commit recorded above; the five pending packages are pinned at their audited pull-request heads and carry annotated `preserve/ground0/<slug>` tags and `PRESERVATION ANCHOR` commit comments so their permalinks remain permanently recoverable.

"""

    topic_block = txt[topic_idx:footer_idx]
    import re
    for folder, t in topics_by_folder.items():
        th_str = str(t["theorem_count"]) if t["theorem_count"] > 0 else "-"
        topic_block = re.sub(
            r"(\| \[`" + re.escape(folder) + r"`\][^\n]+\| )\d+( \| )(?:\d+|-)( \|)",
            rf"\g<1>{t['entry_count']}\g<2>{th_str}\g<3>",
            topic_block,
            count=1,
        )

    rest = txt[footer_idx:]
    rest = rest.replace("all 78 entries.", f"all {total_entries} entries.")
    for badge, count in oracles.items():
        rest = re.sub(
            r"(\| `" + re.escape(badge) + r"` \| [^\n]+\()\d+( entries\))",
            rf"\g<1>{count}\g<2>",
            rest,
            count=1,
        )
    rest = rest.replace(
        "The five theorem packages ship their own `LICENSE` inside the package directory",
        "The ten theorem packages ship their own `LICENSE` inside the package directory",
    )

    path.write_text(top + topic_block + rest, encoding="utf-8")


def regenerate_sha256sums() -> None:
    files = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT).as_posix()
        if rel.startswith(".git/") or "__pycache__" in rel or rel.endswith(".pyc") or rel == "SHA256SUMS":
            continue
        files.append(rel)
    lines = []
    for rel in sorted(files):
        digest = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        lines.append(f"{digest}  {rel}")
    (ROOT / "SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cont-sha", required=True)
    ap.add_argument("--cont-pr", type=int, required=True)
    ap.add_argument("--math0-sha", required=True)
    ap.add_argument("--math0-pr", type=int, required=True)
    args = ap.parse_args()

    cont_dir = Path.home() / "Projects" / "expedition" / "publish" / "continuum-wave-a"
    math0_dir = Path.home() / "Projects" / "expedition" / "publish" / "math0-wave-a"
    cont_a, cont_c = git_commit_dates_utc(cont_dir, args.cont_sha)
    math0_a, math0_c = git_commit_dates_utc(math0_dir, args.math0_sha)

    new_entries = [
        make_entry(
            slug="series-parallel-resistance-lean",
            title="Pure-Init exact positive-rational series-parallel effective resistance and Physarum descent (31 pure-Init Lean 4.36.0 theorems)",
            topic_folder="06-combinatorics-quotient-lp-and-formal-mathematics",
            origin_repo="Foundation-0/math0",
            sha=args.math0_sha,
            author_utc=math0_a,
            committer_utc=math0_c,
            pr_num=args.math0_pr,
            key_files=list_pkg_files(math0_dir, "packages/series-parallel-resistance-lean"),
            theorem_count=31,
            summary=(
                "Pure-Init formalization of exact positive-rational effective resistance on finite AND-OR series-parallel trees "
                "(PosRat cross-multiplied Nat numerator/denominator pairs, zero division or floating point): order laws, series and "
                "parallel commutativity and associativity, strict parallel gain and series dominance, Thomson-Rayleigh monotonicity "
                "on arbitrary RTree instances (effRes_mono), strict back-pressure / discrete Lyapunov propagation, and Physarum "
                "channel-addition and leaf-erosion strict descent."
            ),
            verification_summary=(
                f"Lean 4.36.0 pure Init (lake-manifest.json packages: []); lake build RC=0 with 0 errors and 0 warnings. "
                f"VerifyAxioms.lean runs a live #print axioms audit across all 31 exported theorems: 6 axiom-free and 25 [propext] "
                f"only (0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 Lean.ofReduceBool, 0 Lean.trustCompiler). "
                f"test_series_parallel_resistance.py replays an independent fractions.Fraction oracle across 50 seeded random AND-OR "
                f"trees plus live kernel negative controls under python3 -I -B, -I -O -B and -I -B -W error. Pinned at open pull-request "
                f"head Foundation-0/math0#{args.math0_pr} ({args.math0_sha}); pending merge."
            ),
            novelty_scope=(
                "Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Classical series/parallel laws, Thomson's (1848) "
                "minimum-dissipation principle, Rayleigh monotonicity (1877; Doyle & Snell 1984), Physarum dynamics (Tero et al. 2007; "
                "Bonifaci et al. 2012; Straszak & Vishnoi 2016), and Mathlib-based classical Lean random-walk formalizations are credited "
                "prior art. Contribution is a self-contained zero-Mathlib, zero-Classical.choice exact-Nat constructive formalization with "
                "strict back-pressure and erosion descent. Scope is strictly finite series-parallel trees (no shared-node DAGs or general "
                "graphs); no N2 claim is made."
            ),
        ),
        make_entry(
            slug="wall-breaker-adelic-dtn",
            title="Nonlinear DtN Y-Delta Farkas obstruction, Bruhat-Tits phase transition, global slope injectivity and transverse cumulants (228 pure-Init Lean 4.36.0 declarations)",
            topic_folder="02-continuum-foundations-and-constructive-limits",
            origin_repo="Foundation-0/continuum",
            sha=args.cont_sha,
            author_utc=cont_a,
            committer_utc=cont_c,
            pr_num=args.cont_pr,
            key_files=list_pkg_files(cont_dir, "packages/wall-breaker-adelic"),
            theorem_count=228,
            summary=(
                "Pure-Init formalization of five nonlinear Dirichlet-to-Neumann (DtN) and adelic-tree theorems over constructive "
                "Z[sqrt(2)] and OrderedCharZeroField: exact r=2 ring-level Y-Delta equivalence contrasted with r=3 separation "
                "(R_Delta(3)=5/2 vs (3+2*sqrt(2))/2), a 9-row inductive Farkas impossibility certificate ruling out positive asymmetric "
                "Delta cloaks (plus 3-diagonal-scalar scope honesty), cleared-denominator L-level Bruhat-Tits equilibrium and "
                "three-regime resistance phase transition (<L, =L, >L for L>=2), discrete global injectivity of the transverse crossing "
                "slope S_d for all integers d>=2 via Nat Bernoulli inequality, parametric all-flux clone-splitting gauge invariance, "
                "and constructive rational (-1, 0, +1) sharpness-wall cumulant separation."
            ),
            verification_summary=(
                f"Lean 4.36.0 pure Init (lake-manifest.json packages: []); lake build RC=0 with 0 errors and 0 warnings. "
                f"VerifyAxioms.lean runs a live #print axioms audit across all 228 public declarations: 146 axiom-free, 18 [propext], "
                f"and 64 [propext, Quot.sound] (0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms). Pinned at open pull-request "
                f"head Foundation-0/continuum#{args.cont_pr} ({args.cont_sha}); pending merge."
            ),
            novelty_scope=(
                "Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Classical linear Y-Delta equivalence (Kennelly 1899), "
                "planar resistor DtN identifiability (Curtis, Ingerman & Morrow 1998), Farkas' lemma (1902), discrete p-Laplacian tree "
                "potential theory (Yamasaki 1979; Soardi 1994; Lyons & Peres 2016), and Bruhat-Tits trees (Serre 1980) are credited prior art. "
                "Honest boundary: real-analytic ln-monotonicity, high-precision variational C'(2)/C''(2) derivatives, and passive Re(s)>1 "
                "Euler-product convergence lie outside pure Init; no N2 claim is made."
            ),
        ),
        make_entry(
            slug="trig-creal-niven-engine",
            title="Pure-Init constructive real trigonometric library and universal Niven irrationality engine (702 pure-Init Lean 4.36.0 declarations)",
            topic_folder="02-continuum-foundations-and-constructive-limits",
            origin_repo="Foundation-0/continuum",
            sha=args.cont_sha,
            author_utc=cont_a,
            committer_utc=cont_c,
            pr_num=args.cont_pr,
            key_files=list_pkg_files(cont_dir, "packages/trig-creal"),
            theorem_count=702,
            summary=(
                "Self-contained pure-Init constructive real trigonometric and Niven irrationality engine across eight modules "
                "(RatQ, ConstructiveReal with kernel-hygienic structure le wrapping, TrigSeries, ChebyshevNiven, SqrtCReal, "
                "UniversalArccos, AlgebraicBridge, RationalControls): proves full-interval [0, pi] monotonicity, universal constructive "
                "arccosCReal and arccosRat, universal rational cosine and squared-rational cosine irrationality over pi, injective "
                "constructive ring embeddings of Z[sqrt(2)], Z[sqrt(3)], Z[phi], and Z[phi,sqrt(2)] into CReal with quadratic norm and "
                "Galois-escape criteria, Archimedes' constructive bracket 223/71 <= pi <= 22/7, and all 11 exact rational-angle controls. "
                "Incorporates and supersedes the initial 416-declaration Pisot-period baseline with zero double-counting (702 net distinct declarations)."
            ),
            verification_summary=(
                f"Lean 4.36.0 pure Init (lake-manifest.json packages: []); lake build RC=0 with 0 errors and 0 warnings. "
                f"VerifyAxioms.lean runs a live #print axioms audit across all 702 public declarations: 52 axiom-free, 5 [propext], "
                f"1 [Quot.sound], and 644 [propext, Quot.sound] (0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms). "
                f"Pinned at open pull-request head Foundation-0/continuum#{args.cont_pr} ({args.cont_sha}); pending merge."
            ),
            novelty_scope=(
                "Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Niven's theorem (1956), Archimedes' pi bracket, "
                "Bishop constructive reals (1967), and Mathlib's classical Mathlib.NumberTheory.Niven (which uses Classical.choice) are "
                "credited prior art. Contribution is a zero-Mathlib, zero-Classical.choice pure-Init constructive trigonometric and "
                "algebraic-bridge library in Lean 4.36.0, deduplicated against the superseded 416-declaration v1 baseline (v1=null, v2=702). "
                "Does not prove transcendence of pi; no N2 claim is made."
            ),
        ),
        make_entry(
            slug="coxeter-pi-dichotomy-nonade",
            title="Unconditional constructive-real upgrade of pi-packing-covering-dichotomy and complete non-ADE finite Coxeter classification (255 pure-Init Lean 4.36.0 declarations)",
            topic_folder="01-pi-base-polytopes-and-lattices",
            origin_repo="Foundation-0/continuum",
            sha=args.cont_sha,
            author_utc=cont_a,
            committer_utc=cont_c,
            pr_num=args.cont_pr,
            key_files=list_pkg_files(cont_dir, "packages/coxeter-pi-dichotomy-nonade"),
            theorem_count=255,
            summary=(
                "Upgrades pi-packing-covering-dichotomy (Foundation-0/continuum @ d02c95b9885e0f3af26aae043f353433c181da2f) from algebraic "
                "Chebyshev predicates to unconditional constructive CReal angles via sibling TrigCReal (59 directly upgraded theorems plus "
                "1 explicitly scoped Leech decoupling upgrade, transparently keeping 143 already-unconditional algebraic theorems separate), "
                "and adds 102 new theorems completing 100% of irreducible finite Coxeter root shells via branch-free constructive Weyl-chamber "
                "Voronoi optimality: I_2(m)/G_2 (Class I), B_n=C_n (Class I iff n in {2,4,8}), F_4=D_4 U D_4* (unconditional Class II), "
                "H_3 (unconditional Class II with exact ordering theta_edge < theta_tri < theta_pent correcting swapped hole identification), "
                "and H_4 (unconditional Class II)."
            ),
            verification_summary=(
                f"Lean 4.36.0 pure Init (lake-manifest.json packages: [], referencing sibling local source trees ../trig-creal and "
                f"../pi-packing-covering-dichotomy via srcDir in lakefile.toml with zero external packages); lake build RC=0 with 0 errors "
                f"and 0 warnings. VerifyAxioms.lean runs a live #print axioms audit across all 255 public declarations: 35 axiom-free, "
                f"15 [propext], and 205 [propext, Quot.sound] (0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms). Upgrades "
                f"pi-packing-covering-dichotomy (d02c95b9885e0f3af26aae043f353433c181da2f) without altering the original anchor. "
                f"Pinned at open pull-request head Foundation-0/continuum#{args.cont_pr} ({args.cont_sha}); pending merge."
            ),
            novelty_scope=(
                "Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Classical Coxeter groups, regular polytopes, spherical "
                "Voronoi/deep-hole geometry (Coxeter 1948; Humphreys 1990; Conway & Sloane 1999), Niven's theorem (1956), and the prior "
                "anchored algebraic package pi-packing-covering-dichotomy (d02c95b9885e0f3af26aae043f353433c181da2f) are credited prior art. "
                "Honest boundary: leech_conditional_spherical_pi_defect upgrades the Niven step unconditionally to CReal while preserving "
                "spherical 11-design and Voronoi facet-rationality hypotheses explicitly; no N2 claim is made."
            ),
        ),
        make_entry(
            slug="transverse-dag-smooth-theory",
            title="Pure-Init neural DAG cumulant sign laws, bilinear gated curl and gauge obstructions (191 pure-Init Lean 4.36.0 declarations)",
            topic_folder="05-strassen-tensors-open-systems-and-lumpability",
            origin_repo="Foundation-0/continuum",
            sha=args.cont_sha,
            author_utc=cont_a,
            committer_utc=cont_c,
            pr_num=args.cont_pr,
            key_files=list_pkg_files(cont_dir, "packages/transverse-dag-theory"),
            theorem_count=191,
            summary=(
                "Pure-Init formalization of algebraic neural-DAG invariants and gauge obstructions across four modules (FieldQ, "
                "DirectedDAGCumulant, BilinearCurl, GaugeObstructions): arbitrary-depth/width structural-induction proofs on recursive "
                "series-parallel neural DAGs (SPNeuralDAG) establishing series kappa_2 <= 0 versus parallel kappa_2 >= 0, strict "
                "series-vs-parallel separation, clone-splitting invariance, and a constructive acyclic FiniteDAG (-1, 0, +1) triple witness; "
                "arbitrary-dimension Fin n antisymmetric Jacobian curl (jacCurl) with exact algebraic directional-derivative and 2nd-difference "
                "cross-Hessian derivations for bilinear gated blocks (SwiGLU/GeGLU), collinearity collapse necessity, non-collinear hyperplane "
                "non-vanishing, and a 3D separating witness against tied zero-curl MLPs; plus exact clone-splitting, SwiGLU value-vs-gate "
                "rescaling, and projective/RMSNorm Euler radial annihilation obstructions."
            ),
            verification_summary=(
                f"Lean 4.36.0 pure Init (lake-manifest.json packages: []); lake build RC=0 with 0 errors and 0 warnings. "
                f"VerifyAxioms.lean runs a live #print axioms audit across all 191 explicit source declarations: 151 axiom-free, "
                f"6 [propext], and 34 [propext, Quot.sound] (0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms). Pinned at open "
                f"pull-request head Foundation-0/continuum#{args.cont_pr} ({args.cont_sha}); pending merge."
            ),
            novelty_scope=(
                "Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Neural identifiability and bent-hyperplane theory "
                "(Rolnick & Kording 2020; Phuong & Lampert 2020; Carlini et al. 2020; Grigsby & Lindsey 2022/2023), single-block SwiGLU "
                "Hessian extraction (Shi & Fu 2026), scalar-loss HVP attribution (Zhang & Wang 2026), Transformer Wilson loops (Chang & Chang "
                "2025), residual-stream Jacobian non-normality (Fernando & Guitchounts 2026), r=2 resistive LLM circuits (Chen et al. 2025; "
                "Jin et al. 2026), and wall-breaker-adelic-dtn are credited prior art. Honest boundary: scope is purely algebraic/constructive "
                "over finite Lists and recursive series-parallel DAGs with stipulated smooth derivative/quotient formulas; no general "
                "non-series-parallel DAG enumeration theorem or empirical LLM benchmark claim is made inside this formal package. No N2 claim."
            ),
        ),
    ]

    # Group new entries by topic
    by_topic: dict[str, list[dict]] = {}
    for e in new_entries:
        by_topic.setdefault(e["topic_folder"], []).append(e)

    manifest = json.loads((ROOT / "PROVENANCE_MANIFEST.json").read_text(encoding="utf-8"))
    topics_by_folder = {t["folder"]: t for t in manifest["topics"]}

    # Update per-topic PROVENANCE.json and README.md
    for folder, additions in by_topic.items():
        tp = ROOT / folder / "PROVENANCE.json"
        tdata = json.loads(tp.read_text(encoding="utf-8"))
        existing_slugs = {x["slug"] for x in tdata["entries"]}
        for a in additions:
            if a["slug"] in existing_slugs:
                raise RuntimeError(f"Duplicate slug already present: {a['slug']}")
        merged = tdata["entries"] + additions
        merged.sort(key=lambda x: (x["original_published_utc"], x["slug"]))
        tdata["entries"] = merged
        tdata["entry_count"] = len(merged)
        tdata["theorem_count_total"] = sum(x.get("theorem_count") or 0 for x in merged)
        tp.write_text(canonical(tdata), encoding="utf-8")

        topics_by_folder[folder]["entry_count"] = tdata["entry_count"]
        topics_by_folder[folder]["theorem_count"] = tdata["theorem_count_total"]

        additions_sorted = sorted(additions, key=lambda x: (x["original_published_utc"], x["slug"]))
        update_topic_readme(folder, merged, additions_sorted, tdata["theorem_count_total"])

    # Rebuild manifest
    all_entries = []
    for t in manifest["topics"]:
        tdata = json.loads((ROOT / t["folder"] / "PROVENANCE.json").read_text(encoding="utf-8"))
        all_entries.extend(tdata["entries"])
    all_entries.sort(key=lambda x: (x["topic_folder"], x["original_published_utc"], x["slug"]))

    tiers: dict[str, int] = {}
    oracles: dict[str, int] = {}
    for e in all_entries:
        tiers[e["novelty_tier"]] = tiers.get(e["novelty_tier"], 0) + 1
        oracles[e["oracle_type"]] = oracles.get(e["oracle_type"], 0) + 1

    manifest["entries"] = all_entries
    manifest["entry_count"] = len(all_entries)
    manifest["theorem_count_total"] = sum(e.get("theorem_count") or 0 for e in all_entries)
    manifest["novelty_tier_counts"] = tiers
    manifest["oracle_type_counts"] = oracles
    manifest["generated_at_utc"] = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    manifest["public_origin_repos"] = sorted(set(manifest["public_origin_repos"]) | {e["origin_repo"] for e in all_entries})
    (ROOT / "PROVENANCE_MANIFEST.json").write_text(canonical(manifest), encoding="utf-8")

    regenerate_index_md(manifest)
    update_root_readme(manifest, args.cont_sha, args.cont_pr, args.math0_sha, args.math0_pr)
    regenerate_sha256sums()
    print(f"Registered 5 Wave A entries: entries={manifest['entry_count']} theorems={manifest['theorem_count_total']}")


if __name__ == "__main__":
    main()
