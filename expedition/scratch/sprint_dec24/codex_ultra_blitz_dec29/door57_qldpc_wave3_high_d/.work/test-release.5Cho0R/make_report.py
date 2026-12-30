"""Generate the dated release report from the audit and receipt files."""

import csv
import json
from pathlib import Path


def get(path):
    return json.loads(Path(path).read_text())


def rows(path):
    with Path(path).open() as f:
        return list(csv.DictReader(f))


def run():
    snap = get("results/inventory/snapshot.json")
    sha = snap["main"]
    url = "https://github.com/unitaryfoundation/qldpc-challenge"
    when = snap["confirmed_utc"].replace("T", " ")[:19] + " UTC"
    draft = get("results/staging/snapshot.json")
    board = sorted(
        rows("results/pareto_table.csv"), key=lambda r: -float(r["kd2_over_n"])
    )
    timings = {
        r["slug"]: r["verify_seconds"] for r in rows("results/official/receipts.csv")
    }
    if len(board) != 15 or any(
        r["status"] != "PASS" or r["base"] != sha for r in board
    ):
        raise ValueError("release comparison")
    counts = [0, 0, 0, 0]
    table = []
    total = 0
    for r in board:
        s = r["slug"]
        x = get(f"candidates/{s}/exact.json")
        n, k, d, w, q = (x[key] for key in "nkdwq")
        high = d >= 9
        score = k * d * d > 10 * n
        for i, v in enumerate(
            [high, score, high and score, int(r["all_types_gain"]) > 0]
        ):
            counts[i] += v
        family = {"lp": "LP", "cpm": "CPM", "recipes": "edit"}[
            Path(x["input"]).parent.name
        ]
        if x["dx"] != d or x["dz"] != d:
            raise ValueError("side minima")
        total += x["X_cpu_seconds"] + x["Z_cpu_seconds"]
        table.append(
            f"| [`[[{n},{k},{d}]]`](candidates/{s}/notes/{s}.md) | {family} | {w} | {q} | {k * d * d / n:.4f} | {r['css_unrestricted_k']} | +{r['css_unrestricted_gain']} | {int(r['all_types_gain']):+d} | {x['X_cpu_seconds']:.6f} | {x['Z_cpu_seconds']:.6f} | {timings[s]} |"
        )
    if counts != [12, 9, 6, 7]:
        raise ValueError(counts)
    begin = f"""# Door 57 · Wave 3 CSS code search

**15 N1 CSS points** passed the exact checks and the QEC Challenge per-code verifier. Twelve reach distance 9 or higher, nine exceed $kd^2/n=10$, and **six meet both targets**. The highest score in this batch is **24.2** for `[[150,30,11]]` at weight 8. At weight 6 the leading score is **12.5** for `[[144,18,10]]`. The maximum distance is **14** for `[[132,2,14]]` at weight 5. The compact `[[90,2,11]]` also has weight 5. No new point at exactly distance 12 survived selection.

**Scope.** These are code distances. All 15 layouts meet the verifier's two-layer locality test with interaction radius 7. No circuit, circuit fault distance, decoder threshold or hardware performance is claimed. No PR was opened.

## Frontier at {when}

[QEC Challenge, Unitary Foundation]({url}/tree/{sha}), main `{sha}`, had **{snap["main_codes"]:,} codes**. The [snapshot](results/inventory/snapshot.json) covers **all {len(snap["open_prs"])} open PRs**, including drafts and PRs without a code, with {snap["open_codes"]} added or changed code documents. Each proposed version and each original main entry counts. All 18 earlier PRs by @ahrazzle within #19060–19101 were merged at this check. The [full inventory](results/inventory/board.csv) lists the actual parameters and Git blob IDs.

**N1** means a strict gain in the challenge's CSS comparison at this snapshot. **N0** covers the known construction families and parent codes. No literature-first or universal optimality claim is made. For each candidate, old k is the maximum reported CSS dimension with $n'\\le n$, $d'\\ge d$ and $w'\\le w$ over **every** layout, using zero for an empty set. Each gain is positive even after dropping the locality requirement. The [challenge rules]({url}/blob/{sha}/TRACKS.md) rank CSS and general stabilizer codes separately. The pooled column shows the k gain if both types are combined. Only seven gains remain positive in that stricter comparison.

## Exact results

Every row has $d_X=d_Z=d$. Each link opens the construction note. The corresponding code JSON gives all check and witness supports. The column q counts incident checks of both kinds combined. X and Z times are measured C CPU seconds for each entire cap ladder, excluding input and initial elimination. CLI times are wall seconds for the official per-code verification.

| Code | Family | w | q | kd²/n | Old k | Δ CSS | Δ pooled | X s | Z s | CLI s |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
{chr(10).join(table)}

The [comparison table](results/pareto_table.csv) includes the actual challenge cell, best competitors and certified side-by-side placements with the other candidates available. No candidate is held by a placement or another candidate. No four-parameter tuple repeats across either code type. The existing `codes/150-30-11.json` has w = 10 and the two existing `160-32-10` entries have w = 9 and 8. The new weights are 8 and 7 respectively. The 79-qubit point improves the Wave 2 CSS dimension from 16 to 17 at distance 7 and weight 7.

No official fingerprint matched. The graph signatures for `120-2-13` and `150-30-11-b` also occur on `120-2-12` and `150-30-10-b` respectively. Verified logicals of weights 12 and 10 on those peers exclude equivalence because permutations and local Clifford operations preserve Pauli weight. These comparisons do not classify arbitrary codes under every equivalence relation.
"""
    middle = r"""
## Constructions and search limits

Parent slugs in this section refer to `codes/<slug>.json` in the [search checkout](https://github.com/unitaryfoundation/qldpc-challenge/tree/dbd3b361c63cfc24e0abc45ee9a2d1b05fa59025/codes). Discovery used the [initial inventory](results/search_snapshot.json) and frozen thresholds. Search was selective. Both final certifiers used the expanded matrices without assuming any symmetry.

**Four cyclic lifted products.** Over $\mathbb F_2[C_p]$ let $x$ shift the column of row j to $j+1$ modulo p. Using the pattern of `102-2-12`, take

$$
B=1+x,\qquad A=\begin{pmatrix}1&1&1\\1+x^u&0&x^a\\0&1+x^v&x^b\end{pmatrix},
\qquad H_X=[A\mid I_3\otimes B^T],\qquad H_Z=[I_3\otimes B\mid A^T].
$$

For n = 78, 90, 120 and 132 the respective $(p,u,v,a,b)$ are $(13,3,5,1,11)$, $(15,4,6,7,4)$, $(20,4,7,2,11)$ and $(22,4,8,2,12)$. The [lifted-product scan](lp/README.md) also tested 2 × 3, 3 × 4 and mixed rectangular factors. The distance-12 sweep of this template screened 9,137 assignments without a gain. A 66-qubit hit repeated a general-stabilizer tuple and was excluded.

**Five pair-partition lifts.** Following the Okada–Kasai family identified by the [150-30-10-b parent note](https://github.com/unitaryfoundation/qldpc-challenge/blob/dbd3b361c63cfc24e0abc45ee9a2d1b05fa59025/notes/150-30-10-b.md), re-solve shifts on the paired columns of existing templates. In order of n = 128, 140, 144, 150, 160 the groups are $C_{16}, C_{10}, C_8, C_{15}, C_2\times C_8$ and the seeds are `136-34-8`, `448-64-14`, `378-44-14`, `150-30-10-b`, `110-22-8`. The [complete block rows](cpm/selected.txt) give terms `c:a` contributing site $c|G|+\mathrm{encode}(j+a)$ to translated row j. Each group element t in the last lift means $(t\bmod2,\lfloor t/2\rfloor)$. Paired shared columns have equal X minus Z shifts, so every translated intersection is even. See the [coefficient conventions](cpm/README.md). An additional [distance-12 search](results/cpm12.log) tested 1,259 jobs with 859,695 assignments past the cycle filter and found no new point.

**Six edits of existing checks.** Four [contractions](recipes/) start from `115-10-9`, `119-10-11`, `123-6-9`, `140-14-11` and give n = 113, 118, 122, 136 respectively. At step $(S,i,j)$ with $i<j$, XOR column j into i on side S and retain opposite rows agreeing at i,j. For $i=j$, keep opposite rows avoiding j and omit the XOR. Delete j on both sides, renumber and discard zero rows. Keep the first independent rows at the end. Two punctures of `64-18-8` at X site 0 and `80-20-7` at Z site 10 give n = 63 and 79 after adding five Z checks and four X checks respectively. The [63-site recipe](recipes/63-13-8.json) and [79-site recipe](recipes/79-17-7.json) specify the precise row selection and new supports.

**Direct two-block group algebra search.** For supports a,b in G the rows are $X_g=(ag\mid gb)$ and $Z_g=(gb^{-1}\mid a^{-1}g)$. Commutation follows from the commuting left and right actions. The [2BGA log](results/2bga.csv) records 412,672 draws from 403 Cayley tables of orders 20–80, eight support-size pairs and 128 draws per pair with seed 570057. The [generator](groups.py) includes cyclic products, dihedral, dicyclic and split metacyclic groups including the four Frobenius examples, plus cyclic products with $S_3,A_4,S_4,\mathrm{SL}(2,3)$. Tables may be isomorphic. Of 189,622 positive-dimensional draws, 82,142 reached distance screening and **zero direct draws survived**. This gives no nonexistence bound.

The [Lin–Pryadko parent reconstruction](https://github.com/unitaryfoundation/qldpc-challenge/blob/dbd3b361c63cfc24e0abc45ee9a2d1b05fa59025/notes/64-18-8.md) reports $G=\mathrm{SmallGroup}(32,21)$ and one-based GAP supports $a=\{1,2,3,17\}$, $b=\{1,7,22,31\}$. Reproduction of the 63-qubit derivative starts with that parent's binary JSON. The GAP numbering is attributed to the parent. The derived code no longer has the two-block form.
"""
    end = f"""
## Verification and readiness

- [Exact proof](PROOF.md) and [formula replay](results/replay.txt) cover all 30 minima. Total C ladder time was {total:.6f} CPU seconds. The independent Python verifier uses a separate syndrome table and descending search. [R4](R4.txt) records byte-identical output in three modes plus `-OO`, zero bare assertions and 240 rejected mutations. Small-case brute-force tests cover [C](results/tiny_c.txt) and [Python](results/tiny_python.txt).
- [Official receipts](results/official/receipts.csv) show **15/15 rc = 0** for each of the CLI verifier, format checker and certificate checker. The raw code files carry witnessed upper bounds. Applying the hash-bound **solver** certificates gives matching lower bounds in both sectors. The certificates are replayable solver records without formal proof logs. [Verifier revisions](results/verifier_versions.txt) identify the identical upstream source trees used.
- [Matched peer checks](results/peers/) held for six pairs. The same-cell distance gains over `120-2-12` and `140-20-6` each used two million trials per seed on both entries. The [C checks of all six peers](results/exact_peers.jsonl) also matched their claimed distances. The upstream validator flags missing sampling-depth metadata because exact searches have no random survival count.
- [Local staging]({url}/blob/{draft["main"]}/SUBMIT.md) used main `{draft["main"][:12]}`. [All patches](patches/) applied independently and the [combined frontier check](results/staging/combined.check_frontier.txt) passed. See [STAGING.md](STAGING.md) for the checklist and refresh commands. Draft notes cite the [staging snapshot](results/staging/snapshot.json) at {draft["confirmed_utc"][:19]} UTC. The later full [comparison](results/pareto_table.csv) gave the same gains for every row. The full submission command, preflight, deep CI gate and external filing remain outstanding.
"""
    Path("DOOR57_QLDPC_WAVE3_REPORT.md").write_text(begin + middle + end)


if __name__ == "__main__":
    run()
