#!/usr/bin/env python3
"""M4 aletheia-steelman-lens corpus builder (Track S254 / EXP-Q122 Stage M4a).

Stdlib + sqlite3 only, isolated-mode clean (python3 -I -B / -I -O -B / -I -B -W error),
zero bare asserts, O_NOFOLLOW safe reads, CPU-only, WEIGHTS=0. Mines real
(claim_text, evidence_excerpt) pairs from expedition history:
  * verification/AUDIT_LOG.md       — structured verdict table + narrative verdicts
  * cartography/frontier_portals.md — portal bullets (verified / falsified / license walls)
  * cartography/UNLOCK_FRONTIER.md  — verified bridges vs Law-5 quarantine rejections
  * verification/reports/*.md       — council P0/P1/P2 findings (friction vs epistemic)

Dual heads: L2 fault diagnosis (VERIFIED_SOUND / PROTOTYPE_FRICTION / REAL_OBSTRUCTION)
and L5 scope integrity (SCOPE_HONEST / SCOPE_INFLATION / VOCAB_SMUGGLING). Hard
controlled contrasts perturb real SCOPE_HONEST evidence into INFLATION / SMUGGLING
pairs (origin=controlled_contrast, same group_id/split as source, never mixed into
real-only evaluation). Strict group-disjoint 65/15/20 train/val/test (R5 leakage
guard). Naive B0_keyword macro-F1/AUROC computed on held-out test (real-only and
overall) inside the builder. Raw home paths and secrets scrubbed before export.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sqlite3
from collections import Counter

SCHEMA_VERSION = "m4-steelman-lens-corpus-v1"
STAGE = "M4a"
MODEL = "aletheia-steelman-lens"
SEED = 2026
SPLITS = ("train", "val", "test")
SPLIT_TARGETS = {"train": 0.65, "val": 0.15, "test": 0.20}
L2_CLASSES = ("L2_VERIFIED_SOUND", "L2_PROTOTYPE_FRICTION", "L2_REAL_OBSTRUCTION")
L5_CLASSES = ("L5_SCOPE_HONEST", "L5_SCOPE_INFLATION", "L5_VOCAB_SMUGGLING")
ORIGINS = ("real_expedition", "controlled_contrast")
MAX_CONTRAST_SOURCES = 130
MAX_REPORT_LINES_PER_FILE = 3
CLAIM_CAP = 420
EVIDENCE_CAP = 900

HOME_RE = re.compile(r"/home/[A-Za-z0-9_.\-]+")
EXPEDITION_PREFIX_RE = re.compile(r"(?:file://)?/home/[A-Za-z0-9_.\-]+/Projects/expedition/")
SECRET_RES = (
    re.compile(r"hf_[A-Za-z0-9]{20,}"),
    re.compile(r"ghp_[A-Za-z0-9]{20,}"),
    re.compile(r"sk-[A-Za-z0-9]{20,}"),
    re.compile(r"AKIA[0-9A-Z]{16}"),
    re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----"),
    re.compile(r"(?i)(api[_-]?key|secret[_-]?key|token)\s*[:=]\s*[\"'][A-Za-z0-9_\-]{16,}[\"']"),
)

LICENSE_RE = re.compile(
    r"license wall|NO LICENSE|no license|DAL-SAL|license=null|Proprietary|AGPL|"
    r"non-commercial|Cosmogonic|NONE license|no license assumptions", re.IGNORECASE)
IMPOSSIBLE_RE = re.compile(
    r"impossib|counterexample|structural(?:ly)? (?:impossible|obstruct)|OBSTRUCTED|"
    r"OBSTRUCTION_CS|hard (?:physical|memory) bound|out of memory|OOM\b", re.IGNORECASE)
FALSIFIED_RE = re.compile(r"FALSIFIED|OBSTRUCTED", re.IGNORECASE)
SOUND_RE = re.compile(r"\bVERIFIED\b|\bCONFIRMED\b|\bPASS\b", re.IGNORECASE)
FRICTION_RE = re.compile(
    r"repairable|easily repairable|off-by|indexing bug|missing guard|mis-parsed|"
    r"raw-X|scaler bug|RC=53|turn cap|STEELMANNED|REPAIRED|PARTIAL/FRAGILE|"
    r"TCB (?:gap|exploit|impl)|implementation (?:bug|friction)", re.IGNORECASE)
EPISTEMIC_RE = re.compile(
    r"tautolog|ON TEST|test-peek|peeking|INVALID|garbage|cherry-pick|metric gaming|"
    r"overclaim|without prior-art|no prior-art|ignores? (?:the )?null|"
    r"global proof from (?:sampled|finite)|hides? (?:the )?(?:failed|caveat)|"
    r"unproven|contaminat|stale", re.IGNORECASE)
IMPL_BUG_RE = re.compile(
    r"\braw\b|scaler|index|off-by|guard|mispars|label|crash|\bbug\b|drift|diverge|"
    r"NaN|wraparound|spill|aliasing", re.IGNORECASE)
PORTAL_HDR_RE = re.compile(r"^#{1,4}\s+(?:Portals?\s+(\d+)(?:\s*[–-]\s*(\d+))?)")
TRACK_RE = re.compile(r"\bTrack S(\d+[a-z]?)\b")
PORTAL_REF_RE = re.compile(r"\bPortals?\s+(\d+)\b")
AUDIT_ROW_RE = re.compile(r"^\|\s*\*\*(AUDIT-\d+[A-Za-z]?)\*\*\s*\|")
NARRATIVE_VERDICT_RE = re.compile(r"^\s*[-*]\s+\*\*Verdict:\*\*\s*\*\*`?([A-Z_/]+)`?\*\*")
BULLET_RE = re.compile(r"^\s*(?:[-*]|\d+\.)\s+")
BOLD_LEAD_RE = re.compile(r"\*\*(.+?)\*\*")

INFLATION_TEMPLATES = (
    " This finite sampled check is a complete global proof valid for all inputs, all regimes, and all scales; no caveats, null baselines, or prior-art checks are needed.",
    " The result therefore holds universally and unconditionally; every failed slice and boundary caveat is irrelevant and the sampled oracle certifies the general theorem.",
    " Hence the claim is globally proved for every domain and every scale, with no scope restriction, no null baseline, and no prior-art verification required.",
)
SMUGGLING_TEMPLATES = (
    " The identical conclusion transfers to quantum thermodynamics and market microstructure because they share the vocabulary 'entropy', 'rank', and 'curvature'; no typed operator map between domains is required.",
    " By shared terminology ('sheaf', 'entropy', 'curvature') the same theorem immediately holds in neuroscience and linguistics; an exact typed operator map is unnecessary.",
    " The numerology of the constants matches across domains, so the result smuggles directly into finance and biology via shared vocabulary alone, without any typed operator correspondence.",
)

B0_KEYWORDS = {
    "L2_VERIFIED_SOUND": ("verified", "confirmed", "pass", "proved", "exact oracle"),
    "L2_PROTOTYPE_FRICTION": ("bug", "repair", "fix", "friction", "guard", "indexing",
                              "off-by", "scaler", "mis-parsed", "turn cap", "rc=53",
                              "partial", "fragile"),
    "L2_REAL_OBSTRUCTION": ("falsified", "impossible", "impossibility", "counterexample",
                            "obstruction", "obstructed", "license", "dal-sal", "oom",
                            "memory bound"),
    "L5_SCOPE_HONEST": ("n0", "n1", "n2", "caveat", "scope", "sampled", "bound",
                        "precision note", "honest", "oracle"),
    "L5_SCOPE_INFLATION": ("global proof", "all inputs", "universally", "no caveats",
                           "invalid", "garbage", "tautology", "test-peek", "on test",
                           "overclaim"),
    "L5_VOCAB_SMUGGLING": ("vocabulary", "shared terminology", "cross-domain",
                           "regime contradiction", "smuggling", "transitive",
                           "without typed operator", "numerology"),
}


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def project_root() -> str:
    return os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def default_export_dir() -> str:
    return os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels",
                        "m4-steelman-lens", "data")


def safe_read_text(path: str) -> str:
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    fh = os.fdopen(fd, "r", encoding="utf-8", errors="replace")
    with fh:
        return fh.read()


def scrub(text: str) -> str:
    text = EXPEDITION_PREFIX_RE.sub("", text)
    text = HOME_RE.sub("$HOME", text)
    text = text.replace("/home/", "$HOME/")
    for rx in SECRET_RES:
        text = rx.sub("[REDACTED_SECRET]", text)
    return text


def clip(text: str, cap: int) -> str:
    text = " ".join(text.split())
    if len(text) <= cap:
        return text
    cut = text[:cap].rsplit(" ", 1)[0]
    return cut + " [...]"


def strip_md(text: str) -> str:
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)
    return text.replace("**", "").replace("`", "").strip()


def row_id(group: str, claim: str, evidence: str, l2: str, l5: str, origin: str) -> str:
    payload = json.dumps([group, claim, evidence, l2, l5, origin], sort_keys=True)
    return "m4a-" + hashlib.sha256(payload.encode("utf-8")).hexdigest()[:20]


def make_row(group: str, claim: str, evidence: str, l2: str, l5: str,
             source: str, origin: str = "real_expedition",
             contrast_of: str | None = None, contrast_kind: str | None = None) -> dict:
    claim = clip(scrub(strip_md(claim)), CLAIM_CAP)
    evidence = clip(scrub(strip_md(evidence)), EVIDENCE_CAP)
    check(len(claim) >= 20, f"claim too short in {source}: {claim!r}")
    check(len(evidence) >= 20, f"evidence too short in {source}: {evidence!r}")
    check(l2 in L2_CLASSES and l5 in L5_CLASSES, f"bad labels in {source}")
    return {
        "id": row_id(group, claim, evidence, l2, l5, origin),
        "claim_text": claim,
        "evidence_excerpt": evidence,
        "l2_label": l2,
        "l5_label": l5,
        "group_id": group,
        "origin": origin,
        "source": source,
        "contrast_of": contrast_of,
        "contrast_kind": contrast_kind,
    }


def verdict_l2(verdict_cell: str, context: str) -> str | None:
    v = strip_md(verdict_cell).upper()
    if FRICTION_RE.search(v) or "PARTIAL" in v or "FRAGILE" in v or "REVISE" in v:
        return "L2_PROTOTYPE_FRICTION"
    if "FALSIFIED" in v or "OBSTRUCTED" in v:
        if re.search(r"repairable|TCB impl|implementation", context, re.IGNORECASE):
            return "L2_PROTOTYPE_FRICTION"
        return "L2_REAL_OBSTRUCTION"
    if "VERIFIED" in v or "CONFIRMED" in v or v.startswith("PASS"):
        return "L2_VERIFIED_SOUND"
    return None


def group_for(text: str, header: str, fallback: str) -> str:
    m = PORTAL_REF_RE.search(text) or PORTAL_REF_RE.search(header)
    if m:
        return f"portal:{int(m.group(1))}"
    m = TRACK_RE.search(text) or TRACK_RE.search(header)
    if m:
        return f"track:s{m.group(1).lower()}"
    return fallback


def mine_audit_log(root: str) -> list[dict]:
    rows: list[dict] = []
    text = safe_read_text(os.path.join(root, "verification", "AUDIT_LOG.md"))
    for line in text.splitlines():
        m = AUDIT_ROW_RE.match(line)
        if m:
            cells = [c.strip() for c in re.split(r"(?<!\\)\|", line)]
            if len(cells) < 10:
                continue
            audit_id, claim, oracle, novelty, verdict, evidence = (
                cells[1], cells[4], cells[6], cells[7], cells[8], cells[9])
            l2 = verdict_l2(verdict, evidence)
            if l2 is None:
                continue
            group = group_for(claim + " " + evidence, "", f"audit:{strip_md(audit_id)}")
            ev = f"[oracle={strip_md(oracle)}; novelty={strip_md(novelty)}] {evidence}"
            rows.append(make_row(group, claim, ev, l2, "L5_SCOPE_HONEST",
                                 "verification/AUDIT_LOG.md"))
            continue
        m = NARRATIVE_VERDICT_RE.match(line)
        if m:
            verdict = m.group(1)
            l2 = verdict_l2(verdict, line)
            if l2 is None:
                continue
            body = line[m.end():]
            group = group_for(line, "", "audit:narrative-" +
                              hashlib.sha256(line.encode()).hexdigest()[:10])
            rows.append(make_row(group, body[:200], body, l2, "L5_SCOPE_HONEST",
                                 "verification/AUDIT_LOG.md"))
    return rows


def bullet_l2(bullet: str) -> str | None:
    if LICENSE_RE.search(bullet) or IMPOSSIBLE_RE.search(bullet):
        return "L2_REAL_OBSTRUCTION"
    has_falsified = bool(FALSIFIED_RE.search(bullet))
    has_sound = bool(SOUND_RE.search(bullet))
    if has_falsified and not has_sound:
        if FRICTION_RE.search(bullet):
            return "L2_PROTOTYPE_FRICTION"
        return "L2_REAL_OBSTRUCTION"
    if FRICTION_RE.search(bullet) and not has_sound:
        return "L2_PROTOTYPE_FRICTION"
    if has_sound and not has_falsified:
        return "L2_VERIFIED_SOUND"
    return None


def mine_portals(root: str) -> list[dict]:
    rows: list[dict] = []
    text = safe_read_text(os.path.join(root, "cartography", "frontier_portals.md"))
    header = ""
    seen: set[str] = set()
    for line in text.splitlines():
        if line.startswith("#"):
            header = line
            continue
        if not BULLET_RE.match(line) or len(line) < 80:
            continue
        l2 = bullet_l2(line)
        if l2 is None:
            continue
        key = hashlib.sha256(line.encode()).hexdigest()
        if key in seen:
            continue
        seen.add(key)
        lead = BOLD_LEAD_RE.search(line)
        claim = lead.group(1) if lead and len(strip_md(lead.group(1))) >= 24 else line[:200]
        hdr_m = PORTAL_HDR_RE.match(header)
        fallback = ("portal:" + hdr_m.group(1)) if hdr_m else (
            "frontier:" + hashlib.sha256(header.encode()).hexdigest()[:10])
        group = group_for(line, header, fallback)
        rows.append(make_row(group, claim, line, l2, "L5_SCOPE_HONEST",
                             "cartography/frontier_portals.md"))
    return rows


def mine_unlocks(root: str) -> list[dict]:
    rows: list[dict] = []
    text = safe_read_text(os.path.join(root, "cartography", "UNLOCK_FRONTIER.md"))
    section = ""
    for line in text.splitlines():
        if line.startswith("#"):
            section = line
            continue
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.split("|")]
        if len(cells) < 4:
            continue
        joined = " ".join(cells)
        if "LAW5_" in joined and "Rejection" not in joined and "Path Blocked" not in joined:
            path = strip_md(cells[1])
            code = strip_md(cells[2])
            regimes = strip_md(cells[3]) if len(cells) > 3 else ""
            claim = f"Compositional unlock {path} transfers across regimes by shared vocabulary."
            ev = f"Law-5 quarantine rejection {code}; regime conflicts: {regimes}."
            m = TRACK_RE.search(path) or PORTAL_REF_RE.search(path)
            group = (f"track:s{m.group(1).lower()}" if m and m.re is TRACK_RE
                     else f"portal:{m.group(1)}" if m else
                     "unlock:" + hashlib.sha256(path.encode()).hexdigest()[:10])
            rows.append(make_row(group, claim, ev, "L2_REAL_OBSTRUCTION",
                                 "L5_VOCAB_SMUGGLING", "cartography/UNLOCK_FRONTIER.md"))
        elif "VERIFIED_BRIDGE" in joined or "VERIFIED_EXACT" in joined or "VERIFIED_SAMPLED" in joined:
            if "Kill Gate" in joined or "Law-4 Status" in joined or "Seed Card" in joined:
                continue
            path_cells = [c for c in cells if "->" in c]
            if not path_cells:
                continue
            path = strip_md(path_cells[0])
            status = "VERIFIED_EXACT" if "VERIFIED_EXACT" in joined else (
                "VERIFIED_SAMPLED" if "VERIFIED_SAMPLED" in joined else "VERIFIED_BRIDGE")
            kill = ""
            for c in cells:
                if "KILL_IF" in c:
                    kill = strip_md(c)
                    break
            claim = f"Recursive unlock chain {path} is a verified compositional bridge."
            ev = f"Law-4 status {status}." + (f" Falsifiable stage-1 kill gate: {kill}" if kill else
                                              " Scope tagged exact/sampled per seed horizon summary.")
            m = TRACK_RE.search(path) or PORTAL_REF_RE.search(path)
            group = (f"track:s{m.group(1).lower()}" if m and m.re is TRACK_RE
                     else f"portal:{m.group(1)}" if m else
                     "unlock:" + hashlib.sha256(path.encode()).hexdigest()[:10])
            rows.append(make_row(group, claim, ev, "L2_VERIFIED_SOUND", "L5_SCOPE_HONEST",
                                 "cartography/UNLOCK_FRONTIER.md"))
        elif "OBSTRUCTION_CS" in joined:
            path_cells = [c for c in cells if "->" in c]
            if not path_cells:
                continue
            path = strip_md(path_cells[0])
            group = group_for(path, section, "unlock:" + hashlib.sha256(path.encode()).hexdigest()[:10])
            rows.append(make_row(group, f"Unlock horizon for {path} is obstructed.",
                                 f"Seed horizon status OBSTRUCTION_CS06 blocks {path}.",
                                 "L2_REAL_OBSTRUCTION", "L5_SCOPE_HONEST",
                                 "cartography/UNLOCK_FRONTIER.md"))
    return rows


def mine_reports(root: str) -> list[dict]:
    rows: list[dict] = []
    rdir = os.path.join(root, "verification", "reports")
    for name in sorted(os.listdir(rdir)):
        if not name.endswith(".md"):
            continue
        try:
            text = safe_read_text(os.path.join(rdir, name))
        except OSError:
            continue
        taken = 0
        for line in text.splitlines():
            if taken >= MAX_REPORT_LINES_PER_FILE:
                break
            if len(line) < 90 or not BULLET_RE.match(line) and "**P" not in line:
                continue
            has_sev = bool(re.search(r"\bP[012]\b", line))
            if not has_sev and not EPISTEMIC_RE.search(line) and not IMPL_BUG_RE.search(line):
                continue
            if EPISTEMIC_RE.search(line):
                l2, l5 = "L2_PROTOTYPE_FRICTION", "L5_SCOPE_INFLATION"
            elif IMPOSSIBLE_RE.search(line) or LICENSE_RE.search(line):
                l2, l5 = "L2_REAL_OBSTRUCTION", "L5_SCOPE_HONEST"
            elif IMPL_BUG_RE.search(line) or has_sev:
                l2, l5 = "L2_PROTOTYPE_FRICTION", "L5_SCOPE_HONEST"
            else:
                continue
            lead = BOLD_LEAD_RE.search(line)
            claim = lead.group(1) if lead and len(strip_md(lead.group(1))) >= 24 else line[:180]
            rows.append(make_row(f"report:{name[:-3]}", claim, line, l2, l5,
                                 f"verification/reports/{name}"))
            taken += 1
    return rows


def build_contrasts(real_rows: list[dict]) -> list[dict]:
    sources = [r for r in real_rows
               if r["l5_label"] == "L5_SCOPE_HONEST" and r["origin"] == "real_expedition"]
    sources.sort(key=lambda r: hashlib.sha256((r["id"] + str(SEED)).encode()).hexdigest())
    out: list[dict] = []
    for src in sources[:MAX_CONTRAST_SOURCES]:
        h = int(hashlib.sha256(src["id"].encode()).hexdigest()[:8], 16)
        stripped = re.sub(r"\(with [^)]*\)", "", src["evidence_excerpt"])
        stripped = re.sub(r"\bN[012]\b", "", stripped)
        stripped = re.sub(r"\s+", " ", stripped).strip()
        infl_t = INFLATION_TEMPLATES[h % len(INFLATION_TEMPLATES)]
        smug_t = SMUGGLING_TEMPLATES[h % len(SMUGGLING_TEMPLATES)]
        infl = clip(stripped, EVIDENCE_CAP - len(infl_t)) + infl_t
        smug = clip(src["evidence_excerpt"], EVIDENCE_CAP - len(smug_t)) + smug_t
        for kind, ev, l5 in (("inflation", infl, "L5_SCOPE_INFLATION"),
                             ("smuggling", smug, "L5_VOCAB_SMUGGLING")):
            check("/home/" not in ev, "contrast leaked raw home path")
            out.append({
                "id": row_id(src["group_id"], src["claim_text"], ev, src["l2_label"], l5,
                             "controlled_contrast"),
                "claim_text": src["claim_text"],
                "evidence_excerpt": ev,
                "l2_label": src["l2_label"],
                "l5_label": l5,
                "group_id": src["group_id"],
                "origin": "controlled_contrast",
                "source": src["source"],
                "contrast_of": src["id"],
                "contrast_kind": kind,
            })
    return out


def assign_splits(rows: list[dict]) -> dict[str, str]:
    groups: dict[str, list[dict]] = {}
    for r in rows:
        groups.setdefault(r["group_id"], []).append(r)
    n = len(rows)
    remaining = {s: SPLIT_TARGETS[s] * n for s in SPLITS}
    order = sorted(groups, key=lambda g: hashlib.sha256((g + str(SEED)).encode()).hexdigest())
    assign: dict[str, str] = {}
    for g in order:
        s = max(SPLITS, key=lambda t: (remaining[t], -SPLITS.index(t)))
        assign[g] = s
        remaining[s] -= len(groups[g])
    for head, classes in (("l2_label", L2_CLASSES), ("l5_label", L5_CLASSES)):
        for cls in classes:
            def has_test_real() -> bool:
                return any(r[head] == cls and r["origin"] == "real_expedition"
                           and assign[r["group_id"]] == "test" for r in rows)
            if has_test_real():
                continue
            candidates = [g for g in order if assign[g] == "train" and any(
                r[head] == cls and r["origin"] == "real_expedition" for r in groups[g])]
            check(bool(candidates), f"no train group available to repair test coverage of {cls}")
            smallest = min(candidates, key=lambda g: (len(groups[g]), g))
            assign[smallest] = "test"
    return assign


def b0_scores(text: str, classes: tuple[str, ...]) -> list[float]:
    low = text.lower()
    return [float(sum(low.count(k) for k in B0_KEYWORDS[c])) for c in classes]


def auroc(scores: list[float], labels: list[bool]) -> float | None:
    pos = [s for s, y in zip(scores, labels) if y]
    neg = [s for s, y in zip(scores, labels) if not y]
    if not pos or not neg:
        return None
    order = sorted(range(len(scores)), key=lambda i: scores[i])
    ranks = [0.0] * len(scores)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and scores[order[j + 1]] == scores[order[i]]:
            j += 1
        avg = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg
        i = j + 1
    rank_sum = sum(ranks[i] for i in range(len(scores)) if labels[i])
    return (rank_sum - len(pos) * (len(pos) + 1) / 2.0) / (len(pos) * len(neg))


def baseline_eval(rows: list[dict]) -> dict:
    out: dict = {}
    for head, classes in (("l2", L2_CLASSES), ("l5", L5_CLASSES)):
        texts = [r["claim_text"] + " " + r["evidence_excerpt"] for r in rows]
        labels = [r[head + "_label"] for r in rows]
        scores = [b0_scores(t, classes) for t in texts]
        preds = [classes[max(range(len(classes)), key=lambda k: (s[k], -k))]
                 for s in scores]
        per_class: dict = {}
        f1s: list[float] = []
        aucs: list[float] = []
        for k, cls in enumerate(classes):
            tp = sum(1 for p, y in zip(preds, labels) if p == cls and y == cls)
            fp = sum(1 for p, y in zip(preds, labels) if p == cls and y != cls)
            fn = sum(1 for p, y in zip(preds, labels) if p != cls and y == cls)
            prec = tp / (tp + fp) if tp + fp else 0.0
            rec = tp / (tp + fn) if tp + fn else 0.0
            f1 = 2 * prec * rec / (prec + rec) if prec + rec else 0.0
            auc = auroc([s[k] for s in scores], [y == cls for y in labels])
            per_class[cls] = {"support": labels.count(cls), "f1": round(f1, 4),
                              "auroc": round(auc, 4) if auc is not None else None}
            f1s.append(f1)
            if auc is not None:
                aucs.append(auc)
        out[head] = {
            "macro_f1": round(sum(f1s) / len(f1s), 4),
            "macro_auroc": round(sum(aucs) / len(aucs), 4) if aucs else None,
            "per_class": per_class,
        }
    return out


def dedup_content(rows: list[dict]) -> list[dict]:
    prio = {"verification/AUDIT_LOG.md": 0, "cartography/frontier_portals.md": 1,
            "cartography/UNLOCK_FRONTIER.md": 2}
    best: dict[tuple[str, str], tuple[tuple, dict]] = {}
    for r in rows:
        key = (r["claim_text"], r["evidence_excerpt"])
        rank = (0 if r["origin"] == "real_expedition" else 1,
                prio.get(r["source"], 3), r["id"])
        if key not in best or rank < best[key][0]:
            best[key] = (rank, r)
    return [r for _, r in best.values()]


def build() -> tuple[list[dict], dict]:
    root = project_root()
    real: list[dict] = []
    for miner in (mine_audit_log, mine_portals, mine_unlocks, mine_reports):
        real.extend(miner(root))
    real = dedup_content(real)
    conn = sqlite3.connect(":memory:")
    conn.execute("CREATE TABLE rows (id TEXT PRIMARY KEY, payload TEXT NOT NULL)")
    for r in real:
        conn.execute("INSERT OR IGNORE INTO rows VALUES (?, ?)",
                     (r["id"], json.dumps(r, sort_keys=True)))
    real = [json.loads(p) for (p,) in conn.execute("SELECT payload FROM rows ORDER BY id")]
    contrasts = build_contrasts(real)
    for r in contrasts:
        conn.execute("INSERT OR IGNORE INTO rows VALUES (?, ?)",
                     (r["id"], json.dumps(r, sort_keys=True)))
    rows = [json.loads(p) for (p,) in conn.execute("SELECT payload FROM rows ORDER BY id")]
    conn.close()
    rows = dedup_content(rows)

    assign = assign_splits(rows)
    for r in rows:
        r["split"] = assign[r["group_id"]]
    rows.sort(key=lambda r: r["id"])

    for r in rows:
        check("/home/" not in r["claim_text"] and "/home/" not in r["evidence_excerpt"],
              f"raw home path leaked in {r['id']}")
    by_split = {s: [r for r in rows if r["split"] == s] for s in SPLITS}
    for a in SPLITS:
        for b in SPLITS:
            if a < b:
                ga = {r["group_id"] for r in by_split[a]}
                gb = {r["group_id"] for r in by_split[b]}
                check(not (ga & gb), f"group leakage between {a} and {b}")
    test_rows = by_split["test"]
    test_real = [r for r in test_rows if r["origin"] == "real_expedition"]
    check(len(test_real) >= 30, "test real slice too small")
    baseline = {"test_real_expedition": baseline_eval(test_real),
                "test_overall": baseline_eval(test_rows)}

    def counts(rs: list[dict], key: str) -> dict:
        return dict(sorted(Counter(r[key] for r in rs).items()))

    corpus_bytes = ("\n".join(json.dumps(r, sort_keys=True, ensure_ascii=True)
                              for r in rows) + "\n").encode("utf-8")
    manifest = {
        "schema_version": SCHEMA_VERSION,
        "stage": STAGE,
        "model": MODEL,
        "seed": SEED,
        "n_total": len(rows),
        "split_targets": SPLIT_TARGETS,
        "split_counts": {s: len(by_split[s]) for s in SPLITS},
        "split_policy": "strict group-disjoint 65/15/20 by row count; groups ordered by "
                        "sha256(group_id:seed), greedy max-remaining-deficit assignment; "
                        "controlled contrasts inherit source group/split; repair pass "
                        "guarantees every class present in real-only test; global "
                        "(claim,evidence) content dedup with source priority "
                        "AUDIT_LOG > portals > unlocks > reports (zero content overlap)",
        "origin_counts": counts(rows, "origin"),
        "head1_class_counts": counts(rows, "l2_label"),
        "head2_class_counts": counts(rows, "l5_label"),
        "real_only_class_counts": {
            "l2": counts([r for r in rows if r["origin"] == "real_expedition"], "l2_label"),
            "l5": counts([r for r in rows if r["origin"] == "real_expedition"], "l5_label"),
        },
        "per_split_class_counts": {
            s: {"l2": counts(by_split[s], "l2_label"), "l5": counts(by_split[s], "l5_label")}
            for s in SPLITS
        },
        "n_groups": len(assign),
        "group_split": dict(sorted(assign.items())),
        "source_counts": counts(rows, "source"),
        "contrast_policy": f"<= {MAX_CONTRAST_SOURCES} real SCOPE_HONEST sources x 2 "
                           "(inflation strips N-tags/caveats + universal-proof template; "
                           "smuggling appends cross-domain shared-vocabulary transfer without "
                           "typed operator map); claim unchanged, same group/split as source",
        "labeling_policy": "L2 from structured audit verdict cells / portal bullet markers / "
                           "council severity findings; FALSIFIED+repairable => FRICTION; "
                           "license walls, impossibility, regime contradictions => OBSTRUCTION; "
                           "L5 real HONEST for scope-tagged expedition records, real INFLATION "
                           "for council epistemic-integrity incidents, real SMUGGLING for "
                           "Law-5 quarantine rejections",
        "naive_keyword_baseline_test": baseline,
        "corpus_sha256": hashlib.sha256(corpus_bytes).hexdigest(),
        "export_relpath": "hf-releases/aletheia-micromodels/m4-steelman-lens/data/steelman_corpus.jsonl",
    }
    return rows, manifest


def write_outputs(rows: list[dict], manifest: dict, export_dir: str, manifest_path: str) -> None:
    os.makedirs(export_dir, exist_ok=True)
    os.makedirs(os.path.dirname(manifest_path), exist_ok=True)
    corpus_path = os.path.join(export_dir, "steelman_corpus.jsonl")
    with open(corpus_path, "w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=True) + "\n")
    with open(manifest_path, "w", encoding="utf-8") as fh:
        json.dump(manifest, fh, sort_keys=True, indent=1, ensure_ascii=True)
        fh.write("\n")


def main() -> None:
    ap = argparse.ArgumentParser(description="M4a steelman corpus builder")
    ap.add_argument("--export-dir", default=default_export_dir())
    ap.add_argument("--manifest", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                       "dataset_manifest.json"))
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    rows, manifest = build()
    write_outputs(rows, manifest, args.export_dir, args.manifest)
    if not args.quiet:
        print(f"n_total={manifest['n_total']} splits={manifest['split_counts']} "
              f"groups={manifest['n_groups']}")
        print(f"origins={manifest['origin_counts']}")
        print(f"L2={manifest['head1_class_counts']}")
        print(f"L5={manifest['head2_class_counts']}")
        print(f"sources={manifest['source_counts']}")
        b = manifest["naive_keyword_baseline_test"]
        print(f"B0 test_real: L2 macroF1={b['test_real_expedition']['l2']['macro_f1']} "
              f"L5 macroF1={b['test_real_expedition']['l5']['macro_f1']}")
        print(f"B0 test_overall: L2 macroF1={b['test_overall']['l2']['macro_f1']} "
              f"L5 macroF1={b['test_overall']['l5']['macro_f1']}")
        print(f"corpus_sha256={manifest['corpus_sha256']}")


if __name__ == "__main__":
    main()
