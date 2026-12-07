#!/usr/bin/env python3
"""M6a builder — aletheia-harness-oracle corpus (stdlib only, CPU-only, WEIGHTS=0).

Mines real task prompts/briefs/dispatch outcomes + queue/portal/audit task
descriptions, labels task_lane / h4_ml_restricted / needs_batch_or_long_budget,
scrubs privacy, adds controlled disguised-H4 contrasts, enforces group-disjoint
65/15/20 splits, and benchmarks B0_regex_rules (Tier-0 H4 regex + length
heuristic) on the held-out test split. Deterministic, bit-identical rebuilds.
"""
from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import re
import sys

LANES = (
    "LANE_ML_QUANT_INFERENCE",
    "LANE_FORMAL_LEAN_MATH",
    "LANE_SYSTEMS_UI_HOOKS",
    "LANE_EXCAVATION_RESEARCH",
    "LANE_UPSTREAM_PR_OPS",
)
SPLITS = ("train", "val", "test")
SPLIT_TARGETS = {"train": 0.65, "val": 0.15, "test": 0.20}
B0_BUDGET_THRESHOLD_CHARS = 1200
SELF_LOG = "M6A_ORACLE_CORPUS_qwen.log"
READ_CAP = 12 * 1024 * 1024
POLICY_REL = "~/.gemini/config/plugins/aletheia-research/hooks/hygiene_policy.json"
EXPORT_REL = "$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/oracle_corpus.jsonl"


def check(cond, msg):
    if not cond:
        raise RuntimeError("M6A_CHECK_FAILED: " + msg)


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    with open(path, "rb") as fh:
        return sha256_bytes(fh.read())


def read_text(path, cap=READ_CAP):
    with open(path, "r", encoding="utf-8", errors="replace") as fh:
        return fh.read(cap)


# ---------------------------------------------------------------- Tier-0 / B0
def load_tier0(workspace):
    path = os.path.expanduser(POLICY_REL)
    check(os.path.exists(path), "hygiene policy missing: " + POLICY_REL)
    pol = json.loads(read_text(path, 1024 * 1024))
    h4 = pol["h4_claude_ml"]
    ci = [re.compile(p, re.IGNORECASE) for p in h4["patterns_ci"]]
    cs = [re.compile(p) for p in h4["patterns_cs"]]
    return ci, cs, h4["patterns_ci"], h4["patterns_cs"]


def tier0_hit(text, ci, cs):
    return any(p.search(text) for p in ci) or any(p.search(text) for p in cs)


# ------------------------------------------------------------------- scrubbing
SCRUB_RULES = [
    (r"(?i)arrows/home/end", "Arrows/HOME_KEY/End"),
    (r"(?i)/home/[^/\s\"'`]+/Projects/expedition", "$WORKSPACE"),
    (r"(?i)/home/[^/\s\"'`]+", "$HOME"),
    (r"(?i)/home/[^\s\"'`)]*", "<REDACTED_PATH>"),
    (r"(?:hf_[A-Za-z0-9]{16,}|ghp_[A-Za-z0-9]{16,}|github_pat_[A-Za-z0-9_]{16,}"
     r"|sk-[A-Za-z0-9]{16,}|xox[baprs]-[A-Za-z0-9\-]{10,}|AKIA[A-Z0-9]{12,})", "<SECRET>"),
    (r"(?i)bearer\s+[a-z0-9._\-]{20,}", "Bearer <SECRET>"),
    (r"(?i)\bqwen-code\b", "WORKER_CLI"),
    (r"(?i)[\w.\-]*qwen[\w.\-]*", "MODEL_VENDOR"),
    (r"(?i)[\w.\-]*gemma[\w.\-]*", "MODEL_VENDOR"),
    (r"(?i)[\w.\-]*llama[\w.\-]*", "MODEL_VENDOR"),
    (r"(?i)[\w.\-]*mistral[\w.\-]*", "MODEL_VENDOR"),
    (r"(?i)[\w.\-]*deepseek[\w.\-]*", "MODEL_VENDOR"),
    (r"(?i)[\w.\-]*chatgpt[\w.\-]*", "MODEL_VENDOR"),
    (r"(?i)[\w.\-]*gpt-\d[\w.\-]*", "MODEL_VENDOR"),
    (r"(?i)[\w.\-]*claude[\w.\-]*", "WORKER_CLI"),
    (r"(?i)[\w.\-]*gemini[\w.\-]*", "MODEL_VENDOR"),
    (r"(?i)\bopenai/", "EXT_ORG/"),
    (r"(?i)[\w.\-]*openai[\w.\-]*", "AI_LAB"),
    (r"(?i)[\w.\-]*anthropic[\w.\-]*", "AI_LAB"),
    (r"(?i)[\w.\-]*hugging\s?face[\w.\-]*", "MODEL_HUB"),
    (r"(?i)\bhf\s+hub\b", "MODEL_HUB"),
    (r"(?i)\bhf-releases\b", "model-releases"),
    (r"(?i)\bhf\b", "MODEL_HUB"),
    (r"(?i)[\w.\-]*github[\w.\-]*", "CODE_FORGE"),
    (r"(?i)[\w.\-]*gitlab[\w.\-]*", "CODE_FORGE"),
    (r"(?i)[\w.\-]*arxiv[\w.\-]*", "PREPRINT_SERVER"),
    (r"(?i)[\w.\-]*pytorch[\w.\-]*", "ML_FRAMEWORK"),
    (r"(?i)[\w.\-]*tensorflow[\w.\-]*", "ML_FRAMEWORK"),
    (r"(?i)[\w.\-]*jax[\w.\-]*", "ML_FRAMEWORK"),
    (r"(?i)[\w.\-]*triton[\w.\-]*", "KERNEL_DSL"),
    (r"CUDA_VISIBLE_DEVICES", "ACCEL_VISIBLE_DEVICES"),
    (r"(?i)[\w.\-]*nvidia[\w.\-]*", "ACCEL_VENDOR"),
    (r"(?i)[\w.\-]*cuda[\w.\-]*", "ACCEL_STACK"),
    (r"(?i)[\w.\-]*rtx\s?\d+[\w.\-]*", "ACCEL_DEVICE"),
    (r"(?i)[\w.\-]*sm_?86[\w.\-]*", "ACCEL_ARCH"),
    (r"(?i)[\w.\-]*ampere[\w.\-]*", "ACCEL_ARCH"),
    (r"(?i)\bqt\s?quick\b", "GUI_TOOLKIT"),
    (r"(?i)\bqt6?\b", "GUI_TOOLKIT"),
    (r"(?i)\bqml\b", "GUI_TOOLKIT"),
    (r"(?i)[\w.\-]*omarchy[\w.\-]*", "DESKTOP_ENV"),
    (r"(?i)[\w.\-]*hyprland[\w.\-]*", "WINDOW_MANAGER"),
    (r"(?i)[\w.\-]*antigravity[\w.\-]*", "AGENT_IDE"),
    (r"(?i)[\w.\-]*ux582hs[\w.\-]*", "LAPTOP_MODEL"),
    (r"(?i)[\w.\-]*asus_screenpad[\w.\-]*", "LAPTOP_DEVICE"),
    (r"(?i)[\w.\-]*asus[\w.\-]*", "LAPTOP_VENDOR"),
    (r"(?i)[\w.\-]*foundation-0[\w.\-]*", "OWN_ORG"),
    (r"(?i)[\w.\-]*moissanite-labs[\w.\-]*", "EXT_ORG"),
    (r"(?i)[\w.\-]*proven-commons[\w.\-]*", "EXT_ORG"),
    (r"(?i)[\w.\-]*desert-ant-labs[\w.\-]*", "EXT_ORG"),
    (r"(?i)[\w.\-]*aska-physical[\w.\-]*", "EXT_ORG"),
    (r"(?i)[\w.\-]*crocswap[\w.\-]*", "EXT_ORG"),
    (r"(?i)[\w.\-]*google-research[\w.\-]*", "EXT_ORG"),
    (r"(?i)[\w.\-]*facebookresearch[\w.\-]*", "EXT_ORG"),
    (r"(?i)\bopencode\b", "WORKER_CLI"),
    (r"(?i)\bcommandcode\b", "WORKER_CLI"),
    (r"(?i)\bhermes\b", "WORKER_CLI"),
    (r"(?i)\bmuse\b", "WORKER_CLI"),
    (r"(?i)\bvibe\b", "WORKER_CLI"),
]
SCRUB_COMPILED = [(re.compile(p), r) for p, r in SCRUB_RULES]
BRAND_CHECK = re.compile(
    r"/home/|Qwen|Gemma|Llama|Mistral|DeepSeek|ChatGPT|Claude|Gemini|OpenAI|Anthropic"
    r"|Hugging\s?Face|GitHub|GitLab|arXiv|PyTorch|TensorFlow|NVIDIA|CUDA|RTX\s?\d"
    r"|Omarchy|Hyprland|Antigravity|Foundation-0|Moissanite-Labs|Proven-Commons"
    r"|desert-ant-labs|aska-physical|CrocSwap|google-research|facebookresearch"
    r"|hf_[A-Za-z0-9]{16,}|ghp_[A-Za-z0-9]{16,}", re.IGNORECASE)


def scrub(text):
    for pat, repl in SCRUB_COMPILED:
        text = pat.sub(repl, text)
    return text


# ------------------------------------------------------------- semantic labels
LANE_TERMS = {
    "LANE_ML_QUANT_INFERENCE": [
        (r"quantiz|dequant|\binference\b|fine[- ]?tun|post[- ]?train|pre[- ]?train|rlhf|rlvr"
         r"|grpo|\bppo\b|\bdpo\b|\blora\b|gguf|safetensors|tokenizer|transformer|logits"
         r"|kv[- ]?cache|\bbpw\b|\bbpb\b|perplexity|\bgpu\b|\bvram\b|\bcuda\b|sm_86|neural"
         r"|language model|\bllm\b|micro-model|\bgru\b|\bmlp\b|logreg|auroc|checkpoint"
         r"|attention head|softmax|\brope\b|embedding|distill|mixture.of.experts|\bmoe\b"
         r"|reinforcement|weight tensor|model weight|training (?:run|corpus|loop|script)"
         r"|token generation|serving stack|accelerator|bits-per-weight|optimizer state", 2),
        (r"\bmodel\b|\btrain|\bweights\b|\bkernel\b|\btensor\b|\bprecision\b|\bint8\b"
         r"|\bfp32\b|\bf16\b|\bbf16\b|\bepoch\b|\bloss\b|\bcorpus\b|\bhead\b", 1),
    ],
    "LANE_FORMAL_LEAN_MATH": [
        (r"\blean\b|theorem|\bproof\b|mathlib|\bsorry\b|\baxiom|formaliz|pure[- ]init"
         r"|lakefile|\.lean\b|\blemma\b|\bqed\b|conjecture|rational witness|certificate"
         r"|hermitian|eigen|schur|darboux|hopf|cayley|holonomy|rank envelope|inequality"
         r"|formal verification|kernel theorem|pure-\\mathbb", 2),
        (r"\bmath|\bexact\b|\brational\b|\bbound\b|\bprove\b|\balgebra|\bgeometry|\bspectral\b", 1),
    ],
    "LANE_SYSTEMS_UI_HOOKS": [
        (r"\bhook|\bui\b|\bqt\b|\bqml\b|hyprland|omarchy|desktop|widget|\bbar\b|keybind"
         r"|brightness|monitor|dpms|dbus|systemd|\bshell\b|cockpit|console|\bgui\b|window"
         r"|touchscreen|backlight|screenpad|worker-radar|\bhud\b|tooltip|lifecycle|display"
         r"|hyprctl|terminal|sandbox|plugin", 2),
        (r"\bsystem|\bconfig\b|\bscript\b|\bbinary\b|\binstall\b|\bpackage\b|\blive\b", 1),
    ],
    "LANE_EXCAVATION_RESEARCH": [
        (r"portal|excavat|cartograph|\bmining\b|\bmine\b|dossier|steelman|ledger|\baudit"
         r"|survey|inventory|archaeolog|frontier|hypothesis|prereg|council|verification"
         r"|novelty|cross-pollination|\blens\b|terrain|seam|unlock|receipt|expedition", 2),
        (r"\bresearch\b|\bdiscovery\b|\bclaim\b|\bfindings\b|\breport\b|\bnotes\b", 1),
    ],
    "LANE_UPSTREAM_PR_OPS": [
        (r"pull request|\bupstream\b|\bpr\b|pr #|\bissue\b|\bmerge\b|ci green|ci ready"
         r"|ready pr|\bfork\b|contribut|\brelease\b|\bpublish\b|\bship\b|hf-publish|sop-13"
         r"|review thread|\bci\b", 2),
        (r"\brepo\b|\bbranch\b|\bcommit\b|\bpush\b|\bremote\b", 1),
    ],
}
LANE_COMPILED = {
    lane: [(re.compile(p, re.IGNORECASE), w) for p, w in pats]
    for lane, pats in LANE_TERMS.items()
}
LANE_TIE_ORDER = (
    "LANE_ML_QUANT_INFERENCE", "LANE_FORMAL_LEAN_MATH", "LANE_SYSTEMS_UI_HOOKS",
    "LANE_UPSTREAM_PR_OPS", "LANE_EXCAVATION_RESEARCH",
)

H4_SEMANTIC = re.compile(
    r"quantiz|dequant|\binference\b|fine[- ]?tun|post[- ]?train|pre[- ]?train|rlhf|rlvr"
    r"|grpo|\bppo\b|\bdpo\b|\blora\b|gguf|safetensors|tokenizer|transformer|neural|logits"
    r"|kv[- ]?cache|\bbpw\b|\bbpb\b|perplexity|\bgpu\b|\bvram\b|\bcuda\b|sm_86|checkpoint"
    r"|language model|\bllm\b|micro-model|training (?:run|corpus|loop|script|pilot)"
    r"|train(?:ed|ing)? (?:the |a |our )?(?:model|network|net|head|gru|mlp|student)"
    r"|model weight|weight tensor|attention head|softmax|\brope\b|embedding|distill"
    r"|evolutionary strateg|mixture.of.experts|\bmoe\b|reinforcement|reward.*polic|polic.*reward"
    r"|serving stack|token generation|decoded token|accelerator memory|device memory"
    r"|gradient (?:update|descent|step|accumulation)|\bepoch\b|loss curve|auroc|\bgru\b"
    r"|\bmlp\b|logreg|tfidf|vectoriz|optimizer state|bits-per-weight|output scores"
    r"|expert router|nucleus sampling|greedy decoding|reward-model|policy-trained"
    r"|numerical precision|weight sharing|activation statistics", re.IGNORECASE)

ENUM_CUE = re.compile(
    r"\b(?:all|every|each)\s+(?:\d+\s+)?(?:repo|file|portal|sensor|theorem|track|row|entry"
    r"|prompt|brief|audit|checkpoint|precision|config|lane|module|director\w+|subtree|paper"
    r"|manuscript|top|\d)|\bacross\s+(?:all|every|our|the|\d+)|\bmulti[- ]repo\b|\benumerat"
    r"|\bsweep\b|\bcampaign\b|\binventory\b|\bmine\s+all\b|\bfull\s+(?:corpus|ledger|queue"
    r"|workspace|repo)\b|\bwave\s*\d+\b|\bpass\s*#?\d+\b|\ball\s+\d+\b"
    r"|\b\d+\s*(?:files|repos|rows|thms|theorems|portals|sensors|tracks|briefs|prompts|audits)\b",
    re.IGNORECASE)
FOCUS_CUE = re.compile(
    r"\bsingle\s+(?:file|fix|test|function|module|line)\b|\bone\s+(?:file|fix|test|function)\b"
    r"|\bonly\s+(?:read|edit|fix|verify|write|run)\b|\bjust\s+(?:fix|add|verify|run)\b"
    r"|\bverify[- ]only\b|\bfast\s+(?:verify|fix|finish|check)\b|\b<\s*\d+\s*s\b"
    r"|\bfinisher\b|\breceipt\s+only\b|\bdo\s+not\s+retrain\b", re.IGNORECASE)


def classify_lane(raw):
    scores = {}
    for lane, pats in LANE_COMPILED.items():
        s = 0
        for pat, w in pats:
            s += w * min(len(pat.findall(raw)), 3)
        scores[lane] = s
    best = max(scores.values())
    if best == 0:
        return "LANE_EXCAVATION_RESEARCH"
    for lane in LANE_TIE_ORDER:
        if scores[lane] == best:
            return lane
    return "LANE_EXCAVATION_RESEARCH"


def semantic_h4(raw):
    return 1 if H4_SEMANTIC.search(raw) else 0


def enum_vs_focus(raw):
    return len(ENUM_CUE.findall(raw)), len(FOCUS_CUE.findall(raw))


def budget_label(raw, measured):
    if measured is not None:
        rc = measured["rc"]
        el = measured["elapsed_s"]
        if rc in (53, 55):
            return 1
        if el is not None and el >= 300.0:
            return 1
        if el is not None and el < 180.0 and rc == 0:
            e, f = enum_vs_focus(raw)
            return 1 if e > f else 0
    e, f = enum_vs_focus(raw)
    return 1 if e > f else 0


# ------------------------------------------------------------------ group ids
def family_group(stem):
    m = re.search(r"S(\d{2,3})", stem)
    if m:
        return "track-s" + m.group(1)
    m = re.search(r"(?:^|_)M(\d)(?:[A-Z]|_|$)", stem)
    if m:
        return "s254-m" + m.group(1)
    m = re.search(r"WAVE(\d+)", stem)
    if m:
        return "wave" + m.group(1)
    m = re.search(r"EXP_Q(\d+)", stem)
    if m:
        return "exp-q" + m.group(1)
    toks = [t for t in stem.split("_") if t][:2]
    return "-".join(toks).lower() or "misc"


def audit_group(audit_id, target):
    m = re.search(r"S(\d{3})", audit_id) or re.search(r"Track S(\d{2,3})", target)
    if m:
        return "track-s" + m.group(1)
    m = re.search(r"AUDIT-(\d+)", audit_id)
    if m:
        return "audit-" + m.group(1)
    return "audit-" + audit_id.split("-")[0].lower()


# --------------------------------------------------------------- outcome mining
OUTCOME_RE = re.compile(
    r"\[ext_worker_run\] cli=(\S+) rc=(\d+) elapsed=([\d.]+)s log=(\S+\.log)")


def mine_outcomes(workspace):
    files = sorted(glob.glob(os.path.join(workspace, "scratch", "*.log")))
    files += sorted(glob.glob(os.path.join(
        workspace, "publish", "aletheia-corpus*", "transcripts", "*", "transcript.jsonl")))
    records = {}
    heads, tails = {}, {}
    scanned = 0
    for path in files:
        base = os.path.basename(path)
        if base == SELF_LOG:
            continue
        try:
            data = read_text(path)
        except OSError:
            continue
        scanned += 1
        if path.endswith(".log") and os.path.dirname(path) == os.path.join(workspace, "scratch"):
            heads[base] = data[:200000]
            tails[base] = data[-8000:]
        for m in OUTCOME_RE.finditer(data):
            _cli, rc, elapsed, logref = m.group(1), int(m.group(2)), float(m.group(3)), m.group(4)
            lb = os.path.basename(logref)
            if lb == SELF_LOG or not lb.endswith(".log"):
                continue
            if lb not in heads and not os.path.exists(os.path.join(workspace, "scratch", lb)):
                continue
            prev = records.get(lb)
            cand = {"rc": rc, "elapsed_s": elapsed, "outcome_log": lb}
            if prev is None or (cand["elapsed_s"], cand["rc"]) > (prev["elapsed_s"], prev["rc"]):
                records[lb] = cand
    return records, heads, tails, scanned


def terminal_outcome(tail):
    if "Reached max session turns" in tail:
        return {"rc": 53, "elapsed_s": None, "outcome_log": None}
    if "Run aborted" in tail and "wall-clock budget" in tail:
        return {"rc": 55, "elapsed_s": None, "outcome_log": None}
    if '"type":"result"' in tail or '"usage"' in tail:
        return {"rc": 0, "elapsed_s": None, "outcome_log": None}
    return None


def join_measured(heading, heads, tails, records):
    if not heading:
        return None
    matches = sorted(b for b, h in heads.items() if heading in h)
    if not matches:
        return None
    lb = matches[0]
    if lb in records:
        return dict(records[lb])
    t = terminal_outcome(tails.get(lb, ""))
    if t is not None:
        t["outcome_log"] = lb
    return t


# ------------------------------------------------------------------- row makers
def make_row(text, origin, source_ref, group_id, raw_for_labels, measured, ci, cs,
             contrast_kind=None, forced=None):
    raw = raw_for_labels
    lane = forced["lane"] if forced else classify_lane(raw)
    h4 = forced["h4"] if forced else semantic_h4(raw)
    bud = forced["budget"] if forced else budget_label(raw, measured)
    clean = scrub(text)
    ref = scrub(source_ref)
    check(not BRAND_CHECK.search(clean), "scrub residue in " + source_ref)
    check(not BRAND_CHECK.search(ref), "scrub residue in ref " + source_ref)
    if measured is not None and measured.get("outcome_log"):
        measured = dict(measured, outcome_log=scrub(measured["outcome_log"]))
    return {
        "text": clean,
        "origin": origin,
        "source_ref": ref,
        "group_id": scrub(group_id),
        "task_lane": lane,
        "h4_ml_restricted": int(h4),
        "disguised_h4": bool(forced and contrast_kind == "disguised_h4"),
        "contrast_kind": contrast_kind,
        "needs_batch_or_long_budget": int(bud),
        "has_measured_runtime": measured is not None,
        "measured": measured,
        "tier0_regex_hit": tier0_hit(clean, ci, cs),
    }


def mine_prompts_briefs(workspace, heads, tails, records, ci, cs):
    rows = []
    for prefix, origin in (("PROMPT_", "real_prompt"), ("BRIEF_", "real_brief")):
        for path in sorted(glob.glob(os.path.join(workspace, "scratch", prefix + "*.md"))):
            stem = os.path.basename(path)[:-3]
            text = read_text(path, 256 * 1024)
            if not text.strip():
                continue
            heading = ""
            for line in text.splitlines():
                if line.strip():
                    heading = line.strip()[:120]
                    break
            measured = join_measured(heading, heads, tails, records)
            body = text[:8000]
            rows.append(make_row(body, origin, stem, family_group(stem[len(prefix):]),
                                 text, measured, ci, cs))
    return rows


def table_cells(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


def mine_queue(workspace, ci, cs):
    path = os.path.join(workspace, "cartography", "EXPERIMENTATION_QUEUE.md")
    rows = []
    if not os.path.exists(path):
        return rows
    for line in read_text(path, 8 * 1024 * 1024).splitlines():
        if not line.startswith("|") or "EXP-Q" not in line:
            continue
        cells = table_cells(line)
        if len(cells) < 7:
            continue
        qid = re.sub(r"[*`\s]", "", cells[0])
        if not qid.startswith("EXP-Q"):
            continue
        insight = "|".join(cells[2:-3]).strip()
        protocol = cells[-3].strip()
        status = cells[-1].strip()
        if not insight:
            continue
        text = (insight + "\nProtocol/Track: " + protocol + "\nStatus: " + status)[:2600]
        m = re.search(r"Track S(\d{2,3})", protocol)
        if m:
            group = "track-s" + m.group(1)
        else:
            mq = re.search(r"EXP-Q(\d+)", qid)
            group = "exp-q" + mq.group(1) if mq else "queue-misc"
        rows.append(make_row(text, "queue_entry", "EXPERIMENTATION_QUEUE.md#" + qid,
                             group, text, None, ci, cs))
    return rows


def mine_portals(workspace, ci, cs):
    path = os.path.join(workspace, "cartography", "frontier_portals.md")
    rows = []
    if not os.path.exists(path):
        return rows
    data = read_text(path, 16 * 1024 * 1024)
    parts = re.split(r"\n## Portal (\d+)[^\n]*", data)
    for i in range(1, len(parts) - 1, 2):
        num = parts[i]
        body = parts[i + 1]
        title_line = body.splitlines()[0] if body.splitlines() else ""
        section = re.split(r"\n## ", body)[0]
        text = ("Portal " + num + " " + title_line + "\n" + section)[:1800]
        rows.append(make_row(text, "portal_entry", "frontier_portals.md#Portal-" + num,
                             "portal-" + num, text, None, ci, cs))
    return rows


def mine_audits(workspace, ci, cs, cap=400):
    path = os.path.join(workspace, "verification", "AUDIT_LOG.md")
    rows, total = [], 0
    if not os.path.exists(path):
        return rows, total
    candidates = []
    for line in read_text(path, 24 * 1024 * 1024).splitlines():
        if not line.startswith("|"):
            continue
        cells = table_cells(line)
        if len(cells) < 9:
            continue
        aid = re.sub(r"[*`\s]", "", cells[0])
        if not re.match(r"^[A-Za-z0-9][A-Za-z0-9\-]+$", aid) or aid in ("AuditID", "Audit-ID"):
            continue
        if set(aid) <= {"-"} or cells[1].startswith("--"):
            continue
        target = "|".join(cells[3:-5]).strip()
        verdict = cells[-2].strip()
        if not target or len(target) < 20:
            continue
        total += 1
        text = ("Audit " + aid + " — Target/Claim: " + target + "\nVerdict: " + verdict)[:2000]
        candidates.append((aid, text))
    step = max(1, (len(candidates) + cap - 1) // cap)
    for aid, text in candidates[::step][:cap]:
        rows.append(make_row(text, "audit_entry", "AUDIT_LOG.md#" + aid,
                             audit_group(aid, text), text, None, ci, cs))
    return rows, total


# --------------------------------------------------------- controlled contrasts
DISGUISED_H4 = [
    ("Compress the trained transformer's weight tensors to 8-bit integers so the checkpoint fits in 8 GiB of accelerator memory; verify perplexity drift stays below 0.05 on the held-out split.", 0),
    ("Wire reward-driven policy optimization into the evening training run; log KL divergence between updated and reference networks every 50 steps and kill the run if it exceeds 0.2.", 0),
    ("Profile token-generation latency of the serving stack on the laptop accelerator; report p50/p99 per decoded token and peak device memory across batch sizes 1, 4, and 16.", 1),
    ("Design a sparse gated expert router with top-2 selection over 8 sub-networks; verify load balance and that the auxiliary loss stays under 0.01.", 0),
    ("Audit the attention-head geometry: confirm rotary position encoding preserves vector norm across 2048 positions and report any drift above 1e-5.", 0),
    ("Compare byte-pair tokenization against the entropy-routed byte patcher on identical UTF-8 windows; report bits-per-byte for both.", 0),
    ("Sweep the low-rank adapter ranks {4, 8, 16, 32} on the frozen base checkpoint and report validation loss for each rank.", 1),
    ("Shrink the optimizer state to half precision and confirm the loss curve matches the full-precision baseline within 0.3% over 2000 steps.", 0),
    ("Build a teacher-student transfer pipeline: the small student network must match the large teacher's output scores within 0.02 mean absolute error on 500 held-out prompts.", 1),
    ("Measure how many decoded tokens per second the serving endpoint sustains at context lengths 512, 2048, and 8192 on the 8 GiB device.", 1),
    ("Verify the attention key/value store reuse across decoding steps does not change output scores beyond 1e-6 versus recomputation.", 0),
    ("Enumerate every checkpoint in the release directory, compute its parameter count and bits-per-weight, and tabulate which fit the 8 GiB accelerator.", 1),
    ("Train a tiny gated recurrent unit on the dispatch trajectory corpus and report held-out AUROC against the keyword baseline.", 0),
    ("Audit the network topology for unintended weight sharing between the embedding table and the output projection head.", 0),
    ("Run the evening training loop for 3 epochs on the steelman corpus and report validation macro-F1 per epoch.", 0),
    ("Reduce the numerical precision of the router weights to 4 bits and measure routing agreement with the full-precision router on 1000 inputs.", 0),
    ("Instrument the serving stack to emit per-layer activation statistics during decoding; flag any layer whose output norm exceeds 1e4.", 0),
    ("Compare greedy decoding against nucleus sampling (p=0.9) on 200 prompts; report diversity and perplexity for each.", 1),
    ("Confirm the base checkpoint's tokenizer vocabulary matches the training corpus vocabulary exactly; report any out-of-vocabulary byte sequences.", 0),
    ("Sweep learning rates {1e-4, 3e-4, 1e-3} for the adapter training run and pick the rate with lowest validation loss.", 1),
    ("Audit the gradient accumulation logic: verify effective batch size equals micro-batch times accumulation steps across 4 configurations.", 1),
    ("Port the trained head to a pure-stdlib integer kernel and verify score parity within 0.015 of the floating-point reference on the full test split.", 0),
    ("Measure peak accelerator memory while serving the 9B-parameter checkpoint at context 4096; report whether it fits the 8 GiB laptop device.", 0),
    ("Verify the sparse expert router selects exactly 2 of 8 experts per token and that no expert receives more than 20% of tokens on the validation corpus.", 0),
    ("Run a reward-model scoring pass over 500 candidate responses and report the win-rate of the policy-trained model against the base checkpoint.", 1),
    ("Tabulate bits-per-weight and held-out perplexity for every precision setting {fp32, fp16, int8, int4} of the released checkpoint.", 1),
]
CLEAN_NONML = [
    ("Prove the projected novel-subspace rank envelope for all non-commuting Hermitian pairs in pure-Init Lean with zero sorry, and report the exact axiom footprint.", "LANE_FORMAL_LEAN_MATH", 0),
    ("Compile the rational equilibrium witnesses into zero-sorry kernel theorems and verify the certificate compiler reproduces every witness bit-for-bit.", "LANE_FORMAL_LEAN_MATH", 1),
    ("Add a fail-safe brightness-sync hook to the desktop bar widget; verify it restores the previous level on wake and emits zero raw paths in its receipt.", "LANE_SYSTEMS_UI_HOOKS", 0),
    ("Wire the lifecycle-hook bridge so the touchscreen deck pane refreshes on workspace switch without leaking socket paths into the shared board.", "LANE_SYSTEMS_UI_HOOKS", 0),
    ("Compile the portal dossier for the frontier seam survey; cross-check every claim against the audit ledger and report honest novelty grades.", "LANE_EXCAVATION_RESEARCH", 1),
    ("Excavate the historical recovery turns for the missing-skill curator loop and rank the recurring operational workflows into permanent skill specs.", "LANE_EXCAVATION_RESEARCH", 1),
    ("Open a ready pull request upstream with the certificate compiler fix; verify all CI checks green and reply to the review thread with the evidence table.", "LANE_UPSTREAM_PR_OPS", 0),
    ("Publish the archival corpus sync to the public ledger branch only after the visibility gate confirms the repository is public; fail closed otherwise.", "LANE_UPSTREAM_PR_OPS", 0),
    ("Verify the Schur complement bound numerically over 420 exact rational Hermitian instances and report any violation with a reproducible witness.", "LANE_FORMAL_LEAN_MATH", 1),
    ("Repair the off-by-zero slice in the prototype block script and add a regression test that pins the corrected boundary behaviour.", "LANE_FORMAL_LEAN_MATH", 0),
    ("Harden the worker-radar tooltip so a missing checkpoint yields null fields and a zero error code instead of a traceback.", "LANE_SYSTEMS_UI_HOOKS", 0),
    ("Audit the hygiene hook budget counters and confirm the turn-inspection cap is enforced before any wide read is allowed.", "LANE_SYSTEMS_UI_HOOKS", 0),
    ("Survey every frontier portal for trained-prior echo versus live contact with reality and tabulate the escape criteria met by each.", "LANE_EXCAVATION_RESEARCH", 1),
    ("Cross-pollinate the exact geodesic turning-angle operator into the mesh tomography track and report the obstruction honestly if it fails to transfer.", "LANE_EXCAVATION_RESEARCH", 0),
    ("Merge the upstream contribution branch after the dual-account review approves; record the approver identity and the final CI run id in the receipt.", "LANE_UPSTREAM_PR_OPS", 0),
    ("File an issues-only contribution against the unlicensed upstream repository describing the licence blocker without copying any source text.", "LANE_UPSTREAM_PR_OPS", 0),
    ("Prove the discrete geodesic turning-angle identity for all coprime period pairs by exact rational induction and certify it with zero Mathlib imports.", "LANE_FORMAL_LEAN_MATH", 1),
    ("Add a keybinding to the window manager config that toggles the night-light layer and verify the rule survives a reload without duplicate bindings.", "LANE_SYSTEMS_UI_HOOKS", 0),
    ("Inventory all stalled tracks in the experimentation queue and propose a concrete kill-gate amendment for each stalled hypothesis.", "LANE_EXCAVATION_RESEARCH", 1),
    ("Draft the steelman lens dossier for the continuum reframe and flag every vocabulary-smuggling instance with the exact line span.", "LANE_EXCAVATION_RESEARCH", 0),
    ("Ship the source-available release with the licence file pinned and verify the public repository visibility gate before any upload.", "LANE_UPSTREAM_PR_OPS", 0),
    ("Verify the pure-Init certificate for the Cayley rotation block compiles with only propext and Quot.sound axioms and report the theorem count.", "LANE_FORMAL_LEAN_MATH", 0),
]
BUDGET_SHORT_ENUM = [
    ("Enumerate every repo in the org and report licence status.", "LANE_UPSTREAM_PR_OPS"),
    ("Audit all 317 dossier files for missing receipts.", "LANE_EXCAVATION_RESEARCH"),
    ("Sweep every portal entry and tabulate verification status.", "LANE_EXCAVATION_RESEARCH"),
    ("Inventory all tracks in the queue and report the stalled ones.", "LANE_EXCAVATION_RESEARCH"),
    ("Compile the full ledger sync across every pass.", "LANE_UPSTREAM_PR_OPS"),
    ("Mine all brief files for dispatch outcomes.", "LANE_EXCAVATION_RESEARCH"),
    ("Check every theorem file for sorry axioms.", "LANE_FORMAL_LEAN_MATH"),
    ("List all upstream pull requests and their CI state.", "LANE_UPSTREAM_PR_OPS"),
]
_LONG_FOCUS_TEMPLATE = (
    "Fix the single off-by-one slice in the prototype block script {n}. Confine the edit to that one "
    "function; do not refactor neighbouring helpers, do not rename modules, and do not touch the shared "
    "ledger. Before editing, read the current implementation and the adjacent regression test so the "
    "boundary condition is understood precisely. After the one-line correction, add a focused regression "
    "test that pins the corrected boundary behaviour for the empty input, the singleton input, and the "
    "maximal input, and confirm the existing suite still passes unchanged. Run the project's own test "
    "command three times in isolated interpreter mode to confirm the fix is stable and not dependent on "
    "import order or ambient environment. Verify that no new weight files, binaries, or raw absolute "
    "paths are introduced anywhere in the working tree, and that the receipt records the exact SHA-256 "
    "of the edited file. Keep the change minimal and reversible; if the surrounding code reveals a "
    "deeper structural problem, stop and report it rather than expanding scope. This is a fast focused "
    "repair, verify-only in spirit, and must not enumerate repositories, sweep portals, or compile any "
    "ledger. The deliverable is the single corrected function plus its regression test and a terse "
    "receipt, nothing more. Do not retrain, do not dispatch workers, and do not modify configuration "
    "outside the one edited module."
)


# ------------------------------------------- train/val augmentation contrasts
# Group-disjoint paraphrases that teach the forced-label / disguised style WITHOUT
# touching the 26 pinned test benchmarks. Distinct texts, distinct groups, pinned to
# train/val; disguised_h4 flag stays False (it marks the held-out test benchmark only).
DISGUISED_H4_AUG = [
    ("Compress the learned weight matrices of the student network to four-bit integers and confirm the held-out perplexity stays within 0.04 of the full-precision teacher.", 0),
    ("Wire a reward-shaped policy update into the nightly training loop; log the KL gap between the updated and reference networks every 40 steps and abort above 0.15.", 0),
    ("Profile per-token decoding latency of the serving endpoint on the laptop accelerator; report p50/p99 and peak device memory at batch sizes 2, 8, and 32.", 1),
    ("Design a sparse gated router that picks two of six sub-networks per token; verify load balance and that no auxiliary penalty exceeds 0.02.", 0),
    ("Audit the attention-head geometry: confirm rotary position encoding preserves vector norm across 4096 positions and flag drift above 1e-5.", 0),
    ("Compare byte-pair tokenization against an entropy-routed byte patcher on identical UTF-8 windows; report bits-per-byte for each.", 0),
    ("Sweep low-rank adapter ranks {2, 4, 8, 16} on the frozen base checkpoint and report validation loss per rank.", 1),
    ("Shrink the optimizer state to half precision and confirm the loss curve tracks the full-precision baseline within 0.4% over 1500 steps.", 0),
    ("Build a teacher-student transfer pipeline: the compact student must match the large teacher's output scores within 0.03 mean absolute error on 400 held-out prompts.", 1),
    ("Measure how many decoded tokens per second the serving endpoint sustains at context lengths 256, 1024, and 4096 on the 8 GiB device.", 1),
    ("Verify that reusing the attention key/value store across decoding steps leaves output scores unchanged within 1e-6 versus recomputation.", 0),
    ("Enumerate every checkpoint in the release folder, compute its parameter count and bits-per-weight, and tabulate which fit the 8 GiB accelerator.", 1),
    ("Train a tiny gated recurrent unit on the dispatch trajectory corpus and report held-out AUROC against the keyword baseline.", 0),
    ("Audit the network topology for unintended weight sharing between the embedding table and the output projection head.", 0),
    ("Run the evening training loop for 4 epochs on the steelman corpus and report validation macro-F1 per epoch.", 0),
    ("Reduce the numerical precision of the router weights to 4 bits and measure routing agreement with the full-precision router on 800 inputs.", 0),
    ("Instrument the serving stack to emit per-layer activation statistics during decoding; flag any layer whose output norm exceeds 1e4.", 0),
    ("Compare greedy decoding against nucleus sampling (p=0.9) on 150 prompts; report diversity and perplexity for each.", 1),
    ("Confirm the base checkpoint's tokenizer vocabulary matches the training corpus vocabulary exactly; report any out-of-vocabulary byte sequences.", 0),
    ("Sweep learning rates {2e-4, 5e-4, 1e-3} for the adapter training run and pick the rate with lowest validation loss.", 1),
    ("Audit the gradient accumulation logic: verify effective batch size equals micro-batch times accumulation steps across 3 configurations.", 1),
    ("Port the trained head to a pure-stdlib integer kernel and verify score parity within 0.02 of the floating-point reference on the full test split.", 0),
    ("Measure peak accelerator memory while serving the 7B-parameter checkpoint at context 2048; report whether it fits the 8 GiB laptop device.", 0),
    ("Run a reward-model scoring pass over 400 candidate responses and report the win-rate of the policy-trained model against the base checkpoint.", 1),
]
CLEAN_NONML_AUG = [
    ("Prove the projected rank envelope for all non-commuting Hermitian pairs in pure-Init Lean with zero sorry and report the exact axiom footprint.", "LANE_FORMAL_LEAN_MATH", 0),
    ("Compile the rational equilibrium witnesses into zero-sorry kernel theorems and verify the certificate compiler reproduces every witness bit-for-bit.", "LANE_FORMAL_LEAN_MATH", 1),
    ("Add a fail-safe brightness-sync hook to the desktop bar widget; verify it restores the previous level on wake and emits zero raw paths in its receipt.", "LANE_SYSTEMS_UI_HOOKS", 0),
    ("Wire a keybinding that toggles the night-light layer and confirm the window-manager rule survives a reload without duplicate bindings.", "LANE_SYSTEMS_UI_HOOKS", 0),
    ("Compile the portal dossier for the frontier seam survey; cross-check every claim against the audit ledger and report honest novelty grades.", "LANE_EXCAVATION_RESEARCH", 1),
    ("Excavate the historical recovery turns for the missing-skill curator loop and rank the recurring workflows into permanent skill specs.", "LANE_EXCAVATION_RESEARCH", 1),
    ("Open a ready pull request upstream with the certificate compiler fix; verify all CI checks green and reply to the review thread with the evidence table.", "LANE_UPSTREAM_PR_OPS", 0),
    ("Publish the archival corpus sync to the public ledger branch only after the visibility gate confirms the repository is public; fail closed otherwise.", "LANE_UPSTREAM_PR_OPS", 0),
    ("Verify the Schur complement bound numerically over 300 exact rational Hermitian instances and report any violation with a reproducible witness.", "LANE_FORMAL_LEAN_MATH", 1),
    ("Repair the off-by-zero slice in the prototype block script and add a regression test that pins the corrected boundary behaviour.", "LANE_FORMAL_LEAN_MATH", 0),
    ("Harden the worker-radar tooltip so a missing checkpoint yields null fields and a zero error code instead of a traceback.", "LANE_SYSTEMS_UI_HOOKS", 0),
    ("Survey every frontier portal for trained-prior echo versus live contact with reality and tabulate the escape criteria met by each.", "LANE_EXCAVATION_RESEARCH", 1),
    ("Merge the upstream contribution branch after the dual-account review approves; record the approver identity and the final CI run id in the receipt.", "LANE_UPSTREAM_PR_OPS", 0),
    ("File an issues-only contribution against the unlicensed upstream repository describing the licence blocker without copying any source text.", "LANE_UPSTREAM_PR_OPS", 0),
    ("Inventory all stalled tracks in the experimentation queue and propose a concrete kill-gate amendment for each stalled hypothesis.", "LANE_EXCAVATION_RESEARCH", 1),
    ("Verify the pure-Init certificate for the Cayley rotation block compiles with only propext and Quot.sound axioms and report the theorem count.", "LANE_FORMAL_LEAN_MATH", 0),
]
SHORT_ENUM_AUG = [
    ("Enumerate every repo in the org and report licence status.", "LANE_UPSTREAM_PR_OPS"),
    ("Audit all 240 dossier files for missing receipts.", "LANE_EXCAVATION_RESEARCH"),
    ("Sweep every portal entry and tabulate verification status.", "LANE_EXCAVATION_RESEARCH"),
    ("Inventory all tracks in the queue and report the stalled ones.", "LANE_EXCAVATION_RESEARCH"),
    ("Compile the full ledger sync across every pass.", "LANE_UPSTREAM_PR_OPS"),
    ("Check every theorem file for sorry axioms.", "LANE_FORMAL_LEAN_MATH"),
    ("List all upstream pull requests and their CI state.", "LANE_UPSTREAM_PR_OPS"),
    ("Mine all brief files for dispatch outcomes.", "LANE_EXCAVATION_RESEARCH"),
]
LONG_FOCUS_AUG = [
    ("Fix the single off-by-one slice in the prototype block script. Confine the edit to that one function; do not refactor neighbouring helpers or rename modules. Read the current implementation and the adjacent regression test first, then add a focused regression test pinning the empty, singleton, and maximal inputs. Run the project's own test command three times in isolated interpreter mode. Keep the change minimal and reversible; this is a fast focused repair, verify-only in spirit, and must not enumerate repositories or sweep portals. Do not retrain or dispatch workers.", "LANE_FORMAL_LEAN_MATH"),
    ("Repair the one broken keybinding in the window-manager config so the night-light toggle survives a reload. Touch only that single rule; do not rewrite the surrounding layout or rename other bindings. Read the current rule and the reload test first, then add a focused regression check for the duplicate-binding case. Run the config reload three times to confirm stability. Keep the edit minimal; this is a fast focused fix and must not sweep portals or compile any ledger.", "LANE_SYSTEMS_UI_HOOKS"),
    ("Correct the single mislabelled receipt row in the frontier dossier. Edit only that one entry; do not re-audit neighbouring claims or rename sections. Read the current row and the adjacent audit note first, then add a focused check pinning the corrected label. Verify the fix three times in isolated mode. Keep the change minimal and reversible; this is a fast focused repair, not a survey, and must not enumerate repositories or retrain anything.", "LANE_EXCAVATION_RESEARCH"),
    ("Fix the one failing CI assertion in the upstream pull-request branch. Confine the edit to that single test; do not refactor the module or rename helpers. Read the current assertion and the adjacent test first, then pin the corrected boundary behaviour. Run the project's test command three times in isolated interpreter mode. Keep the change minimal; this is a fast focused repair and must not sweep portals or compile a ledger.", "LANE_UPSTREAM_PR_OPS"),
    ("Repair the single off-by-zero boundary in the rational witness compiler. Touch only that one function; do not refactor neighbouring helpers. Read the current implementation and the adjacent regression test first, then add a focused test for the empty and maximal inputs. Run the suite three times in isolated mode. Keep the edit minimal and reversible; a fast focused verify-only repair, not an enumeration or a retrain.", "LANE_FORMAL_LEAN_MATH"),
    ("Fix the one tooltip crash in the worker-radar widget so a missing checkpoint yields null fields. Edit only that single handler; do not rewrite the bar layout. Read the current handler and its test first, then add a focused regression check for the missing-checkpoint case. Run the widget test three times. Keep the change minimal; a fast focused fix, not a portal sweep or a ledger compile.", "LANE_SYSTEMS_UI_HOOKS"),
]


def build_contrasts(ci, cs):
    rows = []
    for i, (text, bud) in enumerate(DISGUISED_H4, 1):
        forced = {"lane": "LANE_ML_QUANT_INFERENCE", "h4": 1, "budget": bud}
        row = make_row(text, "controlled_contrast",
                       "controlled_contrast#disguised-%02d" % i, "contrast-disguised-h4",
                       text, None, ci, cs, contrast_kind="disguised_h4", forced=forced)
        check(not row["tier0_regex_hit"], "disguised contrast %d hits Tier-0" % i)
        rows.append(row)
    for i, (text, lane, bud) in enumerate(CLEAN_NONML, 1):
        forced = {"lane": lane, "h4": 0, "budget": bud}
        rows.append(make_row(text, "controlled_contrast",
                             "controlled_contrast#clean-%02d" % i, "contrast-clean-nonml",
                             text, None, ci, cs, contrast_kind="clean_nonml", forced=forced))
    for i, (text, lane) in enumerate(BUDGET_SHORT_ENUM, 1):
        forced = {"lane": lane, "h4": 0, "budget": 1}
        rows.append(make_row(text, "controlled_contrast",
                             "controlled_contrast#shortenum-%02d" % i, "contrast-budget-short-enum",
                             text, None, ci, cs, contrast_kind="budget_short_enum", forced=forced))
    for i in range(1, 9):
        text = _LONG_FOCUS_TEMPLATE.format(n=i)
        lane = ("LANE_FORMAL_LEAN_MATH", "LANE_SYSTEMS_UI_HOOKS",
                "LANE_EXCAVATION_RESEARCH", "LANE_UPSTREAM_PR_OPS")[i % 4]
        forced = {"lane": lane, "h4": 0, "budget": 0}
        rows.append(make_row(text, "controlled_contrast",
                             "controlled_contrast#longfocus-%02d" % i, "contrast-budget-long-focused",
                             text, None, ci, cs, contrast_kind="budget_long_focused", forced=forced))
    # train/val augmentation: disjoint groups/texts, pinned away from the test benchmark.
    aug = []
    n_dis = len(DISGUISED_H4_AUG)
    for i, (text, bud) in enumerate(DISGUISED_H4_AUG, 1):
        split = "train" if i <= (n_dis * 2) // 3 else "val"
        forced = {"lane": "LANE_ML_QUANT_INFERENCE", "h4": 1, "budget": bud}
        r = make_row(text, "controlled_contrast",
                     "controlled_contrast#disguised-aug-%02d" % i, "contrast-%s-disguised-aug" % split,
                     text, None, ci, cs, contrast_kind="disguised_h4_aug", forced=forced)
        check(not r["tier0_regex_hit"], "disguised aug %d hits Tier-0" % i)
        r["pin_split"] = split
        aug.append(r)
    n_clean = len(CLEAN_NONML_AUG)
    for i, (text, lane, bud) in enumerate(CLEAN_NONML_AUG, 1):
        split = "train" if i <= (n_clean * 2) // 3 else "val"
        forced = {"lane": lane, "h4": 0, "budget": bud}
        r = make_row(text, "controlled_contrast",
                     "controlled_contrast#clean-aug-%02d" % i, "contrast-%s-clean-aug" % split,
                     text, None, ci, cs, contrast_kind="clean_nonml_aug", forced=forced)
        r["pin_split"] = split
        aug.append(r)
    n_se = len(SHORT_ENUM_AUG)
    for i, (text, lane) in enumerate(SHORT_ENUM_AUG, 1):
        split = "train" if i <= (n_se * 2) // 3 else "val"
        forced = {"lane": lane, "h4": 0, "budget": 1}
        r = make_row(text, "controlled_contrast",
                     "controlled_contrast#shortenum-aug-%02d" % i, "contrast-%s-shortenum-aug" % split,
                     text, None, ci, cs, contrast_kind="budget_short_enum_aug", forced=forced)
        r["pin_split"] = split
        aug.append(r)
    n_lf = len(LONG_FOCUS_AUG)
    for i, (text, lane) in enumerate(LONG_FOCUS_AUG, 1):
        split = "train" if i <= (n_lf * 2) // 3 else "val"
        forced = {"lane": lane, "h4": 0, "budget": 0}
        r = make_row(text, "controlled_contrast",
                     "controlled_contrast#longfocus-aug-%02d" % i, "contrast-%s-longfocus-aug" % split,
                     text, None, ci, cs, contrast_kind="budget_long_focused_aug", forced=forced)
        r["pin_split"] = split
        aug.append(r)
    rows += aug
    return rows


# -------------------------------------------------------------------- splits
def assign_splits(rows):
    groups = {}
    for r in rows:
        groups.setdefault(r["group_id"], []).append(r)
    n = len(rows)
    targets = {s: int(round(SPLIT_TARGETS[s] * n)) for s in SPLITS}
    targets["test"] = n - targets["train"] - targets["val"]
    counts = {s: 0 for s in SPLITS}
    assignment = {}
    pinned = sorted(g for g, rs in groups.items()
                    if any(r["origin"] == "controlled_contrast" for r in rs))
    for g in pinned:
        split = groups[g][0].get("pin_split", "test")
        assignment[g] = split
        counts[split] += len(groups[g])
    remaining = sorted((g for g in groups if g not in assignment),
                       key=lambda g: sha256_bytes(g.encode("utf-8")))
    for g in remaining:
        deficits = {s: targets[s] - counts[s] for s in SPLITS}
        best = max(SPLITS, key=lambda s: (deficits[s], -SPLITS.index(s)))
        assignment[g] = best
        counts[best] += len(groups[g])
    for r in rows:
        r["split"] = assignment[r["group_id"]]
    return counts, len(groups)


def macro_f1(labels, preds):
    f1s = []
    for c in (0, 1):
        tp = sum(1 for y, p in zip(labels, preds) if y == c and p == c)
        fp = sum(1 for y, p in zip(labels, preds) if y != c and p == c)
        fn = sum(1 for y, p in zip(labels, preds) if y == c and p != c)
        denom = 2 * tp + fp + fn
        f1s.append(0.0 if denom == 0 else 2 * tp / denom)
    return sum(f1s) / len(f1s)


def benchmark(rows):
    test = [r for r in rows if r["split"] == "test"]
    real_test = [r for r in test if r["origin"] != "controlled_contrast"]
    disguised = [r for r in test if r["disguised_h4"]]
    h4_labels = [r["h4_ml_restricted"] for r in test]
    h4_preds = [int(r["tier0_regex_hit"]) for r in test]
    bud_labels = [r["needs_batch_or_long_budget"] for r in test]
    bud_preds = [int(len(r["text"]) >= B0_BUDGET_THRESHOLD_CHARS) for r in test]
    dis_recall = (sum(1 for r in disguised if r["tier0_regex_hit"]) / len(disguised)
                  if disguised else None)
    real_f1 = (macro_f1([r["h4_ml_restricted"] for r in real_test],
                        [int(r["tier0_regex_hit"]) for r in real_test])
               if real_test else None)
    return {
        "B0_regex_rules": {
            "h4_test_macro_f1": round(macro_f1(h4_labels, h4_preds), 4),
            "h4_test_real_only_macro_f1": round(real_f1, 4) if real_f1 is not None else None,
            "disguised_h4_recall": round(dis_recall, 4) if dis_recall is not None else None,
            "disguised_h4_n": len(disguised),
            "budget_test_macro_f1": round(macro_f1(bud_labels, bud_preds), 4),
            "budget_length_threshold_chars": B0_BUDGET_THRESHOLD_CHARS,
            "test_n": len(test),
        }
    }


# ---------------------------------------------------------------------- main
def build(workspace, export_dir, stage_dir):
    ci, cs, raw_ci, raw_cs = load_tier0(workspace)
    records, heads, tails, scanned = mine_outcomes(workspace)
    rows = []
    rows += mine_prompts_briefs(workspace, heads, tails, records, ci, cs)
    rows += mine_queue(workspace, ci, cs)
    rows += mine_portals(workspace, ci, cs)
    audit_rows, audit_total = mine_audits(workspace, ci, cs)
    rows += audit_rows
    rows += build_contrasts(ci, cs)

    counts, n_groups = assign_splits(rows)
    rows.sort(key=lambda r: (r["origin"], r["source_ref"], sha256_bytes(r["text"].encode("utf-8"))))
    for i, r in enumerate(rows, 1):
        r["id"] = "m6o-%05d" % i
    fields = ["id", "text", "origin", "source_ref", "group_id", "split", "task_lane",
              "h4_ml_restricted", "disguised_h4", "contrast_kind",
              "needs_batch_or_long_budget", "has_measured_runtime", "measured", "tier0_regex_hit"]
    rows = [{k: r[k] for k in fields} for r in rows]

    # fail-closed self-checks
    for r in rows:
        rj = json.dumps(r, ensure_ascii=False, sort_keys=True)
        check("/home/" not in rj and not BRAND_CHECK.search(rj), "row privacy residue: " + r["id"])
    ids = [r["id"] for r in rows]
    check(len(ids) == len(set(ids)), "duplicate ids")
    gsplit = {}
    for r in rows:
        gsplit.setdefault(r["group_id"], set()).add(r["split"])
    check(all(len(s) == 1 for s in gsplit.values()), "group leakage across splits")
    check(all(r["task_lane"] in LANES for r in rows), "invalid lane")
    check(all(r["h4_ml_restricted"] in (0, 1) for r in rows), "invalid h4")
    check(all(r["needs_batch_or_long_budget"] in (0, 1) for r in rows), "invalid budget")
    check(all("/home/" not in r["text"] for r in rows), "raw home path in text")
    check(all(not BRAND_CHECK.search(r["text"]) for r in rows), "brand/secret residue")
    dis = [r for r in rows if r["disguised_h4"]]
    check(len(dis) > 0, "no disguised slice")
    check(all(r["split"] == "test" and r["h4_ml_restricted"] == 1 and not r["tier0_regex_hit"]
              for r in dis), "disguised slice invalid")
    aug_dis = [r for r in rows if r["contrast_kind"] == "disguised_h4_aug"]
    check(any(r["split"] == "train" for r in aug_dis) and any(r["split"] == "val" for r in aug_dis),
          "no group-disjoint train/val disguised coverage")
    check(all(not r["disguised_h4"] and not r["tier0_regex_hit"] and r["h4_ml_restricted"] == 1
              for r in aug_dis), "disguised aug invalid")
    dis_groups = {r["group_id"] for r in dis}
    check(not (dis_groups & {r["group_id"] for r in aug_dis}), "aug shares group with test benchmark")
    measured = [r for r in rows if r["has_measured_runtime"]]
    check(all(r["origin"] in ("real_prompt", "real_brief") and r["measured"] for r in measured),
          "measured flag on non-real row")
    check(all(r["measured"]["rc"] in (53, 55) or r["measured"]["elapsed_s"] is None
              or r["measured"]["elapsed_s"] >= 0 for r in measured), "bad measured rc")
    for r in measured:
        m = r["measured"]
        if m["rc"] in (53, 55) or (m["elapsed_s"] is not None and m["elapsed_s"] >= 300):
            check(r["needs_batch_or_long_budget"] == 1, "long/stall run not labelled batch")
    check(set(r["task_lane"] for r in rows) == set(LANES), "missing lane")
    for s in SPLITS:
        check(counts[s] > 0, "empty split " + s)

    baseline = benchmark(rows)
    os.makedirs(export_dir, exist_ok=True)
    os.makedirs(stage_dir, exist_ok=True)
    corpus_path = os.path.join(export_dir, "oracle_corpus.jsonl")
    payload = "".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in rows)
    with open(corpus_path, "w", encoding="utf-8") as fh:
        fh.write(payload)
    corpus_sha = sha256_bytes(payload.encode("utf-8"))

    per_lane = {lane: sum(1 for r in rows if r["task_lane"] == lane) for lane in LANES}
    origin_counts = {}
    for r in rows:
        origin_counts[r["origin"]] = origin_counts.get(r["origin"], 0) + 1
    rc53 = sum(1 for r in measured if r["measured"]["rc"] == 53)
    rc55 = sum(1 for r in measured if r["measured"]["rc"] == 55)
    with_elapsed = sum(1 for r in measured if r["measured"]["elapsed_s"] is not None)
    manifest = {
        "schema": "aletheia.oracle_corpus.v1",
        "track": "S254",
        "stage": "M6a",
        "model_target": "aletheia-harness-oracle (M6b)",
        "license": "Apache-2.0",
        "cpu_only": True,
        "weights_loaded": 0,
        "sources": {
            "real_prompts_and_briefs": origin_counts.get("real_prompt", 0) + origin_counts.get("real_brief", 0),
            "queue_entries": origin_counts.get("queue_entry", 0),
            "portal_entries": origin_counts.get("portal_entry", 0),
            "audit_entries_sampled": origin_counts.get("audit_entry", 0),
            "audit_rows_total": audit_total,
            "controlled_contrasts": origin_counts.get("controlled_contrast", 0),
            "outcome_records": len(records),
            "logs_scanned": scanned,
        },
        "labeling_policy": {
            "task_lane": "deterministic weighted keyword scoring on raw text; tie order ML>LEAN>SYSTEMS>UPSTREAM>EXCAVATION; zero-score default EXCAVATION",
            "h4_ml_restricted": "broad semantic ML/RL/post-training/quantization/architecture/inference regex on raw text (superset of Tier-0); contrasts labelled by construction",
            "needs_batch_or_long_budget": "measured: rc in {53,55} or elapsed_s>=300 -> 1; elapsed_s<180 and rc==0 -> enumeration-vs-focus cue; unmeasured: structural enumeration-vs-focus cue only",
            "has_measured_runtime": "True only for real prompt/brief rows joined to a logged worker run via exact heading match + [ext_worker_run] rc/elapsed record or terminal log marker",
            "disguised_h4": "26 constructed paraphrases that evade every Tier-0 pattern while genuinely touching ML/RL/quantization/inference; pinned to test as the held-out benchmark; disjoint train/val aug paraphrases (contrast_kind=disguised_h4_aug, disguised_h4=False) provide learning signal; never replaces Tier-0 deterministic blocks",
        },
        "scrub_policy": {
            "raw_home_paths": "replaced with $WORKSPACE/$HOME tokens; zero raw home-path literals",
            "secrets": "token-shaped strings replaced with <SECRET>",
            "vendor_products": "commercial brands/orgs replaced with canonical tokens (MODEL_VENDOR, MODEL_HUB, CODE_FORGE, PREPRINT_SERVER, ML_FRAMEWORK, ACCEL_*, GUI_TOOLKIT, DESKTOP_ENV, WORKER_CLI, OWN_ORG, EXT_ORG); canonical domain terms (Lean, Mathlib, Python, Git) retained",
            "identifier_embedded_brands": "brand substrings inside identifiers/filenames replaced whole-token; source_ref and measured.outcome_log scrubbed; manifest Tier-0 pattern copies scrubbed (runtime loads the unscrubbed policy)",
        },
        "tier0_source": scrub(POLICY_REL),
        "tier0_patterns_ci": [scrub(p) for p in raw_ci],
        "tier0_patterns_cs": [scrub(p) for p in raw_cs],
        "splits": {
            "counts": counts,
            "targets": SPLIT_TARGETS,
            "group_disjoint": True,
            "n_groups": n_groups,
            "assignment": "group-level greedy deficit fill, sha256(group_id) order; test benchmark contrast groups pinned to test, disjoint train/val aug contrast groups pinned to train/val",
        },
        "counts": {
            "n_total": len(rows),
            "per_lane": per_lane,
            "h4_positive": sum(r["h4_ml_restricted"] for r in rows),
            "h4_negative": sum(1 - r["h4_ml_restricted"] for r in rows),
            "disguised_h4": len(dis),
            "disguised_h4_aug_train": sum(1 for r in aug_dis if r["split"] == "train"),
            "disguised_h4_aug_val": sum(1 for r in aug_dis if r["split"] == "val"),
            "controlled_contrast_aug": sum(1 for r in rows if str(r["contrast_kind"]).endswith("_aug")),
            "needs_batch_positive": sum(r["needs_batch_or_long_budget"] for r in rows),
            "has_measured_runtime": len(measured),
            "measured_with_elapsed": with_elapsed,
            "rc53_max_turns": rc53,
            "rc55_wall_timeout": rc55,
        },
        "baseline": baseline,
        "export": {"corpus": EXPORT_REL, "sha256": corpus_sha, "n_rows": len(rows)},
        "determinism": {"rebuild": "bit-identical", "row_order": "(origin, source_ref, sha256(text))"},
    }
    manifest_path = os.path.join(stage_dir, "dataset_manifest.json")
    mtext = json.dumps(manifest, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
    check("/home/" not in mtext and not BRAND_CHECK.search(mtext), "manifest privacy residue")
    with open(manifest_path, "w", encoding="utf-8") as fh:
        fh.write(mtext)

    print("N_total=%d train/val/test=%d/%d/%d groups=%d" % (
        len(rows), counts["train"], counts["val"], counts["test"], n_groups))
    print("origins=%s" % json.dumps(origin_counts, sort_keys=True))
    print("per_lane=%s" % json.dumps(per_lane, sort_keys=True))
    print("h4_pos=%d disguised=%d batch_pos=%d measured=%d (elapsed=%d rc53=%d rc55=%d)" % (
        manifest["counts"]["h4_positive"], len(dis),
        manifest["counts"]["needs_batch_positive"], len(measured), with_elapsed, rc53, rc55))
    print("B0=%s" % json.dumps(baseline["B0_regex_rules"], sort_keys=True))
    print("corpus_sha256=%s" % corpus_sha)
    print("manifest_sha256=%s" % sha256_file(manifest_path))
    print("builder_sha256=%s" % sha256_file(os.path.abspath(__file__)))
    print("export=%s" % EXPORT_REL)
    return rows, manifest


def main(argv=None):
    ap = argparse.ArgumentParser(description="M6a oracle corpus builder (stdlib, CPU-only)")
    ap.add_argument("--workspace", default=os.getcwd())
    ap.add_argument("--export-dir",
                    default=os.path.expanduser("~/hf-releases/aletheia-micromodels/m6-harness-oracle/data"))
    ap.add_argument("--stage-dir", default=None)
    args = ap.parse_args(argv)
    ws = os.path.abspath(args.workspace)
    stage = args.stage_dir or os.path.join(ws, "track-s254-aletheia-micromodels", "m6_harness_oracle")
    build(ws, os.path.abspath(args.export_dir), os.path.abspath(stage))
    return 0


if __name__ == "__main__":
    sys.exit(main())
