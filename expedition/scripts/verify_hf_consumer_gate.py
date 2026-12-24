#!/usr/bin/env python3
"""Fail-closed HF consumer gate: 10 release rules (R1..R10) + LPI-225 3-tier policy.

Implements the W18 HF Consumer-Value Release Gate Spec (see
``scratch/lpi206_ml_campaign/REPORT_W18_HF_CONSUMER_ROADMAP.md`` section 4)
for flagship drop-in uploads, plus the 3-tier LPI-225 Hugging Face policy:

  * ``flagship`` (default): must pass ALL R1..R10 consumer drop-in checks.
  * ``research-iteration``: requires YAML tag ``research-iteration`` plus a
    factual non-flagship note in the card; exempt from the flagship drop-in-only
    checks (R3, R4, R6, R7) while still enforcing R1 (no false bpw/format
    label), R2, R5, R8, R9, R10 and card hygiene.
  * ``archived-research``: requires YAML tag ``archived-research`` plus an
    archived banner in the card; MUST NOT appear in any HF collection —
    fails closed if ``collections`` is non-empty. R1..R10 are exempt (the
    archive is not a release candidate); hygiene still applies.

Fail-closed semantics: any missing, unparsable or unreadable field is a FAIL,
never a skip. Exit status is 0 only when every staged repo passed.

Record schema (one JSON object per staged repo, pure stdlib):

  repo                Hub repo id, e.g. "owner/name"
  title               card title / first line
  card                full card markdown text
  tags                list of YAML tags (strings)
  collections         list of HF collections the repo appears in
  tier                optional explicit tier; otherwise inferred from tags
  params              declared parameter count (number)
  header_params       parameter count from the safetensors/GGUF header
  files               [{"name", "size_bytes", "dtype"}] weight manifest
  siblings            live Hub sibling API snapshot:
                      {"files": [{"rfilename", "size", "dtype"}],
                       "library_name", "license", "base_model"}
  claims              claimed metadata:
                      bpw, consumer_tiers_gb, peak_memory_gb, peak_hardware,
                      peak_batch, peak_context, peak_runtime_version,
                      peak_components, drop_in, stock_command, custom_loader,
                      loader_expands_bf16, runtime, runtime_stock,
                      runtime_support_url, comparisons, quality_claims,
                      library_name, license, base_model

CLI
---
  --stage-dir DIR     load every *.json file under DIR (sorted by name)
  --audit-json PATH   load a JSON list of records, or {"repos": [...]}
  --expect N          require exactly N records (fail-closed otherwise)
  --self-test         run the built-in rule/tier self-test and exit

Contains zero bare ``assert`` statements (explicit checks and exit codes only).

Examples
--------
  python3 -I -B scripts/verify_hf_consumer_gate.py --stage-dir staging --expect 3
  python3 -I -B scripts/verify_hf_consumer_gate.py --audit-json audit.json
  python3 -I -B scripts/verify_hf_consumer_gate.py --self-test
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

TIERS = ("flagship", "research-iteration", "archived-research")

# Rules enforced per tier (HYG = card/tag hygiene, fail-closed).
FLAGSHIP_RULES = ("R1", "R2", "R3", "R4", "R5", "R6", "R7", "R8", "R9", "R10", "HYG")
RESEARCH_RULES = ("R1", "R2", "R5", "R8", "R9", "R10", "HYG")

BPW_RE = re.compile(r"(\d+(?:\.\d+)?)\s*bpw", re.IGNORECASE)
F16_EVAL_RE = re.compile(r"f16-eval|unquantized", re.IGNORECASE)
RESEARCH_ONLY_RE = re.compile(r"^\[RESEARCH-ONLY\]")
CUSTOM_RUNTIME_RE = re.compile(r"CUSTOM RUNTIME")
MIN_HW_RE = re.compile(r"minimum hardware|requires?\b[^.\n]{0,60}\bGPU\b", re.IGNORECASE)
BAD_LOADER_RE = re.compile(r"moissanite|\.slqw|cathedral\.py|local patch", re.IGNORECASE)
MEM_CLAIM_RE = re.compile(r"\b(vram|peak|inference memory|runtime memory)\b", re.IGNORECASE)
DOWNLOAD_RE = re.compile(r"download", re.IGNORECASE)
VRAM_RE = re.compile(r"vram|memory", re.IGNORECASE)
NON_FLAGSHIP_NOTE_RE = re.compile(
    r"not (a |an )?(drop-in|flagship|consumer)|non[- ]flagship|research[- ]only"
    r"|not intended for (consumer|production|drop-in)",
    re.IGNORECASE,
)
ARCHIVED_BANNER_RE = re.compile(r"archived", re.IGNORECASE)
SHA256_RE = re.compile(r"^[0-9a-fA-F]{64}$")
PPL_RE = re.compile(r"ppl|perplexity", re.IGNORECASE)

HYGIENE_PATTERNS = (
    re.compile(r"\b(LPI|SOP|CS|EXP-Q|KG|AUDIT)-\d+"),
    re.compile(r"\bW1[0-9]-[A-Z]"),
    re.compile(r"/home/"),
)

BF16_PLUS_DTYPES = {"F16", "BF16", "F32", "F64"}


class RecordError(Exception):
    """Raised when a staged record is unreadable or malformed (fail-closed)."""


def _num(value):
    """Return value as float, or None when missing/unparseable."""
    if isinstance(value, bool):
        return None
    if isinstance(value, (int, float)):
        return float(value)
    return None


def _nonempty_str(value) -> bool:
    return isinstance(value, str) and bool(value.strip())


def _first_line(record: dict) -> str:
    title = record.get("title")
    if _nonempty_str(title):
        return title
    card = record.get("card")
    if _nonempty_str(card):
        return card.splitlines()[0] if card.splitlines() else ""
    return ""


def _weight_bytes(files) -> float:
    total = 0.0
    for f in files:
        size = _num(f.get("size_bytes"))
        if size is None:
            raise RecordError("file entry missing numeric size_bytes")
        total += size
    return total


# ---------------------------------------------------------------------------
# Individual rules. Each returns (ok: bool, message: str). Fail-closed: any
# missing/unparseable required field yields ok=False, never a skip.
# ---------------------------------------------------------------------------


def rule_r1(record: dict) -> tuple[bool, str]:
    """Effective-bpw truth: bpw_eff = 8 * weight bytes / params within 5% of claim."""
    claims = record.get("claims") or {}
    claimed = _num(claims.get("bpw"))
    if claimed is None:
        return True, "no bpw claim to verify"
    params = _num(record.get("params"))
    if params is None or params <= 0:
        return False, "R1: bpw claimed but params missing/unparseable"
    files = record.get("files")
    if not isinstance(files, list) or not files:
        return False, "R1: bpw claimed but weight file manifest missing"
    try:
        total = _weight_bytes(files)
    except RecordError as exc:
        return False, f"R1: {exc}"
    if total <= 0:
        return False, "R1: weight bytes total is not positive"
    bpw_eff = 8.0 * total / params
    ratio = bpw_eff / claimed
    if not (0.95 <= ratio <= 1.05):
        return False, f"R1: bpw_eff={bpw_eff:.2f} vs claimed {claimed} (ratio {ratio:.3f})"
    return True, f"R1: bpw_eff={bpw_eff:.2f} matches claimed {claimed}"


def rule_r2(record: dict) -> tuple[bool, str]:
    """No sub-16-bit label on >=16-bit storage."""
    files = record.get("files")
    if not isinstance(files, list) or not files:
        return False, "R2: weight file manifest missing"
    total = 0.0
    wide = 0.0
    for f in files:
        size = _num(f.get("size_bytes"))
        dtype = f.get("dtype")
        if size is None or not isinstance(dtype, str):
            return False, "R2: file entry missing size_bytes/dtype"
        total += size
        if dtype.upper() in BF16_PLUS_DTYPES:
            wide += size
    if total <= 0:
        return False, "R2: weight bytes total is not positive"
    text = f"{record.get('repo', '')}\n{record.get('card', '')}"
    if wide / total >= 0.5:
        for m in BPW_RE.finditer(text):
            if float(m.group(1)) < 16:
                return False, f"R2: sub-16-bit label '{m.group(0)}' on >=16-bit storage"
        if not F16_EVAL_RE.search(text):
            return False, "R2: >=16-bit storage without F16-eval/unquantized label"
    return True, "R2: no sub-16-bit label on wide storage"


def rule_r3(record: dict) -> tuple[bool, str]:
    """Runtime memory measured and separate from download size."""
    claims = record.get("claims") or {}
    card = record.get("card") or ""
    tiers = claims.get("consumer_tiers_gb") or []
    applicable = (
        bool(MEM_CLAIM_RE.search(card)) or bool(tiers) or bool(claims.get("drop_in"))
    )
    if not applicable:
        return True, "R3: no runtime-memory claim (n/a)"
    peak = _num(claims.get("peak_memory_gb"))
    if peak is None:
        return False, "R3: runtime-memory claim without measured peak_memory_gb"
    for field in ("peak_hardware", "peak_batch", "peak_context", "peak_runtime_version"):
        if not _nonempty_str(claims.get(field)):
            return False, f"R3: peak measurement missing {field}"
    components = claims.get("peak_components")
    if not isinstance(components, dict) or not components:
        return False, "R3: peak measurement missing components breakdown"
    for sentence in re.split(r"[.!?\n]+", card):
        if DOWNLOAD_RE.search(sentence) and VRAM_RE.search(sentence):
            return False, f"R3: sentence equates download with VRAM/memory: {sentence.strip()!r}"
    return True, f"R3: peak {peak} GB measured with full details, separate from download"


def rule_r4(record: dict) -> tuple[bool, str]:
    """Consumer-tier claim requires a measured fit: peak <= 0.90 * tier."""
    claims = record.get("claims") or {}
    tiers = claims.get("consumer_tiers_gb") or []
    if not tiers:
        return True, "R4: no consumer-tier claim (n/a)"
    peak = _num(claims.get("peak_memory_gb"))
    if peak is None:
        return False, "R4: consumer-tier claim without measured peak_memory_gb"
    if not isinstance(tiers, list):
        return False, "R4: consumer_tiers_gb is not a list"
    for tier in tiers:
        t = _num(tier)
        if t is None or t <= 0:
            return False, f"R4: unparseable tier claim {tier!r}"
        if peak > 0.90 * t:
            return False, f"R4: peak {peak} GB exceeds 0.90x of {t} GB tier"
    return True, "R4: all consumer-tier claims fit within 0.90x measured peak"


def rule_r5(record: dict) -> tuple[bool, str]:
    """Research-only tag outside the consumer envelope."""
    claims = record.get("claims") or {}
    peak = _num(claims.get("peak_memory_gb"))
    outside = (peak is not None and peak > 24) or bool(claims.get("loader_expands_bf16"))
    if not outside:
        return True, "R5: inside the consumer envelope (n/a)"
    first = _first_line(record)
    if not RESEARCH_ONLY_RE.match(first):
        return False, "R5: outside consumer envelope but title lacks [RESEARCH-ONLY] prefix"
    card = record.get("card") or ""
    if not (_nonempty_str(claims.get("peak_hardware")) or MIN_HW_RE.search(card)):
        return False, "R5: [RESEARCH-ONLY] title without stated minimum hardware"
    return True, "R5: [RESEARCH-ONLY] title with minimum hardware stated"


def rule_r6(record: dict) -> tuple[bool, str]:
    """Zero-custom-loader recipe for DROP_IN claims."""
    claims = record.get("claims") or {}
    if not claims.get("drop_in"):
        return True, "R6: no drop-in claim (n/a)"
    if not _nonempty_str(claims.get("stock_command")):
        return False, "R6: drop-in claim without a copy-paste stock-only command"
    card = record.get("card") or ""
    if BAD_LOADER_RE.search(card):
        return False, "R6: drop-in claim references a custom loader/patch"
    return True, "R6: drop-in claim backed by a stock-only command"


def rule_r7(record: dict) -> tuple[bool, str]:
    """Upstream runtime support evidence or CUSTOM RUNTIME first line."""
    claims = record.get("claims") or {}
    if claims.get("runtime_stock"):
        return True, "R7: stock runtime architecture support"
    if _nonempty_str(claims.get("runtime_support_url")):
        return True, "R7: upstream runtime support link present"
    if CUSTOM_RUNTIME_RE.search(_first_line(record)):
        return True, "R7: first line declares CUSTOM RUNTIME"
    return False, "R7: custom architecture without upstream link or CUSTOM RUNTIME label"


def rule_r8(record: dict) -> tuple[bool, str]:
    """Matched-byte baseline with hash for every comparative claim."""
    claims = record.get("claims") or {}
    comparisons = claims.get("comparisons") or []
    if not isinstance(comparisons, list):
        return False, "R8: comparisons is not a list"
    for c in comparisons:
        if not isinstance(c, dict):
            return False, "R8: comparison entry is not an object"
        if not _nonempty_str(c.get("baseline_repo")):
            return False, "R8: comparison missing baseline_repo"
        nbytes = _num(c.get("baseline_bytes"))
        if nbytes is None or nbytes <= 0:
            return False, "R8: comparison missing numeric baseline_bytes"
        if not isinstance(c.get("baseline_sha256"), str) or not SHA256_RE.match(c["baseline_sha256"]):
            return False, "R8: comparison missing valid baseline_sha256"
    return True, "R8: all comparisons carry baseline repo, bytes and SHA-256"


def rule_r9(record: dict) -> tuple[bool, str]:
    """Falsifiable quality protocol for every quality claim."""
    claims = record.get("claims") or {}
    quality = claims.get("quality_claims") or []
    if not isinstance(quality, list):
        return False, "R9: quality_claims is not a list"
    for q in quality:
        if not isinstance(q, dict):
            return False, "R9: quality claim entry is not an object"
        for field in ("metric", "dataset", "ci"):
            if not _nonempty_str(q.get(field)):
                return False, f"R9: quality claim missing {field}"
        n = q.get("n")
        if isinstance(n, bool) or not isinstance(n, int) or n <= 0:
            return False, "R9: quality claim missing positive integer n"
        seed = q.get("seed")
        if isinstance(seed, bool) or not isinstance(seed, int):
            return False, "R9: quality claim missing integer seed"
        if PPL_RE.search(q["metric"]) and _num(q.get("kl_ratio")) is not None:
            if (_num(q.get("kl_ratio")) or 0.0) > 0:
                return False, "R9: PPL-only claim at positive KL is banned"
    return True, "R9: all quality claims carry metric, dataset, n, seed and CI"


def rule_r10(record: dict) -> tuple[bool, str]:
    """Manifest/claim consistency with the live sibling API snapshot."""
    claims = record.get("claims") or {}
    siblings = record.get("siblings")
    if not isinstance(siblings, dict):
        return False, "R10: live sibling API snapshot missing"
    files = record.get("files")
    sib_files = siblings.get("files")
    if not isinstance(files, list) or not isinstance(sib_files, list):
        return False, "R10: file manifest or sibling file list missing"
    card_map = {}
    for f in files:
        if not _nonempty_str(f.get("name")):
            return False, "R10: card file entry missing name"
        size = _num(f.get("size_bytes"))
        if size is None:
            return False, "R10: card file entry missing size_bytes"
        card_map[f["name"]] = (size, f.get("dtype"))
    sib_map = {}
    for f in sib_files:
        if not _nonempty_str(f.get("rfilename")):
            return False, "R10: sibling file entry missing rfilename"
        size = _num(f.get("size"))
        if size is None:
            return False, "R10: sibling file entry missing size"
        sib_map[f["rfilename"]] = (size, f.get("dtype"))
    if set(card_map) != set(sib_map):
        return False, "R10: card file list does not match live siblings"
    for name in sorted(card_map):
        csize, cdtype = card_map[name]
        ssize, sdtype = sib_map[name]
        if csize != ssize:
            return False, f"R10: size mismatch for {name}: card {csize} vs live {ssize}"
        if cdtype and sdtype and str(cdtype).upper() != str(sdtype).upper():
            return False, f"R10: dtype mismatch for {name}: card {cdtype} vs live {sdtype}"
    header_params = _num(record.get("header_params"))
    params = _num(record.get("params"))
    if header_params is not None:
        if params is None or params != header_params:
            return False, "R10: declared params do not match safetensors/GGUF header"
    for field in ("library_name", "license", "base_model"):
        claimed = claims.get(field)
        if claimed is None:
            continue
        if not _nonempty_str(claimed) or claimed != siblings.get(field):
            return False, f"R10: declared {field} does not match upstream"
    return True, "R10: manifest, sizes, dtypes, params and claims match upstream"


def check_hygiene(record: dict) -> tuple[bool, str]:
    """Card/tag hygiene: no internal IDs, wave IDs or local absolute paths."""
    parts = [record.get("repo") or "", record.get("title") or "", record.get("card") or ""]
    tags = record.get("tags") or []
    if isinstance(tags, list):
        parts.extend(str(t) for t in tags)
    text = "\n".join(parts)
    for rx in HYGIENE_PATTERNS:
        m = rx.search(text)
        if m:
            return False, f"HYG: hygiene pattern hit {m.group(0)!r}"
    return True, "HYG: card/tag hygiene clean"


RULES = {
    "R1": rule_r1,
    "R2": rule_r2,
    "R3": rule_r3,
    "R4": rule_r4,
    "R5": rule_r5,
    "R6": rule_r6,
    "R7": rule_r7,
    "R8": rule_r8,
    "R9": rule_r9,
    "R10": rule_r10,
    "HYG": check_hygiene,
}


def resolve_tier(record: dict) -> str:
    explicit = record.get("tier")
    if explicit in TIERS:
        return explicit
    tags = record.get("tags") or []
    if isinstance(tags, list):
        if "archived-research" in tags:
            return "archived-research"
        if "research-iteration" in tags:
            return "research-iteration"
    return "flagship"


def evaluate(record: dict) -> tuple[str, dict[str, tuple[bool, str]]]:
    """Evaluate one record. Returns (tier, {check: (ok, message)})."""
    tier = resolve_tier(record)
    results: dict[str, tuple[bool, str]] = {}
    tags = record.get("tags") or []
    tag_list = tags if isinstance(tags, list) else []

    if tier == "archived-research":
        ok_tag = "archived-research" in tag_list
        results["ARCH-TAG"] = (ok_tag, "archived-research YAML tag present" if ok_tag
                               else "archived-research tier requires the YAML tag")
        card = record.get("card") or ""
        ok_banner = bool(ARCHIVED_BANNER_RE.search(card[:500]))
        results["ARCH-BANNER"] = (ok_banner, "archived banner present" if ok_banner
                                  else "archived-research tier requires an archived banner")
        collections = record.get("collections")
        ok_coll = isinstance(collections, list) and len(collections) == 0
        results["ARCH-COLLECTIONS"] = (ok_coll, "not in any HF collection" if ok_coll
                                       else "archived-research MUST NOT appear in any HF collection")
        results["HYG"] = check_hygiene(record)
        return tier, results

    if tier == "research-iteration":
        ok_tag = "research-iteration" in tag_list
        results["TIER-TAG"] = (ok_tag, "research-iteration YAML tag present" if ok_tag
                               else "research-iteration tier requires the YAML tag")
        card = record.get("card") or ""
        ok_note = bool(NON_FLAGSHIP_NOTE_RE.search(card))
        results["TIER-NOTE"] = (ok_note, "factual non-flagship note present" if ok_note
                                else "research-iteration tier requires a factual non-flagship note")
        rule_names = RESEARCH_RULES
    else:
        rule_names = FLAGSHIP_RULES

    for name in rule_names:
        results[name] = RULES[name](record)
    return tier, results


# ---------------------------------------------------------------------------
# Loading
# ---------------------------------------------------------------------------


def load_records(args) -> list[dict]:
    records: list[dict] = []
    if args.stage_dir:
        stage = Path(args.stage_dir)
        if not stage.is_dir():
            raise RecordError(f"stage dir not found: {stage}")
        for path in sorted(stage.glob("*.json")):
            records.append(_load_json(path))
    if args.audit_json:
        path = Path(args.audit_json)
        if not path.is_file():
            raise RecordError(f"audit json not found: {path}")
        data = _load_json(path)
        if isinstance(data, dict):
            data = data.get("repos")
        if not isinstance(data, list):
            raise RecordError("audit json must be a list or {\"repos\": [...]}")
        records.extend(data)
    for rec in records:
        if not isinstance(rec, dict) or not _nonempty_str(rec.get("repo")):
            raise RecordError("every record must be an object with a repo id")
    return records


def _load_json(path: Path):
    try:
        with open(path, "r", encoding="utf-8") as fh:
            return json.load(fh)
    except (OSError, ValueError) as exc:
        raise RecordError(f"cannot load {path}: {exc}") from exc


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------


def _clean_record() -> dict:
    """A flagship record that passes every R1..R10 + hygiene check."""
    return {
        "repo": "ahrazzle/Blueprint-1-Glimmer-Q4-24GB",
        "title": "Blueprint-1 Glimmer Q4 (24 GB tier)",
        "card": (
            "Blueprint-1 Glimmer Q4 drop-in GGUF. Peak inference memory 18.7 GB "
            "measured on RTX 4090 at batch 1, context 4096, llama.cpp v0.3.0; "
            "components: weights 15.2 GB, KV 2.1 GB, activations 1.4 GB. "
            "Run: llama-cli -m model.gguf -p 'Hello'."
        ),
        "tags": ["gguf"],
        "collections": [],
        "params": 30000000000,
        "header_params": 30000000000,
        "files": [{"name": "model.gguf", "size_bytes": 16875000000, "dtype": "Q4_K_M"}],
        "siblings": {
            "files": [{"rfilename": "model.gguf", "size": 16875000000, "dtype": "Q4_K_M"}],
            "library_name": "gguf",
            "license": "apache-2.0",
            "base_model": "mlabs/Muse-Glimmer-1.5-30B",
        },
        "claims": {
            "bpw": 4.5,
            "consumer_tiers_gb": [24],
            "peak_memory_gb": 18.7,
            "peak_hardware": "RTX 4090",
            "peak_batch": "1",
            "peak_context": "4096",
            "peak_runtime_version": "llama.cpp v0.3.0",
            "peak_components": {"weights": "15.2 GB", "kv": "2.1 GB", "activations": "1.4 GB"},
            "drop_in": True,
            "stock_command": "llama-cli -m model.gguf -p 'Hello'",
            "custom_loader": False,
            "loader_expands_bf16": False,
            "runtime": "llama.cpp",
            "runtime_stock": True,
            "runtime_support_url": "https://github.com/ggml-org/llama.cpp/pull/12345",
            "comparisons": [{
                "claim": "beats Q4_K_M baseline",
                "baseline_repo": "mlabs/baseline-q4",
                "baseline_bytes": 16875000000,
                "baseline_sha256": "a" * 64,
            }],
            "quality_claims": [{
                "claim": "lower KL ratio",
                "metric": "KL ratio",
                "dataset": "mmlu",
                "n": 100,
                "seed": 7,
                "ci": "95% paired-bootstrap CI [0.70, 0.79]",
            }],
            "library_name": "gguf",
            "license": "apache-2.0",
            "base_model": "mlabs/Muse-Glimmer-1.5-30B",
        },
    }


def _gemma_record() -> dict:
    """Regression: Gemma-3-27B F16 file labeled 4.5bpw GGUF (52.74 GB)."""
    return {
        "repo": "mlabs/Gemma-3-27B-it-4.5bpw-GGUF-mlabs",
        "title": "Gemma-3 27B 4.5bpw GGUF",
        "card": "Gemma-3 27B quantized to 4.5 bpw GGUF. Download 52.74 GB.",
        "tags": ["gguf"],
        "collections": [],
        "params": 27000000000,
        "header_params": 27000000000,
        "files": [{"name": "gemma-3-27b-f16.gguf", "size_bytes": 52741000000, "dtype": "F16"}],
        "siblings": {
            "files": [{"rfilename": "gemma-3-27b-f16.gguf", "size": 52741000000, "dtype": "F16"}],
            "library_name": "gguf",
            "license": "gemma",
            "base_model": "google/gemma-3-27b-it",
        },
        "claims": {
            "bpw": 4.5,
            "drop_in": False,
            "custom_loader": False,
            "loader_expands_bf16": False,
            "runtime": "llama.cpp",
            "runtime_stock": True,
            "comparisons": [],
            "quality_claims": [],
            "library_name": "gguf",
            "license": "apache-2.0",
            "base_model": "google/gemma-3-27b-it",
        },
    }


def _glimmer_record() -> dict:
    """Regression: Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw custom BF16 loader."""
    return {
        "repo": "mlabs/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs",
        "title": "Muse Glimmer 1.5 30B Dyadic G64 4.49bpw",
        "card": (
            "Muse Glimmer 1.5 30B dyadic custom loader. cathedral.py required. "
            "Peak inference memory 80.37 GB on H100. Download 30 GB."
        ),
        "tags": [],
        "collections": [],
        "params": 30000000000,
        "header_params": 30000000000,
        "files": [{"name": "model.slqw", "size_bytes": 16837500000, "dtype": "Q4_K_M"}],
        "siblings": {
            "files": [{"rfilename": "model.slqw", "size": 16837500000, "dtype": "Q4_K_M"}],
            "library_name": "custom",
            "license": "apache-2.0",
            "base_model": "mlabs/Muse-Glimmer-1.5-30B",
        },
        "claims": {
            "bpw": 4.49,
            "consumer_tiers_gb": [8, 16, 24],
            "peak_memory_gb": 80.37,
            "peak_hardware": "H100",
            "peak_batch": "1",
            "peak_context": "65536",
            "peak_runtime_version": "cathedral v1",
            "peak_components": {"weights": "60 GB", "kv": "20 GB"},
            "drop_in": True,
            "stock_command": None,
            "custom_loader": True,
            "loader_expands_bf16": True,
            "runtime": "cathedral",
            "runtime_stock": False,
            "runtime_support_url": None,
            "comparisons": [],
            "quality_claims": [{
                "claim": "lower KL ratio",
                "metric": "KL ratio",
                "dataset": "mmlu",
                "n": 100,
                "seed": 7,
                "ci": "95% CI [0.70, 0.79]",
            }],
            "library_name": "custom",
            "license": "apache-2.0",
            "base_model": "mlabs/Muse-Glimmer-1.5-30B",
        },
    }


def _archived_variant(record: dict, collections: list) -> dict:
    rec = json.loads(json.dumps(record))
    rec["tags"] = ["archived-research"]
    rec["card"] = "Archived research snapshot.\n" + rec["card"]
    rec["collections"] = collections
    return rec


def _research_variant(record: dict) -> dict:
    rec = json.loads(json.dumps(record))
    rec["tier"] = "research-iteration"
    rec["tags"] = ["research-iteration"]
    rec["card"] = "Research iteration only; not a drop-in, not for consumers.\n" + rec["card"]
    return rec


def _failed_rules(results: dict) -> list[str]:
    return sorted(name for name, (ok, _msg) in results.items() if not ok)


def self_test() -> list[tuple[str, bool, str]]:
    """Built-in checks: each rule fails when violated; tiers behave per LPI-225."""
    outcomes: list[tuple[str, bool, str]] = []

    def expect(name: str, record: dict, want_tier: str, want_failed: list[str] | None,
               want_pass: bool) -> None:
        tier, results = evaluate(record)
        failed = _failed_rules(results)
        if want_pass:
            ok = tier == want_tier and not failed
            detail = f"tier={tier} failed={failed}"
        else:
            ok = tier == want_tier and all(r in failed for r in (want_failed or []))
            detail = f"tier={tier} failed={failed} want={want_failed}"
        outcomes.append((name, ok, detail))

    clean = _clean_record()
    expect("clean flagship passes 11/11", clean, "flagship", None, True)

    rec = _clean_record()
    rec["claims"]["bpw"] = 2.0
    expect("R1 false bpw claim fails", rec, "flagship", ["R1"], False)

    rec = _clean_record()
    rec["files"] = [{"name": "m.gguf", "size_bytes": 52741000000, "dtype": "F16"}]
    rec["repo"] = "x/Y-4.5bpw-GGUF"
    expect("R2 sub-16-bit label on F16 fails", rec, "flagship", ["R2"], False)

    rec = _clean_record()
    rec["card"] = rec["card"] + " Download size equals VRAM usage."
    expect("R3 download==VRAM sentence fails", rec, "flagship", ["R3"], False)

    rec = _clean_record()
    rec["claims"]["consumer_tiers_gb"] = [8]
    expect("R4 tier claim without measured fit fails", rec, "flagship", ["R4"], False)

    rec = _clean_record()
    rec["claims"]["peak_memory_gb"] = 80.37
    expect("R5 missing [RESEARCH-ONLY] fails", rec, "flagship", ["R5"], False)

    rec = _clean_record()
    rec["claims"]["stock_command"] = None
    rec["card"] = rec["card"] + " cathedral.py required."
    expect("R6 custom loader in drop-in fails", rec, "flagship", ["R6"], False)

    rec = _clean_record()
    rec["claims"]["runtime_stock"] = False
    rec["claims"]["runtime_support_url"] = None
    expect("R7 custom arch without evidence fails", rec, "flagship", ["R7"], False)

    rec = _clean_record()
    rec["claims"]["comparisons"] = [{"claim": "beats Q4", "baseline_repo": "x/y"}]
    expect("R8 comparison without bytes/hash fails", rec, "flagship", ["R8"], False)

    rec = _clean_record()
    rec["claims"]["quality_claims"] = [{"claim": "better", "metric": "KL", "dataset": "mmlu",
                                        "n": 100, "ci": "95% CI"}]
    expect("R9 quality claim without seed fails", rec, "flagship", ["R9"], False)

    rec = _clean_record()
    rec["siblings"]["files"][0]["size"] = 1
    expect("R10 sibling size mismatch fails", rec, "flagship", ["R10"], False)

    rec = _clean_record()
    rec["card"] = rec["card"] + " See [REDACTED_SECRET:unix_home_path]/notes."
    expect("HYG local path fails", rec, "flagship", ["HYG"], False)

    research = _research_variant(_clean_record())
    research["claims"]["consumer_tiers_gb"] = [8]
    research["claims"]["stock_command"] = None
    research["claims"]["runtime_stock"] = False
    research["claims"]["runtime_support_url"] = None
    expect("research-iteration exempt from R3/R4/R6/R7", research, "research-iteration", None, True)

    research_no_tag = _research_variant(_clean_record())
    research_no_tag["tags"] = []
    expect("research-iteration without tag fails", research_no_tag, "research-iteration", ["TIER-TAG"], False)

    research_no_note = _research_variant(_clean_record())
    research_no_note["card"] = _clean_record()["card"]
    expect("research-iteration without note fails", research_no_note, "research-iteration", ["TIER-NOTE"], False)

    research_bad_r1 = _research_variant(_clean_record())
    research_bad_r1["claims"]["bpw"] = 2.0
    expect("research-iteration still enforces R1", research_bad_r1, "research-iteration", ["R1"], False)

    archived = _archived_variant(_clean_record(), [])
    expect("archived-research clean passes", archived, "archived-research", None, True)

    archived_coll = _archived_variant(_clean_record(), ["mlabs-collection"])
    expect("archived-research in a collection fails", archived_coll, "archived-research",
           ["ARCH-COLLECTIONS"], False)

    archived_no_banner = _archived_variant(_clean_record(), [])
    archived_no_banner["card"] = _clean_record()["card"]
    expect("archived-research without banner fails", archived_no_banner, "archived-research",
           ["ARCH-BANNER"], False)

    gemma = _gemma_record()
    _t, gemma_results = evaluate(gemma)
    gemma_failed = _failed_rules(gemma_results)
    gemma_ok = all(r in gemma_failed for r in ("R1", "R2", "R10"))
    outcomes.append(("regression Gemma-3-27B-4.5bpw-GGUF fails flagship",
                     gemma_ok, f"failed={gemma_failed}"))
    expect("regression Gemma passes archived-research when collections empty",
           _archived_variant(gemma, []), "archived-research", None, True)
    expect("regression Gemma fails archived-research when in a collection",
           _archived_variant(gemma, ["c"]), "archived-research", ["ARCH-COLLECTIONS"], False)

    glimmer = _glimmer_record()
    _t, glimmer_results = evaluate(glimmer)
    glimmer_failed = _failed_rules(glimmer_results)
    glimmer_ok = all(r in glimmer_failed for r in ("R4", "R5", "R6", "R7"))
    outcomes.append(("regression Muse-Glimmer dyadic fails flagship",
                     glimmer_ok, f"failed={glimmer_failed}"))
    expect("regression Glimmer passes archived-research when collections empty",
           _archived_variant(glimmer, []), "archived-research", None, True)
    expect("regression Glimmer fails archived-research when in a collection",
           _archived_variant(glimmer, ["c"]), "archived-research", ["ARCH-COLLECTIONS"], False)

    return outcomes


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Fail-closed HF consumer gate (R1..R10) + LPI-225 3-tier policy.")
    parser.add_argument("--stage-dir", help="directory of per-repo JSON records")
    parser.add_argument("--audit-json", help="JSON list of records or {\"repos\": [...]}")
    parser.add_argument("--expect", type=int, default=None,
                        help="require exactly N records")
    parser.add_argument("--self-test", action="store_true",
                        help="run the built-in rule/tier self-test")
    args = parser.parse_args(argv)

    if args.self_test:
        outcomes = self_test()
        failed = 0
        for name, ok, detail in outcomes:
            if not ok:
                failed += 1
            print(f"{'ok' if ok else 'NOT OK'} {name} ({detail})")
        total = len(outcomes)
        if failed:
            print(f"SELF-TEST FAIL ({failed}/{total} checks failed)")
            return 1
        print(f"SELF-TEST PASS ({total}/{total})")
        return 0

    try:
        records = load_records(args)
    except RecordError as exc:
        print(f"FAIL closed: {exc}")
        return 1

    if not records:
        print("FAIL closed: no records staged")
        return 1
    if args.expect is not None and len(records) != args.expect:
        print(f"FAIL closed: expected {args.expect} records, loaded {len(records)}")
        return 1

    all_ok = True
    for rec in sorted(records, key=lambda r: r["repo"]):
        tier, results = evaluate(rec)
        failed = _failed_rules(results)
        total = len(results)
        if failed:
            all_ok = False
            print(f"FAIL [{tier}] {rec['repo']}: {', '.join(failed)} ({total - len(failed)}/{total})")
            for name in failed:
                print(f"  {name}: {results[name][1]}")
        else:
            print(f"PASS [{tier}] {rec['repo']} ({total}/{total})")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
