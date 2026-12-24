#!/usr/bin/env python3
"""Prepare W18-HF-TAG card edits locally: add one YAML tag + one banner under the H1.

Nothing is pushed here. The script writes modified copies to ./modified and
prints a compact diff plus a YAML validation line per card.
"""
from __future__ import annotations

import difflib
import re
import sys
from pathlib import Path

import yaml

WORK = Path(__file__).resolve().parent
ORIG = WORK
OUT = WORK / "modified"
OUT.mkdir(exist_ok=True)

TIER1 = "archived-research"
TIER2 = "research-iteration"

BANNERS = {
    "Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs": (
        "> **Archived research artifact** \u2014 the custom loader expands these weights to BF16 "
        "before inference, so the 16.76 GB download becomes an 80.37 GB runtime that fits no "
        "consumer GPU. We keep it for reproducibility rather than as a usable release; drop-in "
        "GGUF and MLX builds of the same base are prepared separately."
    ),
    "Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs": (
        "> **Archived research artifact** \u2014 this is a 52.74 GB F16 evaluation file, not a "
        "consumer quantized build: the 4.5 bpw figure describes the modelled codebook while the "
        "weights are stored at 16 bits, so running it needs at least 64 GB of memory. We keep it "
        "for reproducibility because its measured KL against the matched Q4_K_M control is the "
        "evidence behind the bit-packed release, and that drop-in build is prepared separately."
    ),
}
TIER2_NOTE = (
    "> **Research iteration** \u2014 usable checkpoint preserved for reproducibility; superseded "
    "by or distinct from our flagship consumer releases."
)

TIER2_REPOS = [
    # the 6 CANDIDATE_ARCHIVE_OR_CONSOLIDATE models
    "Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs",
    "Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs",
    "Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs",
    "Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs",
    "Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs",
    "Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs",
    # clearly superseded intermediates on the same base
    "Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs",
    "SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs",
    "Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs",
]


def split_frontmatter(text: str) -> tuple[list[str], list[str]]:
    lines = text.splitlines(keepends=True)
    if not lines or lines[0].strip() != "---":
        raise ValueError("no YAML frontmatter")
    for i in range(1, len(lines)):
        if lines[i].strip() == "---":
            return lines[: i + 1], lines[i + 1:]
    raise ValueError("unterminated YAML frontmatter")


def add_yaml_tag(fm_lines: list[str], tag: str) -> list[str]:
    out = list(fm_lines)
    for i, line in enumerate(out):
        m = re.match(r"^tags:\s*(.*?)\s*$", line.rstrip("\n"))
        if not m:
            continue
        value = m.group(1)
        if value.startswith("["):
            inner = value[1:-1].strip()
            items = [x.strip().strip("'\"") for x in inner.split(",") if x.strip()]
            if tag in items:
                return out
            new = (value[:-1].rstrip() + (", " if inner else "") + tag + "]")
            out[i] = f"tags: {new}\n"
            return out
        if value:  # scalar tags value, unusual
            raise ValueError(f"unexpected scalar tags value: {value!r}")
        # block list: find extent
        j = i + 1
        last_item = i
        indent = None
        while j < len(out):
            m2 = re.match(r"^(\s*)-\s+", out[j])
            if m2:
                indent = m2.group(1) if indent is None else indent
                last_item = j
                j += 1
                continue
            if out[j].strip() == "":
                j += 1
                continue
            break
        if indent is None:
            indent = "  "
        # idempotency
        for k in range(i + 1, last_item + 1):
            m3 = re.match(r"^\s*-\s+(.*?)\s*$", out[k])
            if m3 and m3.group(1).strip("'\"") == tag:
                return out
        out.insert(last_item + 1, f"{indent}- {tag}\n")
        return out
    # no tags key: append one at the end of the frontmatter
    out.insert(len(out) - 1, "tags:\n")
    out.insert(len(out) - 1, f"  - {tag}\n")
    return out


def insert_banner(body: list[str], banner: str) -> list[str]:
    for i, line in enumerate(body):
        if re.match(r"^#\s+\S", line):
            return body[: i + 1] + ["\n", banner + "\n"] + body[i + 1 :]
    raise ValueError("no H1 found")


def transform(src: Path, tag: str, banner: str) -> Path:
    text = src.read_text(encoding="utf-8")
    fm, body = split_frontmatter(text)
    fm2 = add_yaml_tag(fm, tag)
    body2 = insert_banner(body, banner)
    new = "".join(fm2 + body2)
    # validate YAML
    parsed = yaml.safe_load("".join(fm2[1:-1]))
    tags = parsed.get("tags") or []
    if tag not in [str(t) for t in tags]:
        raise ValueError(f"tag {tag} missing after edit")
    dest = OUT / src.name
    dest.write_text(new, encoding="utf-8")
    diff = list(
        difflib.unified_diff(
            text.splitlines(), new.splitlines(), fromfile=src.name, tofile=src.name, n=1
        )
    )
    print("\n".join(diff[:24]))
    print(f"  [yaml ok] tags={tags}")
    return dest


def main() -> int:
    for name, banner in BANNERS.items():
        print(f"\n===== TIER1 {name}")
        transform(ORIG / f"{name}.README.md", TIER1, banner)
    for name in TIER2_REPOS:
        print(f"\n===== TIER2 {name}")
        transform(ORIG / f"{name}.README.md", TIER2, TIER2_NOTE)
    return 0


if __name__ == "__main__":
    sys.exit(main())
