#!/usr/bin/env python3
"""W18-R3 step 3: clean all 67 ahrazzle HF cards (README-only, fail-closed).

Policy (documented in the W18-R3 audit):
  * Prose, headings, YAML tags, badges, links and local-directory names lose the
    retired brand entirely.
  * Real in-repo artifact names are described or globbed instead of quoted, so
    no instruction names a file that does not exist under a new name.
  * Every number, licence, upstream base_model, benchmark and file-content
    claim is preserved verbatim.
  * Heritage `Silicon Concordat` / `siliconcordat` is kept.

Outputs cleaned READMEs to w18r3_work/cleaned/, unified diffs to
w18r3_work/diffs/ and a per-repo notes JSON. Does NOT push anything.
"""

from __future__ import annotations

import difflib
import json
import re
from pathlib import Path

CAMPAIGN = Path.home() / "Projects/expedition/scratch/lpi206_ml_campaign"
SNAP = CAMPAIGN / "W18R3_CARDS_SNAPSHOT.json"
RENAME_LOG = CAMPAIGN / "RENAME_EXECUTION_LOG_W18R2.json"
OUT = CAMPAIGN / "w18r3_work"

GATE_RE = re.compile(r"(?i)\bsili(?!con\s*cordat)")
HERITAGE_RE = re.compile(r"(?i)silicon[\s_-]?c(?:on)?cordat")

# --------------------------------------------------------------------------- #
# 1. Collection URLs (collections were retitled; old slugs redirect)
# --------------------------------------------------------------------------- #
COLLECTION_MAP = {
    "siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768":
        "best-in-class-standard-stack-6b060e6988afd65942cd7768",
    "siliquant-flagships-6b09fd348ec8b911eb469008":
        "best-in-class-custom-stack-6b09fd348ec8b911eb469008",
}

# --------------------------------------------------------------------------- #
# 2. GitHub repository slugs (Moissanite-Labs org renames)
# --------------------------------------------------------------------------- #
GITHUB_MAP = {
    "siliquant": "quant",
    "silikernels": "kernels",
    "silisense": "sense",
    "siligemma": "gemma",
    "siliqwen": "qwen",
    "silqing": "qing",
    "sili-vertical": "vertical",
}

# --------------------------------------------------------------------------- #
# 3. Brand prose (longest first)
# --------------------------------------------------------------------------- #
BRAND_MAP = {
    "SiliQuant": "Moissanite Quant",
    "SiliKernels": "Moissanite Kernels",
    "SiliSense": "Moissanite Sense",
    "SiliQwen4PackedEngine": "Qwen4 packed engine",
    "SiliQwen": "Moissanite Qwen",
    "SiliGemma": "Moissanite Gemma",
    "SiliGlimmer": "Muse Glimmer",
    "SilInkling": "Moissanite Inkling",
    "SiliGoedel": "Moissanite Goedel",
    "SiliSphere": "HoloSphere",
    "SiliNanbeige": "Moissanite Nanbeige",
    "SiliGPT-OSS": "GPT-OSS",
    "SiliMistral": "Mistral",
    "SiliNemotron": "Nemotron",
    "SiliMuse": "Muse",
}

# lowercase family tokens that are not covered by an old repo id
LOWER_MAP = {
    "siliquant-a16-blockh4": "a16-blockh4",
    "siliquant-hf-v1": "A16-HF-v1",
    "silinkling": "inkling",
    "silisphere": "holosphere",
    "siligoedel": "goedel",
    "siliglimmer": "glimmer",
    "silimuse": "muse",
    "siligptoss": "gptoss",
    "silikernels": "kernels",
    "silqing": "qing",
}

# --------------------------------------------------------------------------- #
# 4. Real in-repo artifact names -> accurate descriptor / glob
# --------------------------------------------------------------------------- #
ARTIFACT_MAP = {
    "siliquant_dequant.py": "*_dequant.py",
    "siliquant_verification_receipt.json": "*_verification_receipt.json",
    "siligemma_v2_verification_receipt.json": "*_verification_receipt.json",
    "siligemma_verification_receipt.json": "*_verification_receipt.json",
    "silisphere_verification_receipt.json": "*_verification_receipt.json",
    "siligoedel_v3.slqw": "*.slqw",
    "siligoedel_v3_2.slqw": "*.slqw",
    "siligptoss_20b_v2.slqw": "*.slqw",
    "silimistral_24b_v2.slqw": "*.slqw",
    "silimuse_30b_v2.slqw": "*.slqw",
    "silinemotron35_30b_v2.slqw": "*.slqw",
    "siliqwen4_b2.slqw": "*.slqw",
    "siliqwen4_v2_b2pro.slqw": "*.slqw",
    "siliqwen_2.0_u1_mxfp8.slqw": "*.slqw",
    "siligemma4_31b_v2.slqw": "*.slqw",
    "silisphere_v2_15m.slhs": "*.slhs",
    "silisphere_v5_15m.slhs": "*.slhs",
    "verify_siligoedel_v3.py": "*_verify.py",
    "verify_siligoedel_v3_1.py": "*_verify.py",
    "verify_siligoedel_v3_2.py": "*_verify.py",
    "siligemma_forma_loader.py": "*_loader.py",
    "siliquant_e8y_runtime.py": "*_e8y_runtime.py",
    "siliquant_e8y_manifest.json": "*_e8y_manifest.json",
    "siliquant_joint1b46_loader.py": "*_loader.py",
    "siligoedel_selective_gdn_loader.py": "*_loader.py",
    "modeling_silisphere_v5.py": "modeling_*.py",
    "modeling_siliquant.py": "modeling_*.py",
    "run_siliqwen2_inference.py": "*_inference.py",
    "run_siliqwen3_inference.py": "*_inference.py",
    "run_silisphere2_inference.py": "*_inference.py",
    "tools/pack_siligemma_formb.py": "tools/pack_*.py",
}

# --------------------------------------------------------------------------- #
# 5. Global exact-string fixes (applied before token rules)
# --------------------------------------------------------------------------- #
EXACT_FIXES = [
    ("/tmp/siligemma_build/", "/tmp/gemma_build/"),
    ("siligemma_kernels_sm86", "gemma_kernels_sm86"),
    ("./siligemma4-26b-fwht", "./gemma4-26b-fwht"),
    ("./siligemma_v3_bench_sm86", "./*_bench_sm86"),
    ("  --sili-vertical-lib /path/to/libsili_vertical.so \\\n", ""),
    ("  --sili-vertical-lib ../sili-vertical/build/libsili_vertical.so \\\n", ""),
    ("`build/libsili_vertical.so`", "the shared runtime library under `build/`"),
    ("the bundled `libsili_vertical.so` kernel", "the bundled C11/CUDA runtime library"),
    ("the compiled `libsili_vertical.so`", "the compiled runtime library"),
    ("the CUDA kernel library `libsili_vertical.so`", "the CUDA kernel library"),
    ("`libsili_vertical.so`", "the runtime library"),
    ("libsili_vertical.so", "the runtime library"),
    ('(root / "*_verification_receipt.json").read_text(',
     'next(root.glob("*_verification_receipt.json")).read_text('),
    ('| {"*_verification_receipt.json"}',
     '| {next(root.glob("*_verification_receipt.json")).name}'),
    ("[`*_verification_receipt.json`](*_verification_receipt.json)",
     "`*_verification_receipt.json`"),
    ("libsiligemma_kernels.so", "the shared kernel library"),
    ("Hardware Diagnosis", "hardware diagnosis"),
    ("from modeling_silisphere_v5 import", "from modeling_*.py import"),
    ("from modeling_siliquant import", "from modeling_*.py import"),
    ("Holosphere-v5-A16-BlockH4-SECDED-mlabs V5", "Holosphere-v5-A16-BlockH4-SECDED-mlabs"),
    ("silqing-formb-v1", "qing-formb-v1"),
    ("cd sili-vertical", "cd vertical"),
    ("../sili-vertical/build/", "../vertical/build/"),
]

# applied after ARTIFACT_MAP (the artifact names above are already globs)
POST_FIXES = [
    ('(root / "*_verification_receipt.json").read_text(',
     'next(root.glob("*_verification_receipt.json")).read_text('),
    ('| {"*_verification_receipt.json"}',
     '| {next(root.glob("*_verification_receipt.json")).name}'),
    ("[`*_verification_receipt.json`](*_verification_receipt.json)",
     "`*_verification_receipt.json`"),
]

# extra old->new pairs for names that are version-prefixes of moved repos
EXTRA_ID_PAIRS = [
    ("ahrazzle/SiliGoedel-V3.3", "ahrazzle/Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs"),
]

# --------------------------------------------------------------------------- #
# 6. Per-repo overrides: (old, new) applied to that card only, in order
# --------------------------------------------------------------------------- #
PER_REPO: dict[str, list[tuple[str, str]]] = {
    "ahrazzle/Holosphere-v3-Unified-sm86-15M-mlabs": [
        ("`SiliquantA16BlockH4STE` (`H_4 / 2` exact orthonormal scaling)",
         "a straight-through A16 Block-H4 estimator (`H_4 / 2` exact orthonormal scaling)"),
    ],
    "ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs": [
        ("from modeling_*.py import BOS_ID, HoloSphereV5ForCausalLM",
         "import glob, importlib\n_modeling = importlib.import_module(glob.glob(\"modeling_*.py\")[0][:-3])\nBOS_ID, HoloSphereV5ForCausalLM = _modeling.BOS_ID, _modeling.HoloSphereV5ForCausalLM"),
        ("Moissanite Quant A_16", "A_16"),
    ],
    "ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs": [
        ("cached in `SiliquantA16Linear` (`validate_csr_once()` / `_row_csr_cache`)",
         "cached in the A16 linear layer (`validate_csr_once()` / `_row_csr_cache`)"),
        ("`quant_inkling2` (`trust_remote_code=True` required; fails closed otherwise)",
         "a custom `model_type` (`trust_remote_code=True` required; fails closed otherwise)"),
        ('`config.json` sets `model_type: "quant_inkling2"`',
         "`config.json` sets a custom `model_type`"),
        ("(`quant_include_vision=false`)", "(the custom `include_vision` flag is false)"),
    ],
    "ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs": [
        ("`glimmer-cathedral-v1`, group size 64",
         "`Dyadic-Cathedral-v1`, group size 64"),
        ("./Muse Glimmer",
         "./Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs"),
    ],
    "ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs": [
        ("git checkout feat/siliqwen4-bankai-8gb",
         "# Check out the 8 GiB packed-engine branch (list them with: git branch -a)"),
        ("`siliqwen4_packed_engine.py --kv-selftest`",
         "the packed-engine module's `--kv-selftest`"),
        ("from qwen.siliqwen4_packed_engine import Qwen4 packed engine",
         "# The engine class lives in the packed-engine module of Moissanite-Labs/qwen:\nfrom <packed-engine module> import <packed engine class>"),
        ("engine = Qwen4 packed engine(",
         "engine = <packed engine class>("),
        ('release_dir / "*.slqw",',
         'next(release_dir.glob("*.slqw")),'),
    ],
    "ahrazzle/Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs": [
        ('with (root / "*.slqw").open("rb") as fh:',
         'with next(root.glob("*.slqw")).open("rb") as fh:'),
    ],
    "ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs": [
        ("gemma_V2_OK", "GEMMA_V2_OK"),
        ("and `the shared kernel library`", "and the shared kernel library"),
    ],
    "ahrazzle/Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs": [
        ("from quant_joint1b46_loader import TubeGuardMonitor, load_quant_joint1b46",
         "# The repository ships one *_loader.py:\nfrom <loader module> import TubeGuardMonitor, <joint1b46 loader>"),
        ("model, processor = load_quant_joint1b46(",
         "model, processor = <joint1b46 loader>("),
    ],
    "ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs": [
        ("from gemma_forma_loader import encode_with_bos, load_gemma4_forma_text_model",
         "import glob, importlib\n_loader = importlib.import_module(glob.glob(\"*_loader.py\")[0][:-3])\nencode_with_bos, load_gemma4_forma_text_model = _loader.encode_with_bos, _loader.load_gemma4_forma_text_model"),
    ],
    "ahrazzle/Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs": [
        ("from goedel_selective_gdn_loader import load_packed_goedel_selective_checkpoint",
         "# The repository ships one *_loader.py; import its packed-checkpoint loader:\nfrom <loader module> import <packed-checkpoint loader>"),
        ("state_dict, meta = load_packed_goedel_selective_checkpoint(",
         "state_dict, meta = <packed-checkpoint loader>("),
    ],
    "ahrazzle/Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs": [
        ("[`ahrazzle/Moissanite Gemma-*`]", "[`ahrazzle/Gemma-*`]"),
        ("## Moissanite Gemma Family Lineage", "## Gemma Family Lineage"),
    ],
    "ahrazzle/Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs": [
        ("Mistral Devstral-24B v2", "Devstral-24B v2"),
    ],
    "ahrazzle/Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs": [
        ("from quant_e8y_runtime import load_quant_e8y_model",
         "# The repository ships one *_e8y_runtime.py; import its loader:\nfrom <runtime module> import <e8y loader>"),
        ("model, info = load_quant_e8y_model(", "model, info = <e8y loader>("),
    ],
    "ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs": [
        ("from quant_e8y_runtime import load_quant_e8y_model",
         "# The repository ships one *_e8y_runtime.py; import its loader:\nfrom <runtime module> import <e8y loader>"),
        ("model, info = load_quant_e8y_model(", "model, info = <e8y loader>("),
    ],
}


def load_old_new() -> list[tuple[str, str]]:
    log = json.loads(RENAME_LOG.read_text())
    pairs = [(m["old"], m["new"]) for m in log["huggingface"]["moves"]]
    pairs += EXTRA_ID_PAIRS
    # longest old name first so prefixes never win over full names
    return sorted(pairs, key=lambda p: len(p[0]), reverse=True)


def token_replace(text: str, old: str, new: str) -> str:
    """Replace old as a whole identifier-ish token, keeping surrounding syntax."""
    pat = re.compile(r"(?<![A-Za-z0-9])" + re.escape(old) + r"(?![A-Za-z0-9])")
    return pat.sub(lambda _m: new, text)


def apply_id_map(text: str, pairs: list[tuple[str, str]]) -> str:
    # Protect already-new IDs first so an old short name can never match a
    # prefix of a new one (e.g. Muse-Glimmer-30B inside ...-30B-SLQW-v5-...).
    new_forms: list[str] = []
    for _old, new in pairs:
        ns = new.split("/")[-1]
        new_forms += [new, f"./{ns}", ns]
    new_forms.sort(key=len, reverse=True)
    new_pat = re.compile(
        r"(?<![A-Za-z0-9])(" + "|".join(re.escape(f) for f in new_forms) + r")(?![A-Za-z0-9])"
    )
    kept: dict[str, str] = {}

    def _keep(m: re.Match) -> str:
        key = f"\x00NEW{len(kept)}\x00"
        kept[key] = m.group(1)
        return key

    text = new_pat.sub(_keep, text)

    forms: list[tuple[str, str]] = []
    for old, new in pairs:
        old_short = old.split("/")[-1]
        new_short = new.split("/")[-1]
        forms.append((f"ahrazzle/{old_short}", new))
        forms.append((f"./{old_short}", f"./{new_short}"))
        forms.append((old_short, new_short))
    forms.sort(key=lambda p: len(p[0]), reverse=True)
    table = dict(forms)
    pat = re.compile(
        r"(?<![A-Za-z0-9])(" + "|".join(re.escape(f) for f, _ in forms) + r")(?![A-Za-z0-9])(?![.-]\d)"
    )
    text = pat.sub(lambda m: table[m.group(1)], text)
    for key, val in kept.items():
        text = text.replace(key, val)
    return text


def fix_bibtex_keys(text: str) -> str:
    def repl(m: re.Match) -> str:
        key = m.group(1)
        key = key.replace("siliquant", "")
        key = key.replace("siligemma", "gemma")
        key = key.replace("siliglimmer", "glimmer")
        key = key.replace("silinkling", "inkling")
        key = key.replace("silisphere", "holosphere")
        key = key.replace("siligoedel", "goedel")
        key = key.replace("siliqwen", "qwen")
        return "@misc{" + key + ","

    return re.sub(r"@misc\{([^,]+),", repl, text)


def fix_h1(cleaned: str, original: str, new_short: str) -> str:
    """If the original H1 carried the retired brand, set it to the exact new ID."""
    orig_h1 = next((ln for ln in original.splitlines() if ln.startswith("# ")), None)
    if orig_h1 is None or not GATE_RE.search(orig_h1) or HERITAGE_RE.search(orig_h1):
        return cleaned
    lines = cleaned.splitlines()
    for i, ln in enumerate(lines):
        if ln.startswith("# "):
            lines[i] = f"# {new_short}"
            break
    return "\n".join(lines) + ("\n" if cleaned.endswith("\n") else "")


def clean_repo(repo: dict, pairs: list[tuple[str, str]]) -> tuple[str, list[str]]:
    text = repo.get("readme") or ""
    notes: list[str] = []

    for old, new in COLLECTION_MAP.items():
        text = text.replace(old, new)

    for old, new in GITHUB_MAP.items():
        text = re.sub(r"Moissanite-Labs/" + re.escape(old) + r"\b", f"Moissanite-Labs/{new}", text)

    text = apply_id_map(text, pairs)

    for old, new in EXACT_FIXES:
        text = text.replace(old, new)

    for old, new in sorted(ARTIFACT_MAP.items(), key=lambda kv: len(kv[0]), reverse=True):
        if old in text:
            text = text.replace(old, new)
            notes.append(f"artifact elided: {old} -> {new}")

    for old, new in POST_FIXES:
        text = text.replace(old, new)

    for old, new in sorted(BRAND_MAP.items(), key=lambda kv: len(kv[0]), reverse=True):
        text = re.sub(r"(?<![A-Za-z0-9])" + re.escape(old) + r"(?![A-Za-z0-9])", new, text)

    for old, new in sorted(LOWER_MAP.items(), key=lambda kv: len(kv[0]), reverse=True):
        text = re.sub(r"(?<![A-Za-z0-9])" + re.escape(old) + r"(?![A-Za-z0-9])", new, text)

    # YAML / inline family tags
    text = re.sub(r"- siliquant\b", "- moissanite-labs", text)
    text = re.sub(r"- siligemma\b", "- gemma", text)
    text = re.sub(r"- siliqwen\b", "- qwen", text)
    text = re.sub(r"- siligoedel\b", "- goedel", text)
    text = re.sub(r"- silisphere\b", "- holosphere", text)
    text = re.sub(r"- silinkling\b", "- inkling", text)
    text = re.sub(r"- sili-vertical\b", "- vertical", text)

    # remaining lowercase family words in prose
    text = re.sub(r"(?i)(?<![A-Za-z0-9])silisense(?![A-Za-z0-9])", "sense", text)
    text = re.sub(r"(?i)(?<![A-Za-z0-9])siligemma(?![A-Za-z0-9])", "gemma", text)
    text = re.sub(r"(?i)(?<![A-Za-z0-9])siliqwen(?![A-Za-z0-9])", "qwen", text)
    text = re.sub(r"(?i)(?<![A-Za-z0-9])siliquant(?![A-Za-z0-9])", "quant", text)

    # 'silicon' as the material is normalised to hardware, but the heritage
    # Silicon Concordat / siliconcordat name is protected verbatim.
    heritage: dict[str, str] = {}

    def _protect(m: re.Match) -> str:
        key = f"\x00HERITAGE{len(heritage)}\x00"
        heritage[key] = m.group(0)
        return key

    text = re.sub(r"(?i)silicon[\s_-]?c(?:on)?cordat", _protect, text)
    text = re.sub(r"(?i)\bBare-Metal Silicon Kernels\b", "Bare-Metal GPU Kernels", text)
    text = re.sub(r"(?i)\bSilicon Kernels\b", "GPU Kernels", text)
    text = re.sub(r"(?i)\bBlackwell Silicon Kernel\b", "Blackwell GPU Kernel", text)
    text = re.sub(r"(?i)\bLive Silicon Verification\b", "Live Hardware Verification", text)
    text = re.sub(r"(?i)\bApple Silicon\b", "Apple M-series", text)
    text = re.sub(r"(?i)\bSilicon Diagnosis\b", "Hardware Diagnosis", text)
    text = re.sub(r"(?i)\bcloud-silicon\b", "cloud-GPU", text)
    text = re.sub(r"(?i)\bcloud silicon\b", "cloud GPU", text)
    text = re.sub(r"(?i)\bReal-Silicon\b", "Real-Hardware", text)
    text = re.sub(r"(?i)\bSilicon\b", "hardware", text)
    text = re.sub(r"(?i)\bsilicon\b", "hardware", text)
    for key, val in heritage.items():
        text = text.replace(key, val)

    text = fix_bibtex_keys(text)

    for old, new in PER_REPO.get(repo["repo_id"], []):
        text = text.replace(old, new)

    text = fix_h1(text, repo.get("readme") or "", repo["repo_id"].split("/")[-1])
    return text, notes


def gate_hits(text: str) -> list[str]:
    hits = []
    for m in GATE_RE.finditer(text):
        a, b = m.start(), m.end()
        while a > 0 and (text[a - 1].isalnum() or text[a - 1] in "_-./"):
            a -= 1
        while b < len(text) and (text[b].isalnum() or text[b] in "_-./"):
            b += 1
        tok = text[a:b]
        if HERITAGE_RE.search(tok):
            continue
        hits.append(tok)
    return hits


def main() -> int:
    snap = json.loads(SNAP.read_text())
    pairs = load_old_new()
    (OUT / "cleaned").mkdir(parents=True, exist_ok=True)
    (OUT / "diffs").mkdir(exist_ok=True)

    summary = {}
    dirty = 0
    residual = 0
    for repo in snap["repos"]:
        rid = repo["repo_id"]
        before = repo.get("readme") or ""
        after, notes = clean_repo(repo, pairs)
        fn = rid.replace("/", "__") + ".md"
        (OUT / "cleaned" / fn).write_text(after, encoding="utf-8")
        diff = "".join(
            difflib.unified_diff(
                before.splitlines(keepends=True),
                after.splitlines(keepends=True),
                fromfile=rid + ":before",
                tofile=rid + ":after",
                n=2,
            )
        )
        (OUT / "diffs" / (fn + ".diff")).write_text(diff, encoding="utf-8")
        hits = gate_hits(after)
        residual += len(hits)
        changed = before != after
        dirty += changed
        summary[rid] = {
            "changed": changed,
            "gate_hits_after": hits,
            "notes": notes,
            "diff_lines": diff.count("\n"),
        }

    (OUT / "clean_summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(f"cards changed: {dirty}/67")
    print(f"gate hits after first pass: {residual}")
    for rid, s in summary.items():
        if s["gate_hits_after"]:
            print(f"  RESIDUAL {rid}: {s['gate_hits_after'][:8]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
