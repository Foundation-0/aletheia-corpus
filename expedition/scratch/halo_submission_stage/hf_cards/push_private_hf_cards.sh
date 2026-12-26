#!/usr/bin/env bash
set -euo pipefail

# Fail-closed private Hugging Face card & receipt synchronizer (SOP-13).
# - Defaults strictly to --dry-run (zero live writes).
# - Enforces private=True before and after every update; NEVER flips repos public.
# - Explicitly verifies ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2 remains private=True and untouched.
# - Downloads ONLY tiny metadata files (SHA256SUMS, verification_receipt.json); WEIGHTS=0 locally.

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
PYTHON_BIN="${PYTHON_BIN:-$HOME/.venvs/aletheia-gpu/bin/python3}"
if [[ ! -x "$PYTHON_BIN" ]]; then
  PYTHON_BIN="$(command -v python3)"
fi

MODE="dry-run"
CONFIRM_PRIVATE=0
SKIP_LIVE_CHECK=0

usage() {
  cat <<'EOF'
Usage: push_private_hf_cards.sh [--dry-run] [--skip-live-check]
       push_private_hf_cards.sh --execute --confirm-private-only

Default mode is --dry-run (runs full SOP-13 local validation + live private=True
verification + local SHA256SUMS/receipt re-seal simulation without pushing).
Live metadata commits require BOTH --execute AND --confirm-private-only.
EOF
  exit 2
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run) MODE="dry-run"; shift ;;
    --execute) MODE="execute"; shift ;;
    --confirm-private-only) CONFIRM_PRIVATE=1; shift ;;
    --skip-live-check) SKIP_LIVE_CHECK=1; shift ;;
    -h|--help) usage ;;
    *) echo "ERROR: unknown argument: $1" >&2; usage ;;
  esac
done

if [[ "$MODE" == "execute" && "$CONFIRM_PRIVATE" -ne 1 ]]; then
  echo "ERROR: refusing live push without --confirm-private-only (PI sign-off required)" >&2
  exit 2
fi
if [[ "$MODE" == "execute" && "$SKIP_LIVE_CHECK" -eq 1 ]]; then
  echo "ERROR: --skip-live-check cannot be combined with --execute" >&2
  exit 2
fi

PYTHONDONTWRITEBYTECODE=1 "$PYTHON_BIN" -I -B - "$SCRIPT_DIR" "$MODE" "$SKIP_LIVE_CHECK" <<'PY'
import hashlib
import json
import os
import re
import sys
import tempfile
from pathlib import Path

cards_dir = Path(sys.argv[1])
mode = sys.argv[2]
skip_live = sys.argv[3] == "1"

EXCLUDED_PRIVATE_REPO = ("model", "ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2")

TARGETS = [
    {
        "repo_type": "model",
        "repo_id": "ahrazzle/gemma-4-31b-it-orthtriad-lora",
        "card_file": "MODEL_CARD_GEMMA4_31B.md",
        "notice_file": "NOTICE_UPSTREAM_LICENSE_GEMMA4.txt",
        "expected_base_model": "google/gemma-4-31B-it",
        "expected_weights_sha": "204b29fe53db95c80777eaa1386f96a993b31acc279afd8aa679b6f6745ffbe1",
        "commit_message": "Sync verified model card, upstream notice, SHA256SUMS, and receipt (keep private)",
    },
    {
        "repo_type": "model",
        "repo_id": "ahrazzle/muse-glimmer-30b-orthtriad-lora",
        "card_file": "MODEL_CARD_MUSE_GLIMMER_30B.md",
        "notice_file": "NOTICE_UPSTREAM_LICENSE_MUSE_GLIMMER.txt",
        "expected_base_model": "meta-models/Muse-Glimmer-30B",
        "expected_weights_sha": "72c2029916a4d8740226628f0a94826e6580121881bfaee5dce0d7d420028333",
        "commit_message": "Sync verified model card, upstream notice, SHA256SUMS, and receipt (keep private)",
    },
    {
        "repo_type": "dataset",
        "repo_id": "ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset",
        "card_file": "DATASET_CARD_GEMMA4_31B.md",
        "notice_file": None,
        "expected_base_model": "google/gemma-4-31B-it",
        "expected_data_shas": {
            "offline_grpo_train.jsonl": "5270765fba41a114851f618ac878e6fc342f61cececbb43c42dd80b82bfe5e6b",
            "offline_grpo_eval.jsonl": "140a4ce11f8f8dc7a9dbbb1b1618ba16c1c2f984d1007e06d35313b3f9bb1016",
        },
        "commit_message": "Sync verified dataset card, SHA256SUMS, and receipt (keep private)",
    },
    {
        "repo_type": "dataset",
        "repo_id": "ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset",
        "card_file": "DATASET_CARD_MUSE_GLIMMER_30B.md",
        "notice_file": None,
        "expected_base_model": "meta-models/Muse-Glimmer-30B",
        "expected_data_shas": {
            "offline_grpo_train.jsonl": "a8122cbf65b6f734519dea8e7b5f39ecb5eef98d3ea3dc13355573576808d0c8",
            "offline_grpo_eval.jsonl": "2e99cc6a147d444cf58ce42245f755cb64768156d4c8f8919890e95760b1b21b",
        },
        "commit_message": "Sync verified dataset card, SHA256SUMS, and receipt (keep private)",
    },
]

ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)
RX_INTERNAL = re.compile(
    r"(?:(?i:\btrack[-_ ]s\d+[a-z0-9_-]*\b)"
    r"|\bEXP-Q\d+[A-Za-z0-9_-]*\b"
    r"|\bKG-[A-Z0-9][A-Z0-9_-]*\b"
    r"|\bSOP-\d+[A-Za-z0-9-]*\b"
    r"|\bCS-\d+[A-Za-z0-9-]*\b"
    r"|\bAUDIT-(?:S\d+|\d+)[A-Za-z0-9._-]*\b"
    r"|\bWave-\d+\b"
    r"|\bPass #\d+\b"
    r"|\bPortal \d+\b"
    r"|\bCLAIMS-RULING\b"
    r"|expedition/track-"
    r"|Projects/expedition"
    r"|\b(?:kaizen-v\d+|cartographer-p\d+|corpus-p\d+|council-router|swarm_wait|aletheia-snaps|aletheia_mut_|fast_mut_|peer-weaver|corpus-compiler|session-cartographer|PREREG_W\d+)\b"
    r"|(?<![/A-Za-z0-9_])#[345]\d{3}\b)"
)
RX_VENDOR = re.compile(
    r"(?i:\b(?:anthropic|claude(?:[-_ ]?\d|\b)|antigravity|gemini-[34]-(?:neon|carbon|hydrogen|argon)|gemini-3\.8-flash|mistral-large-\d|qwen4-max)\b|\bvibe\s+--model\b)"
)
RX_SECRET_OR_PATH = re.compile(
    r"(?:/home/|/Users/|hf_[A-Za-z0-9]{20}|ghp_[A-Za-z0-9]{20}|gho_[A-Za-z0-9]{20}|github_pat_[A-Za-z0-9_]{20}|sk-[A-Za-z0-9]{20}|AKIA[0-9A-Z]{16})"
)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def canonical_json_bytes(obj: dict) -> bytes:
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")


def validate_text_clean(label: str, raw: bytes) -> str:
    if b"\r" in raw:
        raise SystemExit(f"ERROR: CRLF line ending in {label}")
    text = raw.decode("utf-8")
    for name, rx in (("secret_or_path", RX_SECRET_OR_PATH), ("internal_id", RX_INTERNAL), ("vendor", RX_VENDOR)):
        m = rx.search(text)
        if m is not None:
            raise SystemExit(f"ERROR: {name} leak in {label}: {m.group(0)!r}")
    return text


def validate_card(spec: dict) -> tuple[bytes, bytes | None]:
    card_path = cards_dir / spec["card_file"]
    if not card_path.is_file() or card_path.is_symlink():
        raise SystemExit(f"ERROR: missing regular card file {card_path}")
    card_raw = card_path.read_bytes()
    text = validate_text_clean(spec["card_file"], card_raw)
    lines = text.splitlines()
    if not lines or lines[0].strip() != "---":
        raise SystemExit(f"ERROR: {spec['card_file']} missing YAML frontmatter")
    if "license: apache-2.0" not in text:
        raise SystemExit(f"ERROR: {spec['card_file']} missing license: apache-2.0")
    if "White Circle Halo Competition" not in text:
        raise SystemExit(f"ERROR: {spec['card_file']} missing 'White Circle Halo Competition'")
    if spec["repo_id"] not in text:
        raise SystemExit(f"ERROR: {spec['card_file']} does not reference {spec['repo_id']}")

    notice_raw = None
    if spec["repo_type"] == "model":
        if f"  - {spec['expected_base_model']}" not in text:
            raise SystemExit(f"ERROR: {spec['card_file']} missing base_model {spec['expected_base_model']}")
        if "### Energy Efficiency & Power Profile" not in text:
            raise SystemExit(f"ERROR: {spec['card_file']} missing Energy Efficiency & Power Profile section")
        if ENERGY_DISCLAIMER not in text:
            raise SystemExit(f"ERROR: {spec['card_file']} missing verbatim Energy disclaimer")
        if spec["expected_weights_sha"] not in text:
            raise SystemExit(f"ERROR: {spec['card_file']} missing exact weights SHA-256")
        if "NOTICE_UPSTREAM_LICENSE.txt" not in text:
            raise SystemExit(f"ERROR: {spec['card_file']} missing NOTICE_UPSTREAM_LICENSE.txt reference")
        notice_path = cards_dir / spec["notice_file"]
        if not notice_path.is_file() or notice_path.is_symlink():
            raise SystemExit(f"ERROR: missing regular notice file {notice_path}")
        notice_raw = notice_path.read_bytes()
        ntext = validate_text_clean(spec["notice_file"], notice_raw)
        if spec["expected_base_model"] not in ntext:
            raise SystemExit(f"ERROR: {spec['notice_file']} missing {spec['expected_base_model']}")
    else:
        for fn, expected_sha in spec["expected_data_shas"].items():
            if expected_sha not in text:
                raise SystemExit(f"ERROR: {spec['card_file']} missing SHA-256 for {fn}")
        if "pretty_name:" not in text:
            raise SystemExit(f"ERROR: {spec['card_file']} missing pretty_name:")

    print(f"LOCAL_GATE_PASS: {spec['repo_type']}:{spec['repo_id']} ({spec['card_file']}, sha256={sha256_bytes(card_raw)[:16]})")
    return card_raw, notice_raw


validated = []
for spec in TARGETS:
    card_raw, notice_raw = validate_card(spec)
    validated.append((spec, card_raw, notice_raw))

if skip_live:
    print("SKIP_LIVE_CHECK=1: all 4 local card gates passed (0 live Hub calls made).")
    raise SystemExit(0)

from huggingface_hub import CommitOperationAdd, HfApi, hf_hub_download

api = HfApi()
who = api.whoami().get("name", "")
if who != "ahrazzle":
    raise SystemExit(f"ERROR: expected HF user 'ahrazzle', got {who!r}")
print(f"HF_AUTH_PASS: {who}")

# Guardrail: confirm excluded wave2 repo remains private=True and is never touched.
ex_info = api.repo_info(EXCLUDED_PRIVATE_REPO[1], repo_type=EXCLUDED_PRIVATE_REPO[0])
if not ex_info.private:
    raise SystemExit(f"ERROR: excluded staging repo {EXCLUDED_PRIVATE_REPO[1]} is NOT private!")
print(f"EXCLUDED_WAVE2_GUARD_PASS: {EXCLUDED_PRIVATE_REPO[1]} private=True sha={ex_info.sha[:12]} (UNTOUCHED)")

with tempfile.TemporaryDirectory(prefix="halo_hf_card_sync_") as tmpdir:
    tmp_path = Path(tmpdir)
    for spec, card_raw, notice_raw in validated:
        rtype = spec["repo_type"]
        rid = spec["repo_id"]
        info = api.repo_info(rid, repo_type=rtype)
        if not info.private:
            raise SystemExit(f"ERROR: refusing to touch non-private repo {rid} (private={info.private})")
        print(f"\n--- {rtype}: {rid} (live private=True, head={info.sha}) ---")

        sums_local = Path(hf_hub_download(repo_id=rid, filename="SHA256SUMS", repo_type=rtype, local_dir=tmp_path / rid.replace("/", "_")))
        rcpt_local = Path(hf_hub_download(repo_id=rid, filename="verification_receipt.json", repo_type=rtype, local_dir=tmp_path / rid.replace("/", "_")))

        # Parse existing SHA256SUMS
        sums_map: dict[str, str] = {}
        for line in sums_local.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            digest, fname = line.split("  ", 1)
            sums_map[fname] = digest

        # Verify immutable weights/data digests before touching anything
        if rtype == "model":
            if sums_map.get("adapter_model.safetensors") != spec["expected_weights_sha"]:
                raise SystemExit(f"ERROR: live adapter_model.safetensors SHA mismatch in {rid}")
        else:
            for fn, expected_sha in spec["expected_data_shas"].items():
                if sums_map.get(fn) != expected_sha:
                    raise SystemExit(f"ERROR: live {fn} SHA mismatch in {rid}")

        # Update SHA256SUMS entries deterministically
        sums_map["README.md"] = sha256_bytes(card_raw)
        if notice_raw is not None:
            sums_map["NOTICE_UPSTREAM_LICENSE.txt"] = sha256_bytes(notice_raw)
        new_sums_text = "".join(f"{sums_map[k]}  {k}\n" for k in sorted(sums_map))
        new_sums_raw = new_sums_text.encode("utf-8")

        # Update verification_receipt.json atomically and re-seal canonical payload_sha256
        rcpt = json.loads(rcpt_local.read_text(encoding="utf-8"))
        file_sha = dict(rcpt.get("file_sha256", {}))
        for k, v in sums_map.items():
            file_sha[k] = v
        file_sha["SHA256SUMS"] = sha256_bytes(new_sums_raw)
        rcpt["file_sha256"] = dict(sorted(file_sha.items()))

        size_key = "file_bytes" if "file_bytes" in rcpt else "file_sizes_bytes"
        file_sizes = dict(rcpt.get(size_key, {}))
        file_sizes["README.md"] = len(card_raw)
        if notice_raw is not None:
            file_sizes["NOTICE_UPSTREAM_LICENSE.txt"] = len(notice_raw)
        file_sizes["SHA256SUMS"] = len(new_sums_raw)
        rcpt[size_key] = dict(sorted(file_sizes.items()))

        rcpt.pop("payload_sha256", None)
        rcpt["payload_sha256"] = sha256_bytes(canonical_json_bytes(rcpt))
        new_rcpt_raw = (json.dumps(rcpt, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")

        print(f"  README.md: sha256={sums_map['README.md'][:16]} ({len(card_raw)} B)")
        if notice_raw is not None:
            print(f"  NOTICE_UPSTREAM_LICENSE.txt: sha256={sums_map['NOTICE_UPSTREAM_LICENSE.txt'][:16]} ({len(notice_raw)} B)")
        print(f"  SHA256SUMS: sha256={file_sha['SHA256SUMS'][:16]} ({len(new_sums_raw)} B)")
        print(f"  verification_receipt.json: payload_sha256={rcpt['payload_sha256'][:16]} ({len(new_rcpt_raw)} B)")

        if mode == "dry-run":
            print("  ACTION: DRY-RUN ONLY (0 live Hub writes)")
            continue

        ops = [
            CommitOperationAdd(path_in_repo="README.md", path_or_fileobj=card_raw),
            CommitOperationAdd(path_in_repo="SHA256SUMS", path_or_fileobj=new_sums_raw),
            CommitOperationAdd(path_in_repo="verification_receipt.json", path_or_fileobj=new_rcpt_raw),
        ]
        if notice_raw is not None:
            ops.append(CommitOperationAdd(path_in_repo="NOTICE_UPSTREAM_LICENSE.txt", path_or_fileobj=notice_raw))

        commit = api.create_commit(
            repo_id=rid,
            repo_type=rtype,
            operations=ops,
            commit_message=spec["commit_message"],
        )
        post_info = api.repo_info(rid, repo_type=rtype)
        if not post_info.private:
            raise SystemExit(f"ERROR: post-commit visibility check failed for {rid}!")
        print(f"  COMMITTED (private=True verified): {commit.oid} ({commit.commit_url})")

print("\nALL_4_PRIVATE_HF_CARDS_VERIFIED=PASS" + (" (DRY_RUN)" if mode == "dry-run" else " (EXECUTED)"))
PY
