#!/usr/bin/env bash
set -euo pipefail

# Fail-closed local preview & deploy helper for the HALO static Hugging Face Space writeup.
# - Defaults strictly to --dry-run (validates headers, HTML/Markdown integrity, and 0 leaks; 0 live deploys).
# - --preview serves index.html locally on 127.0.0.1:8765 for visual review.
# - Live Space creation/upload requires explicit PI sign-off flags:
#     --deploy-private --confirm-pi-signoff   (creates/updates private=True Space)
#     --deploy-public  --confirm-public-flip  (ONLY after PI approves public cutover)

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
SPACE_REPO="${SPACE_REPO:-ahrazzle/halo-orthtriad-writeup}"
PORT="${PORT:-8765}"
PYTHON_BIN="${PYTHON_BIN:-$HOME/.venvs/aletheia-gpu/bin/python3}"
if [[ ! -x "$PYTHON_BIN" ]]; then
  PYTHON_BIN="$(command -v python3)"
fi

MODE="dry-run"
CONFIRM_PRIVATE=0
CONFIRM_PUBLIC=0

usage() {
  cat <<'EOF'
Usage:
  deploy_space.sh [--dry-run]
  deploy_space.sh --preview [--port 8765]
  deploy_space.sh --deploy-private --confirm-pi-signoff [--repo ahrazzle/halo-orthtriad-writeup]
  deploy_space.sh --deploy-public  --confirm-public-flip [--repo ahrazzle/halo-orthtriad-writeup]
EOF
  exit 2
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run) MODE="dry-run"; shift ;;
    --preview) MODE="preview"; shift ;;
    --deploy-private) MODE="deploy-private"; shift ;;
    --deploy-public) MODE="deploy-public"; shift ;;
    --confirm-pi-signoff) CONFIRM_PRIVATE=1; shift ;;
    --confirm-public-flip) CONFIRM_PUBLIC=1; shift ;;
    --repo) [[ $# -ge 2 ]] || usage; SPACE_REPO="$2"; shift 2 ;;
    --port) [[ $# -ge 2 ]] || usage; PORT="$2"; shift 2 ;;
    -h|--help) usage ;;
    *) echo "ERROR: unknown argument: $1" >&2; usage ;;
  esac
done

if [[ "$MODE" == "deploy-private" && "$CONFIRM_PRIVATE" -ne 1 ]]; then
  echo "ERROR: refusing private Space deploy without --confirm-pi-signoff" >&2
  exit 2
fi
if [[ "$MODE" == "deploy-public" && "$CONFIRM_PUBLIC" -ne 1 ]]; then
  echo "ERROR: refusing PUBLIC Space deploy without --confirm-public-flip (PI sign-off required)" >&2
  exit 2
fi

PYTHONDONTWRITEBYTECODE=1 "$PYTHON_BIN" -I -B - "$SCRIPT_DIR" "$SPACE_REPO" <<'PY'
import hashlib
import re
import sys
from pathlib import Path

stage_dir = Path(sys.argv[1])
space_repo = sys.argv[2]

if not re.match(r"^ahrazzle/[A-Za-z0-9][A-Za-z0-9._-]{1,95}$", space_repo):
    raise SystemExit(f"ERROR: invalid space repo id: {space_repo!r}")

required_files = ["README.md", "index.html"]
energy_disclaimer = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)
rx_internal = re.compile(
    r"(?:(?i:\btrack[-_ ]s\d+[a-z0-9_-]*\b)"
    r"|\bEXP-Q\d+[A-Za-z0-9_-]*\b"
    r"|\bKG-[A-Z0-9][A-Z0-9_-]*\b"
    r"|\bSOP-\d+[A-Za-z0-9-]*\b"
    r"|\bCS-\d+[A-Za-z0-9-]*\b"
    r"|\bAUDIT-(?:S\d+|\d+)[A-Za-z0-9._-]*\b"
    r"|\bWave-\d+\b"
    r"|\bCLAIMS-RULING\b"
    r"|expedition/track-"
    r"|Projects/expedition"
    r"|(?<![/A-Za-z0-9_])#[345]\d{3}\b)"
)
rx_secret_or_path = re.compile(
    r"(?:/home/|/Users/|hf_[A-Za-z0-9]{20}|ghp_[A-Za-z0-9]{20}|gho_[A-Za-z0-9]{20}|github_pat_[A-Za-z0-9_]{20}|sk-[A-Za-z0-9]{20}|AKIA[0-9A-Z]{16})"
)
rx_vendor = re.compile(
    r"(?i:\b(?:anthropic|claude(?:[-_ ]?\d|\b)|antigravity|gemini-[34]-(?:neon|carbon|hydrogen|argon)|mistral-large-\d|qwen4-max)\b)"
)

for fname in required_files:
    p = stage_dir / fname
    if not p.is_file() or p.is_symlink():
        raise SystemExit(f"ERROR: missing regular file {p}")
    raw = p.read_bytes()
    if b"\r" in raw:
        raise SystemExit(f"ERROR: CRLF detected in {fname}")
    text = raw.decode("utf-8")
    for label, rx in (("secret_or_path", rx_secret_or_path), ("internal_id", rx_internal), ("vendor", rx_vendor)):
        m = rx.search(text)
        if m is not None:
            raise SystemExit(f"ERROR: {label} leak in {fname}: {m.group(0)!r}")
    if "Team lead: @ahrazzle" not in text:
        raise SystemExit(f"ERROR: {fname} missing exact 'Team lead: @ahrazzle'")
    if "Platforms used" not in text:
        raise SystemExit(f"ERROR: {fname} missing 'Platforms used' section")
    if energy_disclaimer not in text:
        raise SystemExit(f"ERROR: {fname} missing verbatim Energy disclaimer")
    if fname == "README.md":
        if "sdk: static" not in text or "app_file: index.html" not in text:
            raise SystemExit("ERROR: README.md missing HF Static Space YAML keys (sdk: static, app_file: index.html)")
        if "## Platforms used" not in text:
            raise SystemExit("ERROR: README.md missing exact '## Platforms used' heading")
    if fname == "index.html":
        if "<h2>Platforms used</h2>" not in text:
            raise SystemExit("ERROR: index.html missing '<h2>Platforms used</h2>'")
        if re.search(r"https?://(?:cdn|fonts\.googleapis|unpkg|cdnjs)", text, re.I):
            raise SystemExit("ERROR: index.html must remain zero-CDN self-contained")
    digest = hashlib.sha256(raw).hexdigest()
    print(f"SPACE_GATE_PASS: {fname} ({len(raw)} B, sha256={digest})")
PY

if [[ "$MODE" == "dry-run" ]]; then
  echo "DRY_RUN_PASS: static HF Space stage verified for $SPACE_REPO (0 live Hub calls made)."
  exit 0
fi

if [[ "$MODE" == "preview" ]]; then
  echo "Serving $SCRIPT_DIR at http://127.0.0.1:${PORT}/ (Ctrl-C to stop)..."
  exec "$PYTHON_BIN" -B -m http.server "$PORT" --bind 127.0.0.1 --directory "$SCRIPT_DIR"
fi

PRIVATE_FLAG="true"
if [[ "$MODE" == "deploy-public" ]]; then
  PRIVATE_FLAG="false"
fi

PYTHONDONTWRITEBYTECODE=1 "$PYTHON_BIN" -I -B - "$SCRIPT_DIR" "$SPACE_REPO" "$PRIVATE_FLAG" <<'PY'
import sys
from pathlib import Path
from huggingface_hub import CommitOperationAdd, HfApi

stage_dir = Path(sys.argv[1])
space_repo = sys.argv[2]
is_private = sys.argv[3] == "true"

api = HfApi()
who = api.whoami().get("name", "")
if who != "ahrazzle":
    raise SystemExit(f"ERROR: expected HF user 'ahrazzle', got {who!r}")

api.create_repo(
    repo_id=space_repo,
    repo_type="space",
    space_sdk="static",
    private=is_private,
    exist_ok=True,
)
ops = [
    CommitOperationAdd(path_in_repo="README.md", path_or_fileobj=(stage_dir / "README.md").read_bytes()),
    CommitOperationAdd(path_in_repo="index.html", path_or_fileobj=(stage_dir / "index.html").read_bytes()),
]
commit = api.create_commit(
    repo_id=space_repo,
    repo_type="space",
    operations=ops,
    commit_message="Deploy verified static HALO OrthTriad writeup Space",
)
info = api.repo_info(space_repo, repo_type="space")
print(f"DEPLOYED_SPACE: https://huggingface.co/spaces/{space_repo} private={info.private} oid={commit.oid}")
PY
