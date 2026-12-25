"""Branding and asset paths for the bundled Neutrino-2 runtime (Apple silicon and NVIDIA GPUs)."""
from __future__ import annotations

import os
import platform
import sys
from pathlib import Path
from typing import Optional

from fermion._brand import BRAND, NEUTRINO2_DRAFT_MODEL_ID, NEUTRINO2_MODEL_ID, VERSION

BRAND_NAME = "Fermion Studio"
BRAND_SHORT = "Fermion"
BRAND_MONOGRAM = "FR"
ORG_NAME = "Fermion Research"
MODEL_NAME = "Neutrino-2"
MODEL_ID = "neutrino-2"
CLI_NAME = BRAND

DEFAULT_HOST = "127.0.0.1"
DEFAULT_PORT = 8000
LOCAL_API_KEY = "fermion-local"

HF_MODEL_REPO = NEUTRINO2_MODEL_ID
HF_DRAFT_REPO = NEUTRINO2_DRAFT_MODEL_ID

# Runtime state & prefix cache directory
_ENV_FERMION_HOME = os.environ.get("FERMION_HOME", "").strip()
FERMION_HOME = Path(_ENV_FERMION_HOME).expanduser() if _ENV_FERMION_HOME else (Path.home() / ".fermion")
MODELS_DIR = FERMION_HOME / "models"
STATE_DIR = FERMION_HOME / "studio"
PREFIX_CACHE_DIR = STATE_DIR / "prefix_cache"
PID_FILE = STATE_DIR / "server.pid"
META_FILE = STATE_DIR / "server.json"
LOG_FILE = STATE_DIR / "server.log"

# Package-bundled binary-only native assets
PACKAGE_DIR = Path(__file__).resolve().parent
NATIVE_DIR = PACKAGE_DIR / "native"
DYLIB_PATH = NATIVE_DIR / "libfermion_n2.dylib"
METALLIB_PATH = NATIVE_DIR / "fermion_n2.metallib"
SHA256SUMS_PATH = NATIVE_DIR / "SHA256SUMS.txt"
TOKENIZER_DIR = PACKAGE_DIR / "tokenizer"
STUDIO_HTML_PATH = PACKAGE_DIR / "ui" / "studio.html"

_CHIP_CACHE: Optional[str] = None


def detect_chip_name() -> str:
    """Fast (~5ms) Apple Silicon chip detection with safe fallback."""
    global _CHIP_CACHE
    if _CHIP_CACHE is not None:
        return _CHIP_CACHE
    override = os.environ.get("FERMION_CHIP_NAME", "").strip()
    if override:
        _CHIP_CACHE = override
        return _CHIP_CACHE
    if sys.platform == "darwin":
        try:
            import subprocess

            sysctl_bin = "/usr/sbin/sysctl" if os.path.exists("/usr/sbin/sysctl") else "sysctl"
            out = subprocess.check_output(
                [sysctl_bin, "-n", "machdep.cpu.brand_string"],
                stderr=subprocess.DEVNULL,
                text=True,
                timeout=1.5,
            ).strip()
            if out:
                _CHIP_CACHE = out
                return _CHIP_CACHE
        except Exception:
            pass
    _CHIP_CACHE = "Apple Silicon"
    return _CHIP_CACHE


TUI_ICON = "⚡"
TUI_GOODBYE = f"Goodbye! {TUI_ICON}"

# Where the model runs, for its own identity line: the Mac text is unchanged from earlier releases.
_IS_MAC_ARM = sys.platform == "darwin" and platform.machine().lower() == "arm64"
RUNS_ON = "natively on Apple Silicon" if _IS_MAC_ARM else "locally on this machine's NVIDIA GPU"

CHAT_SYSTEM_PROMPT = (
    f"You are {MODEL_NAME}, a model by {ORG_NAME}. "
    f"You run {RUNS_ON}. "
    "Be helpful, clear, and concise. "
    "For casual greetings like 'hi' or 'hello', reply warmly and briefly without reciting your bio. "
    f"When asked who you are, who created you or what model you are based on, clearly state that you are {MODEL_NAME} "
    f"by {ORG_NAME}, running locally on this machine. "
    "When asked what you can do, list your practical capabilities concisely without repeating your introduction."
)

AGENT_IDENTITY_PROMPT = (
    f"You are {MODEL_NAME}, a model by {ORG_NAME}. "
    f"You run {RUNS_ON}. "
    "You are helpful, accurate, and direct. You help users answer questions, read and edit code, "
    "analyze files, run local shell commands, and complete technical tasks using your tools."
)
