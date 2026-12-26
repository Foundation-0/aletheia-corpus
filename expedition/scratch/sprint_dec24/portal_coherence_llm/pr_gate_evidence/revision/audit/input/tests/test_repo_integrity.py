"""Repository integrity, zero-leak, zero-legacy-tau-default, and CLI verification tests."""

from __future__ import annotations

import json
from pathlib import Path
import re

from coherence_llm.cli import main as cli_main

REPO_ROOT = Path(__file__).resolve().parents[1]

LEAK_RE = re.compile(
    r"[REDACTED_SECRET:macos_users_path]|oneirocom|wayfaring|"
    r"AIza[0-9A-Za-z\-_]{35}|sk-[A-Za-z0-9]{20,}|ghp_[A-Za-z0-9]{36}|"
    r"argos-434718|433129544286|iam\.gserviceaccount\.com|"
    r"DO NOT PUBLISH|NOVELTY_MAP|provisional-filing|\(FILED\)|"
    r"NDA access|INTERNAL HOLD"
)


def test_audited_artifacts_and_jsons_intact() -> None:
    audits = sorted((REPO_ROOT / "audits").glob("OPUS_PASS*.md"))
    assert len(audits) >= 4
    for a in audits:
        assert a.stat().st_size > 1000

    gates = sorted((REPO_ROOT / "gates").glob("gate*.py"))
    assert len(gates) >= 20

    jsons = sorted((REPO_ROOT / "results").glob("gate*.json"))
    assert len(jsons) >= 20
    for jf in jsons:
        data = json.loads(jf.read_text())
        assert isinstance(data, (dict, list)) and len(data) > 0


def test_zero_legacy_tau_in_public_package() -> None:
    """The demoted April 2026 tau = 0.96 / sqrt(d) rule must never appear in coherence_llm/."""
    tau_re = re.compile(r"0\.96\s*/\s*(?:math\.|torch\.|np\.)?sqrt")
    for p in (REPO_ROOT / "coherence_llm").rglob("*.py"):
        assert tau_re.search(p.read_text()) is None, f"Found retired tau formula in {p}"


def test_zero_secrets_or_private_leaks_in_public_tree() -> None:
    text_exts = {".md", ".py", ".yaml", ".yml", ".toml", ".json", ".cff", ".rs"}
    for p in REPO_ROOT.rglob("*"):
        if not p.is_file() or p.suffix.lower() not in text_exts:
            continue
        if any(part in {".git", "target", ".venv", "__pycache__", ".pytest_cache", "legacy"} for part in p.parts):
            continue
        if p.name == "test_repo_integrity.py":
            continue
        m = LEAK_RE.search(p.read_text(errors="ignore"))
        assert m is None, f"Disallowed token {m.group(0)!r} in {p.relative_to(REPO_ROOT)}"


def test_cli_verify_passes() -> None:
    assert cli_main(["verify"]) == 0
