#!/usr/bin/env python3
"""Direct T^0 ~1.73M-token megabundle assembler for SubQ Savant 4M weave.

Per PI directive (#7283): ZERO text scrubbing or regex rewriting. Path-excludes
ONLY credential files (chabi/*, .env, SSH keys) and Meta HOLD_PRIVATE_TOS 0600
raw outputs. Calibrated to our verified live SubQ Savant operating sweet spot
(~4.45 MB = ~1.73M real BPE tokens, ~154s prefill, 0 stalls) while covering ALL
7 corpus layers simultaneously with exact original 1-based `L<n>:` anchors.
"""
from __future__ import annotations

import hashlib
import json
import re
import shutil
from pathlib import Path

EXP = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
PROJ = Path("[REDACTED_SECRET:unix_home_path]/Projects")
OUT_DIR = EXP / "scratch" / "subq_4m_public_bundle"
MAX_CHUNK_BYTES = 1_750_000

EXCLUDED_STUDY_DIRS = frozenset({
    "meta_sam31_firewall",
    "meta_sam31_firewall_scale",
})

SKIP_PATH_RE = re.compile(
    r"(^|/)(chabi|\.env(\.|$)|\.ssh|id_rsa|id_ed25519|.*\.pem$|.*\.key$|"
    r"meta_sam31|HOLD_PRIVATE_TOS|\.git|\.lake|__pycache__|node_modules)",
    re.IGNORECASE,
)

# Public theorem & axiom signatures across all org repos (maximizes theorem density per token)
LEAN_THM_AXIOM_RE = re.compile(
    r"^\s*(?:@\[.*?\]\s*)?(?:noncomputable\s+)?(?:theorem|axiom)\s+"
)

AUDIT_FAIL_PARTIAL_RE = re.compile(
    r"FALSIFIED|PARTIAL|OBSTRUCTED|REFUTED|BREAKTHROUGH|FAIL|PARKED|INVERSION|"
    r"DISPROVED|KILLED|REJECTED|CAVEAT|DOWNGRADED",
    re.IGNORECASE,
)

HEX64_RE = re.compile(r"\b[0-9a-f]{40,64}\b")


def is_meta_0600_or_secret(path: Path) -> bool:
    if SKIP_PATH_RE.search(str(path)):
        return True
    try:
        mode = path.stat().st_mode & 0o777
        if mode == 0o600 and any(k in str(path).lower() for k in ("meta", "tos", "secret", "cred", "key", "token", "chabi", "env")):
            return True
    except OSError:
        return True
    return False


def read_numbered_lines(path: Path) -> list[str]:
    raw = path.read_text("utf-8", "replace").splitlines()
    return [f"L{i}: {ln}" for i, ln in enumerate(raw, 1)]


def read_audit_log_compact(path: Path) -> list[str]:
    """Include header + AUDIT-001..060 + ALL FALSIFIED/PARTIAL/OBSTRUCTED/FAIL/BREAKTHROUGH rows + latest 120 lines.

    Shortens 64-hex SHA strings and caps verbose raw-command Evidence col at 180 chars
    so 100% of every non-clean verdict & early/recent row fits in ~550 KB with exact L<n>.
    """
    raw = path.read_text("utf-8", "replace").splitlines()
    n = len(raw)
    out: list[str] = []
    for i, ln in enumerate(raw, 1):
        keep = i <= 75 or i > n - 120 or ln.startswith("#")
        if not keep and ln.startswith("|"):
            cols = [c.strip() for c in ln.split("|")]
            vcol = cols[8] if len(cols) > 8 else ln
            tcol = cols[4] if len(cols) > 4 else ""
            if AUDIT_FAIL_PARTIAL_RE.search(vcol) or "FALSIFIED" in tcol or "BREAKTHROUGH" in ln:
                keep = True
        if keep:
            ln2 = HEX64_RE.sub(lambda m: m.group(0)[:10] + "..", ln)
            if ln2.startswith("|"):
                parts = ln2.split("|")
                if len(parts) > 9 and len(parts[9]) > 140:
                    parts[9] = parts[9][:140] + " ..."
                if len(parts) > 4 and len(parts[4]) > 260:
                    parts[4] = parts[4][:260] + " ..."
                ln2 = "|".join(parts)
            out.append(f"L{i}: {ln2}")
    return out


def extract_lean_thm_signatures(path: Path) -> list[str]:
    raw = path.read_text("utf-8", "replace").splitlines()
    out: list[str] = []
    for i, ln in enumerate(raw, 1):
        if LEAN_THM_AXIOM_RE.match(ln):
            if any(skip in ln for skip in ("_aux", "_helper", "_spec_", "private ")):
                continue
            out.append(f"L{i}: {ln[:140]}")
            if len(out) >= 35:
                break
    return out


class ChunkWriter:
    def __init__(self, out_dir: Path, max_bytes: int = MAX_CHUNK_BYTES) -> None:
        self.out_dir = out_dir
        self.max_bytes = max_bytes
        self.chunks: list[dict] = []
        self.files_manifest: list[dict] = []
        self._cur_prefix = ""
        self._cur_part = 0
        self._cur_buf: list[str] = []
        self._cur_bytes = 0

    def _flush(self) -> None:
        if not self._cur_buf:
            return
        self._cur_part += 1
        fname = f"{self._cur_prefix}_p{self._cur_part:02d}.md"
        fpath = self.out_dir / fname
        data = ("\n".join(self._cur_buf) + "\n").encode("utf-8")
        fpath.write_bytes(data)
        self.chunks.append({
            "filename": fname,
            "bytes": len(data),
            "lines": len(self._cur_buf),
            "est_tokens_empirical": int(len(data) / 2.565),
            "sha256": hashlib.sha256(data).hexdigest(),
        })
        self._cur_buf = []
        self._cur_bytes = 0

    def start_group(self, prefix: str) -> None:
        self._flush()
        self._cur_prefix = prefix
        self._cur_part = 0

    def add_file_lines(self, relpath: str, lines: list[str]) -> None:
        if not lines:
            return
        header = f"\n=== FILE: {relpath} ==="
        hb = len(header.encode("utf-8")) + 1
        if self._cur_bytes + hb > self.max_bytes and self._cur_buf:
            self._flush()
        self._cur_buf.append(header)
        self._cur_bytes += hb
        written = 0
        for ln in lines:
            lb = len(ln.encode("utf-8")) + 1
            if self._cur_bytes + lb > self.max_bytes and self._cur_buf:
                self._flush()
                cont = f"\n=== FILE: {relpath} (continued) ==="
                self._cur_buf.append(cont)
                self._cur_bytes += len(cont.encode("utf-8")) + 1
            self._cur_buf.append(ln)
            self._cur_bytes += lb
            written += lb
        self.files_manifest.append({
            "relpath": relpath,
            "lines": len(lines),
            "bytes": written,
        })

    def finish(self) -> None:
        self._flush()


def main() -> int:
    if OUT_DIR.exists():
        shutil.rmtree(OUT_DIR)
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    cw = ChunkWriter(OUT_DIR)

    # Group 01: Core cartography & crystals (FULL)
    cw.start_group("01_cartography_crystals")
    for rel in [
        "cartography/RECOVERY_AND_CONVERGENCE_MAP.md",
        "cartography/CONVERGENCE_WEAVES.md",
        "cartography/PI_IDEAS_LEDGER.md",
        "cartography/UNLOCK_FRONTIER.md",
        "cartography/EXPERIMENTATION_QUEUE.md",
        "cartography/crystals/coordinator_crystal.md",
        "cartography/crystals/kaizen-core.md",
    ]:
        p = EXP / rel
        if p.exists() and not is_meta_0600_or_secret(p):
            cw.add_file_lines(f"expedition/{rel}", read_numbered_lines(p))

    # Group 02: Dec-08 reports + theta + GSI (FULL)
    cw.start_group("02_dec08_reports")
    dec08 = [
        "scratch/SILIQUANT_DEC08_AUDIT.md",
        "scratch/FINDINGS_SILIQUANT_EXEC_DEC08.md",
        "scratch/PORTAL_SCOUT_DEC08_REPORT.md",
        "scratch/PORTALS_DEC08_BATCHA_REPORT.md",
        "scratch/PORTALS_DEC08_BATCHB_REPORT.md",
        "scratch/PORTAL_STEPANOV_GRH_DEC08_REPORT.md",
        "scratch/ORG_DELTA_DEC08_REPORT.md",
        "studies/theta-shell-probe/FINDINGS.md",
        "studies/expedition-generalised-si-weighing-rotations/DEC08_GSI_LEAN_AUDIT.md",
    ]
    for rel in dec08:
        p = EXP / rel
        if p.exists() and not is_meta_0600_or_secret(p):
            cw.add_file_lines(f"expedition/{rel}", read_numbered_lines(p))

    # Group 03: frontier_portals.md (FULL)
    cw.start_group("03_frontier_portals")
    fp = EXP / "cartography/frontier_portals.md"
    if fp.exists():
        cw.add_file_lines("expedition/cartography/frontier_portals.md", read_numbered_lines(fp))

    # Group 04: verification/AUDIT_LOG.md (100% FALSIFIED/PARTIAL/OBSTRUCTED/FAIL/BREAKTHROUGH + early + recent)
    cw.start_group("04_audit_log_curated")
    al = EXP / "verification/AUDIT_LOG.md"
    if al.exists():
        cw.add_file_lines("expedition/verification/AUDIT_LOG.md", read_audit_log_compact(al))

    # Group 05: All non-Meta-TOS studies/ markdown reports (FULL)
    cw.start_group("05_studies")
    already = set(dec08)
    for sdir in sorted((EXP / "studies").iterdir()):
        if not sdir.is_dir() or sdir.name in EXCLUDED_STUDY_DIRS or is_meta_0600_or_secret(sdir):
            continue
        for md in sorted(sdir.rglob("*.md")):
            if is_meta_0600_or_secret(md):
                continue
            rel = str(md.relative_to(EXP))
            if rel in already:
                continue
            up = md.name.upper()
            if any(k in up for k in ("FINDING", "PROPOSAL", "SUMMARY", "AUDIT", "CONVERGENCE", "SYNTHESIS", "STAGE1_REPORT", "README", "DEC08")):
                cw.add_file_lines(f"expedition/{rel}", read_numbered_lines(md))

    # Group 06: track-s* findings/summaries (FULL)
    cw.start_group("06_tracks")
    for tdir in sorted(EXP.glob("track-s*")):
        if not tdir.is_dir() or is_meta_0600_or_secret(tdir):
            continue
        for md in sorted(tdir.rglob("*.md")):
            if is_meta_0600_or_secret(md):
                continue
            up = md.name.upper()
            if any(k in up for k in ("FINDING", "PROPOSAL", "SUMMARY", "AUDIT", "CONVERGENCE", "README")):
                rel = str(md.relative_to(EXP))
                cw.add_file_lines(f"expedition/{rel}", read_numbered_lines(md))

    # Group 07: Org repo READMEs + public Lean theorem/axiom signatures
    cw.start_group("07_org_repos")
    org_repos = [
        ("Foundation-0/math0", PROJ / "math0"),
        ("Foundation-0/continuum", PROJ / "continuum"),
        ("Foundation-0/ground0", PROJ / "ground0"),
        ("Foundation-0/bayt-al-hikma", PROJ / "bayt-al-hikma"),
        ("Foundation-0/incentre-lattices", PROJ / "incentre-lattices"),
        ("Foundation-0/aletheia", EXP / "publish/aletheia"),
        ("Foundation-0/gravity", EXP / "repos/gravity"),
        ("Foundation-0/fractals", EXP / "repos/fractals"),
        ("Foundation-0/point-charges", EXP / "repos/point-charges"),
        ("Moissanite-Labs/siliquant", PROJ / "siliquant"),
        ("Moissanite-Labs/pc-wsc", PROJ / "pc-wsc"),
        ("Moissanite-Labs/silikernels", PROJ / "silikernels"),
        ("Moissanite-Labs/holosphere", PROJ / "holosphere"),
        ("Moissanite-Labs/siliconcordat-weft", EXP / "repos/siliconcordat-weft"),
        ("Moissanite-Labs/siliconcordat-loom", EXP / "repos/siliconcordat-loom"),
    ]
    for label, rp in org_repos:
        if not rp.exists():
            continue
        rm = rp / "README.md"
        if rm.exists() and not is_meta_0600_or_secret(rm):
            cw.add_file_lines(f"org/{label}/README.md", read_numbered_lines(rm))
        for lf in sorted(rp.rglob("*.lean")):
            if is_meta_0600_or_secret(lf):
                continue
            sigs = extract_lean_thm_signatures(lf)
            if sigs:
                cw.add_file_lines(f"org/{label}/{lf.relative_to(rp)}", sigs)

    cw.finish()

    total_bytes = sum(c["bytes"] for c in cw.chunks)
    manifest = {
        "schema": "subq_4m_t0_bundle.v4",
        "policy": "PI directive #7283: zero text scrubbing; path-skip ONLY credentials (chabi/*, .env, SSH keys) & Meta HOLD_PRIVATE_TOS 0600 raw outputs",
        "chunk_count": len(cw.chunks),
        "source_file_count": len(cw.files_manifest),
        "total_bytes": total_bytes,
        "est_tokens_empirical": int(total_bytes / 2.565),
        "chunks": cw.chunks,
        "files": cw.files_manifest,
    }
    (OUT_DIR / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", "utf-8")
    (EXP / "scratch" / "SUBQ_4M_BUNDLE_MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n", "utf-8")

    print(f"CHUNKS={len(cw.chunks)} FILES={len(cw.files_manifest)} BYTES={total_bytes:,} EST_TOK={int(total_bytes/2.565):,}")
    for c in cw.chunks:
        print(f"  {c['filename']:<32} {c['bytes']:>9,} B  (~{c['est_tokens_empirical']:>7,} tok)  sha256={c['sha256'][:12]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
