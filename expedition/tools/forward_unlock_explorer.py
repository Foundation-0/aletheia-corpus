#!/usr/bin/env python3
"""SOP-22 / CS-31 Recursive Forward-Unlock Horizon Explorer.

Pure Python 3 stdlib, pure-Q (int / fractions.Fraction):
  - Zero IEEE-754 float literals or float() conversions
  - Zero ast.Div (/) nodes anywhere in source
  - Zero bare assert statements
  - O_NOFOLLOW + regular-file + st_nlink==1 fail-closed I/O
  - Deterministic bit-identical parity across `-I -B`, `-I -O -B`, `-I -B -W error`

Couples read-only to Track S178 (`epistemic_convergence_engine.py`, 975
`OPERATOR_CARD_V1` cards) plus live pinned Wave-22 winner cards (`S175d`,
`S177`, `S178`) when present on disk, and performs cycle-safe recursive
depth-1 -> depth-2 `U-1..U-5` unlock graph expansion with:
  - U-1: Compositional multiply (A o B)
  - U-2: Parameter-free invariant generalization
  - U-3: Crossover-horizon N* regime break / CS-09 <-> CS-Galactic duality
  - U-4: Reverse/dual LOCK x KEY unlock + SOP-16 historical corpus cross-check
  - U-5: Recursive depth-2 expansion (S -> M -> D) with transitive Law-5 guard

All candidate unlock paths are filtered by Law-5 anti-smuggling, paired with a
falsifiable Stage-1 kill gate, cross-checked against S178 convergences and
SOP-16 anchors, and ranked by exact pure-Q Smith EV/cost priority (Track S177).
"""
from __future__ import annotations

import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
from typing import Any, Mapping, Sequence


SCHEMA_UNLOCK_TREE = "aletheia.sop22.forward_unlock_tree.v1"
SCHEMA_SELF_TEST = "aletheia.sop22.forward_unlock_explorer.self_test.v1"

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
S178_REL = Path("track-s178-convergence-engine-s1").joinpath("epistemic_convergence_engine.py")
S178_VERDICT_REL = Path("track-s178-convergence-engine-s1").joinpath("STAGE1_VERDICT.json")
DEFAULT_OUT_MD_REL = Path("cartography").joinpath("UNLOCK_FRONTIER.md")
DEFAULT_OUT_JSON_REL = Path("cartography").joinpath("UNLOCK_TREE.json")

MAX_INT_BITS = 3321
MAX_JSON_DEPTH = 64
MAX_READ_BYTES = 64 * 1024 * 1024

UNLOCK_CLASSES: tuple[str, ...] = ("U-1", "U-2", "U-3", "U-4", "U-5")
UNLOCK_CLASS_NAMES: dict[str, str] = {
    "U-1": "COMPOSITIONAL_MULTIPLY",
    "U-2": "PARAMETER_FREE_GENERALIZATION",
    "U-3": "CROSSOVER_HORIZON_NSTAR",
    "U-4": "DUAL_LOCK_KEY_UNLOCK",
    "U-5": "RECURSIVE_DEPTH2_EXPANSION",
}

WAVE22_DEFAULT_SEEDS: tuple[str, ...] = (
    "track:S168",
    "track:S175d",
    "track:S171",
    "track:S172",
    "track:S173",
    "track:S174",
    "track:S176",
    "track:S177",
    "track:S178",
    "track:S179",
    "track:S180c",
    "track:S181",
    "track:S182",
    "track:S183b",
    "track:S184",
    "track:S184b",
    "portal:P212",
)

SEED_ALIASES: dict[str, str] = {
    "s168": "track:S168",
    "s175d": "track:S175d",
    "s171": "track:S171",
    "s172": "track:S172",
    "s173": "track:S173",
    "s174": "track:S174",
    "s176": "track:S176",
    "s177": "track:S177",
    "s178": "track:S178",
    "s179": "track:S179",
    "s180c": "track:S180c",
    "s181": "track:S181",
    "s182": "track:S182",
    "s183b": "track:S183b",
    "s184": "track:S184",
    "s184b": "track:S184b",
    "p212": "portal:P212",
}

STATUS_PROB_Q: dict[str, Fraction] = {
    "VERIFIED_EXACT": Fraction(9, 10),
    "VERIFIED_SAMPLED": Fraction(4, 5),
    "HISTORICAL_PRIMARY": Fraction(17, 20),
    "OBSTRUCTION_CS06": Fraction(7, 10),
    "CANDIDATE_STAGE0": Fraction(1, 2),
    "FALSIFIED_KILL": Fraction(1, 5),
}

PILLAR_STAGE1_COST_Q: dict[str, Fraction] = {
    "pure_math_formal": Fraction(1, 1),
    "verification_swarm": Fraction(1, 1),
    "historical_heritage": Fraction(1, 1),
    "physical_engineering": Fraction(3, 2),
    "bio_connectome": Fraction(3, 2),
    "architecture_silicon": Fraction(2, 1),
    "optimization_quantization": Fraction(2, 1),
}

INVARIANT_GLYPHS: frozenset[str] = frozenset(("\u2a69", "\u27e0", "\u29c4", "\u29ba", "\u29c7"))

_RATIONAL_RE = re.compile(r"^-?[0-9]+(?:/[1-9][0-9]*)?$")
_FORBIDDEN_PRIVATE_ORGS: tuple[str, ...] = ("[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]")
_FORBIDDEN_REPO_NAMES: tuple[str, ...] = ("aletheia-corpus",)
_FORBIDDEN_HOST_PREFIXES: tuple[str, ...] = (
    chr(47) + "ho" + "me" + chr(47),
    chr(47) + "Us" + "ers" + chr(47),
    "private-publish" + chr(47),
    "private-publish" + chr(92),
)
_SECRET_RE = re.compile(
    r"(?:"
    + "gh" + "p_[A-Za-z0-9]{16,}"
    + "|" + "github_" + "pat_[A-Za-z0-9_]{20,}"
    + "|" + "AK" + "IA[0-9A-Z]{16}"
    + "|" + "BEGIN " + "PRIVATE KEY"
    + "|" + "xo" + "x[baprs]-[A-Za-z0-9-]{10,}"
    + "|" + "hf_" + "[A-Za-z0-9]{20,}"
    + r"|\bsk-[A-Za-z0-9]{20,}"
    + r")"
)


class ForwardUnlockError(ValueError):
    """Fail-closed domain error with machine-readable code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise ForwardUnlockError(code, message)


def is_exact_int(val: Any) -> bool:
    return type(val) is int


def q_div(a: Fraction, b: Fraction) -> Fraction:
    require_ok(type(a) is Fraction and type(b) is Fraction, "BAD_FRACTION_TYPE", "q_div requires Fraction args")
    require_ok(b.numerator != 0, "ZERO_DIVISION", "division by zero in pure-Q math")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_str(val: Fraction) -> str:
    require_ok(type(val) is Fraction, "BAD_FRACTION_TYPE", "q_str requires Fraction")
    return f"{val.numerator}/{val.denominator}"


def parse_q_str(val: Any, label: str = "rational") -> Fraction:
    if type(val) is int:
        require_ok(val.bit_length() <= MAX_INT_BITS, "INT_OVERFLOW", f"{label}: bit length > {MAX_INT_BITS}")
        return Fraction(val, 1)
    require_ok(type(val) is str, "INVALID_RATIONAL", f"{label}: expected rational string, got {type(val).__name__}")
    require_ok(_RATIONAL_RE.match(val) is not None, "INVALID_RATIONAL", f"{label}: malformed rational {val!r}")
    if "/" in val:
        num_s, den_s = val.split("/", 1)
        num = int(num_s)
        den = int(den_s)
    else:
        num = int(val)
        den = 1
    require_ok(den > 0, "ZERO_DENOMINATOR", f"{label}: denominator must be > 0")
    require_ok(num.bit_length() <= MAX_INT_BITS and den.bit_length() <= MAX_INT_BITS, "INT_OVERFLOW", f"{label}: exceeds MAX_INT_BITS")
    return Fraction(num, den)


def dec_from_q(val: Fraction, places: int = 4) -> str:
    require_ok(type(val) is Fraction, "BAD_FRACTION_TYPE", "dec_from_q requires Fraction")
    require_ok(type(places) is int and 0 <= places <= 12, "BAD_PLACES", "places must be int in [0, 12]")
    scale = 10 ** places
    scaled = (abs(val.numerator) * scale * 2 + val.denominator) // (2 * val.denominator)
    sign = "-" if (val.numerator < 0 and scaled > 0) else ""
    if places == 0:
        return f"{sign}{scaled}"
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{places}d}"


def _check_json_depth(obj: Any, depth: int = 0) -> None:
    require_ok(depth <= MAX_JSON_DEPTH, "JSON_DEPTH_EXCEEDED", f"JSON depth > {MAX_JSON_DEPTH}")
    if isinstance(obj, dict):
        for v in obj.values():
            _check_json_depth(v, depth + 1)
    elif isinstance(obj, list):
        for v in obj:
            _check_json_depth(v, depth + 1)


def _reject_floats_deep(obj: Any, label: str = "$") -> None:
    require_ok(not isinstance(obj, float), "FLOAT_FORBIDDEN", f"IEEE-754 float forbidden at {label}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            require_ok(type(k) is str, "BAD_JSON_KEY", f"non-str key at {label}")
            _reject_floats_deep(v, f"{label}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _reject_floats_deep(v, f"{label}[{idx}]")


def scan_object_for_leaks(obj: Any, label: str = "$") -> None:
    if isinstance(obj, str):
        low = obj.lower()
        for org in _FORBIDDEN_PRIVATE_ORGS:
            require_ok(org not in low, "PRIVACY_LEAK", f"forbidden private org {org!r} at {label}")
        for repo in _FORBIDDEN_REPO_NAMES:
            require_ok(repo not in low, "PRIVACY_LEAK", f"forbidden repo {repo!r} at {label}")
        for pref in _FORBIDDEN_HOST_PREFIXES:
            require_ok(pref not in obj, "HOST_PATH_LEAK", f"forbidden host path prefix at {label}")
        require_ok(_SECRET_RE.search(obj) is None, "SECRET_LEAK", f"secret pattern detected at {label}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            scan_object_for_leaks(k, f"{label}.key")
            scan_object_for_leaks(v, f"{label}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            scan_object_for_leaks(v, f"{label}[{idx}]")


def parse_strict_json_bytes(raw: bytes, label: str, *, allow_float: bool = False) -> Any:
    require_ok(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: UTF-8 BOM forbidden")
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF line endings forbidden")
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise ForwardUnlockError("INVALID_UTF8", f"{label}: {exc}") from None
    require_ok(bool(text.strip()), "EMPTY_JSON", f"{label}: empty JSON input")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require_ok(k not in out, "DUPLICATE_JSON_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    def _reject_float(tok: str) -> Any:
        raise ForwardUnlockError("FLOAT_FORBIDDEN", f"{label}: float token forbidden: {tok!r}")

    def _reject_const(tok: str) -> Any:
        raise ForwardUnlockError("NONFINITE_JSON_CONSTANT", f"{label}: constant forbidden: {tok!r}")

    kwargs: dict[str, Any] = {
        "object_pairs_hook": _no_dup,
        "parse_constant": _reject_const,
    }
    if not allow_float:
        kwargs["parse_float"] = _reject_float
    try:
        obj = json.loads(text, **kwargs)
    except ForwardUnlockError:
        raise
    except Exception as exc:
        raise ForwardUnlockError("JSON_SYNTAX_ERROR", f"{label}: {exc}") from None
    _check_json_depth(obj, 0)
    if not allow_float:
        _reject_floats_deep(obj, label)
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    _reject_floats_deep(obj, "canonical_json")
    scan_object_for_leaks(obj, "canonical_json")
    text = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False) + "\n"
    return text.encode("utf-8")


def canonical_pretty_json(obj: Any) -> str:
    _reject_floats_deep(obj, "canonical_pretty_json")
    scan_object_for_leaks(obj, "canonical_pretty_json")
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _open_parent_nofollow(path_obj: Path, label: str) -> tuple[int, str]:
    abs_p = path_obj if path_obj.is_absolute() else Path.cwd().joinpath(path_obj)
    parts = abs_p.parts
    require_ok(len(parts) >= 2 and parts[0] == os.sep, "INVALID_PATH", f"{label}: invalid path {path_obj}")
    leaf = parts[-1]
    require_ok(leaf not in ("", ".", ".."), "INVALID_LEAF", f"{label}: invalid leaf {leaf!r}")
    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    try:
        dfd = os.open(os.sep, dir_flags)
    except OSError as exc:
        raise ForwardUnlockError("IO_ERROR", f"{label}: cannot open root dir: {exc}") from None
    try:
        for seg in parts[1:-1]:
            if seg == ".":
                continue
            require_ok(seg not in ("", ".."), "PATH_TRAVERSAL_REFUSED", f"{label}: unsafe segment {seg!r}")
            nxt = os.open(seg, dir_flags, dir_fd=dfd)
            os.close(dfd)
            dfd = nxt
        return dfd, leaf
    except OSError as exc:
        os.close(dfd)
        import errno as _errno

        if exc.errno == _errno.ELOOP:
            raise ForwardUnlockError("SYMLINK_REFUSED", f"{label}: symlink ancestor refused: {path_obj}") from None
        raise ForwardUnlockError("IO_ERROR", f"{label}: ancestor open failed ({exc.strerror or exc}): {path_obj}") from None
    except Exception:
        os.close(dfd)
        raise


def strict_read_bytes_nofollow(path_obj: Path, label: str, *, max_bytes: int = MAX_READ_BYTES) -> bytes:
    require_ok(type(max_bytes) is int and max_bytes >= 1, "INVALID_BYTE_CAP", f"{label}: invalid max_bytes")
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    fd = -1
    try:
        try:
            st = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            raise ForwardUnlockError("FILE_NOT_FOUND", f"{label}: missing file {path_obj}") from None
        except OSError as exc:
            raise ForwardUnlockError("STAT_ERROR", f"{label}: {exc}") from None
        require_ok(not stat.S_ISLNK(st.st_mode), "SYMLINK_REFUSED", f"{label}: symlink leaf refused: {path_obj}")
        require_ok(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", f"{label}: regular file required: {path_obj}")
        require_ok(st.st_nlink == 1, "HARDLINK_REFUSED", f"{label}: hardlink refused (nlink={st.st_nlink})")
        require_ok(st.st_size <= max_bytes, "BYTE_CAP_EXCEEDED", f"{label}: file exceeds {max_bytes} B")
        o_nf = getattr(os, "O_NOFOLLOW", 0)
        try:
            fd = os.open(leaf, os.O_RDONLY | o_nf, dir_fd=dfd)
        except OSError as exc:
            import errno as _errno

            if exc.errno == _errno.ELOOP:
                raise ForwardUnlockError("SYMLINK_REFUSED", f"{label}: symlink leaf refused: {path_obj}") from None
            raise ForwardUnlockError("IO_ERROR", f"{label}: open failed: {exc}") from None
        st_fd = os.fstat(fd)
        require_ok(st_fd.st_ino == st.st_ino and st_fd.st_dev == st.st_dev, "TOCTOU_MISMATCH", f"{label}: inode drift")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 1024 * 1024)
            if not chunk:
                break
            total += len(chunk)
            require_ok(total <= max_bytes, "BYTE_CAP_EXCEEDED", f"{label}: read exceeds {max_bytes} B")
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def atomic_write_bytes_nofollow(path_obj: Path, payload: bytes, label: str, *, mode: int = 0o644) -> str:
    require_ok(b"\r" not in payload, "CRLF_FORBIDDEN", f"{label}: CRLF output forbidden")
    path_obj.parent.mkdir(parents=True, exist_ok=True)
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    o_nf = getattr(os, "O_NOFOLLOW", 0)
    tmp_name: str | None = None
    tmp_fd = -1
    try:
        try:
            st_dst = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            st_dst = None
        if st_dst is not None:
            require_ok(not stat.S_ISLNK(st_dst.st_mode), "SYMLINK_REFUSED", f"{label}: symlink target refused")
            require_ok(stat.S_ISREG(st_dst.st_mode), "NOT_REGULAR_FILE", f"{label}: non-regular target refused")
            require_ok(st_dst.st_nlink == 1, "HARDLINK_REFUSED", f"{label}: hardlink target refused")
        digest = sha256_bytes(payload)
        cand = f".tmp_{leaf}_{os.getpid()}_{digest[:12]}"
        tmp_fd = os.open(cand, os.O_WRONLY | os.O_CREAT | os.O_EXCL | o_nf, mode, dir_fd=dfd)
        tmp_name = cand
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(tmp_fd, view[written:])
            require_ok(n > 0, "SHORT_WRITE", f"{label}: zero-byte write")
            written += n
        os.fsync(tmp_fd)
        os.close(tmp_fd)
        tmp_fd = -1
        os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
        tmp_name = None
        return digest
    finally:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        os.close(dfd)


def atomic_write_text_nofollow(path_obj: Path, text: str, label: str) -> str:
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    scan_object_for_leaks(normalized, label)
    return atomic_write_bytes_nofollow(path_obj, normalized.encode("utf-8"), label)


def load_s178_engine(expedition_root: Path = EXPEDITION_ROOT) -> Any:
    """Import Track S178 epistemic_convergence_engine.py strictly read-only without emitting __pycache__."""
    eng_path = expedition_root.joinpath(S178_REL)
    raw = strict_read_bytes_nofollow(eng_path, "s178_engine")
    require_ok(len(raw) > 1024, "S178_ENGINE_EMPTY", "Track S178 convergence engine unexpectedly small")
    mod_name = "aletheia_s178_ro_engine"
    if mod_name in sys.modules:
        return sys.modules[mod_name]
    prev_dwbc = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location(mod_name, str(eng_path))
        require_ok(spec is not None and spec.loader is not None, "S178_IMPORT_SPEC_FAILED", "cannot load S178 spec")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)
        return mod
    finally:
        sys.dont_write_bytecode = prev_dwbc


def _build_wave22_winner_cards(expedition_root: Path, s178: Any) -> tuple[list[dict[str, Any]], dict[str, str]]:
    """Build verified OPERATOR_CARD_V1 cards for newly closed Wave-22 winners (S175d, S177, S178) read-only."""
    pins: dict[str, str] = {}
    cards: list[dict[str, Any]] = []

    def _pin_rel(rel: Path, label: str) -> str:
        raw = strict_read_bytes_nofollow(expedition_root.joinpath(rel), label)
        pins[str(rel)] = sha256_bytes(raw)
        return str(rel)

    s175d_verdict_rel = Path("track-s175d-1p5b-lora-es-s1").joinpath("STAGE1_VERDICT.json")
    s175d_report_rel = Path("track-s175d-1p5b-lora-es-s1").joinpath("STAGE1_REPORT.md")
    if expedition_root.joinpath(s175d_verdict_rel).is_file() and expedition_root.joinpath(s175d_report_rel).is_file():
        v175d = parse_strict_json_bytes(
            strict_read_bytes_nofollow(expedition_root.joinpath(s175d_verdict_rel), "s175d_verdict"),
            "s175d_verdict",
            allow_float=True,
        )
        require_ok(
            v175d.get("overall_stage1_verdict") == "PROMOTE_TO_STAGE2",
            "S175D_NOT_PROMOTED",
            f"unexpected S175d verdict: {v175d.get('overall_stage1_verdict')!r}",
        )
        pins[str(s175d_verdict_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s175d_verdict_rel), "s175d_verdict_sha"))
        prov_175d = _pin_rel(s175d_report_rel, "s175d_report")
        cards.append(
            s178.make_card(
                card_id="track:S175d",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="optimization_quantization",
                title="Track S175d: Zero-Backprop Mid-Stack LoRA-ES on 1.5B SiliQuant A_16 (< 6.5 GiB, 126.6% P216 Retention)",
                primitives=(
                    "continuous_low_rank_adapter",
                    "zeroth_order_perturbation_es",
                    "midstack_laminar_window",
                    "block_lattice_codebook_secded",
                    "layer_trajectory_laminarity",
                ),
                glyphs=("\u29c4", "\u2a69", "\u27e0"),
                operator_tags=("low_rank_subspace_es", "laminar_trajectory_flow", "secded_a16_hamming"),
                regime_tags=(
                    "low_vram_zeroth_order_post_training",
                    "midstack_transformer_dynamics",
                    "finite_discrete_codebook",
                    "layered_neural_quantization",
                    "terrestrial_finite_n",
                ),
                forbidden_regimes=(
                    "infinite_mode_continuum_ccr",
                    "vacuous_fake_harness_or_axiom_smuggle",
                    "numerology_or_pop_correlation",
                ),
                locks=[
                    {
                        "lock_id": "LOCK-S175D-PASS1-POWER",
                        "obstruction_class": "binary_pass1_sample_power_and_3b_scale",
                        "domain_regime": "empirical_eval_governance",
                        "failing_hypothesis": "N=128 binary Pass@1 CI [-0.0047,+0.0453] (p=0.179) is underpowered and 3B < 6.5 GiB scale + FT_PIWL merge require Stage-2 verification",
                        "exact_bound_q": "128/1",
                        "required_key_types": [
                            "equal_budget_ladder_gate",
                            "watchdog_safehalt_failfast_cutoff",
                            "variance_gated_prior_tilt_repulsion",
                        ],
                        "glyph": "\u27e0",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S175D-MIDSTACK-LORA-ES",
                        "key_type": "continuous_low_rank_subspace_adapter_before_quant_merge",
                        "domain_regime": "low_vram_zeroth_order_post_training",
                        "assumptions_relaxed": ["a16_voronoi_rpack_1_per_step_deadzone", "full_param_dn_diffusion"],
                        "mechanism_signature": "Mid-stack L10..23 LoRA-ES (544,768 params, +4.16 MiB, 5214 MiB VRAM, 0 SECDED) cuts GT NLL +0.0619 nats (5/5 seeds) and slashes WT2 drift -56.9%",
                        "exact_guarantee_q": "619/10000",
                        "valid_regimes": ["low_vram_zeroth_order_post_training", "finite_discrete_codebook", "midstack_transformer_dynamics"],
                        "invalid_regimes": ["infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    },
                    {
                        "key_id": "KEY-S175D-BAND-RETENTION",
                        "key_type": "laminar_midstack_layer_selector",
                        "domain_regime": "midstack_transformer_dynamics",
                        "assumptions_relaxed": ["full_depth_boundary_es_noise_injection"],
                        "mechanism_signature": "Empirically validates [0.36N, 0.82N] mid-stack laminar + upper routing band at 126.6% retention over uniform 28/28L",
                        "exact_guarantee_q": "633/500",
                        "valid_regimes": ["midstack_transformer_dynamics", "layered_neural_quantization"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    },
                ],
                crossover_n_star={
                    "present": True,
                    "variable": "model_params_B",
                    "value_q": "3/2",
                    "relation": "1.5B_midstack_L10_23_LoRA_ES_5214MiB_lt_6656MiB_beats_BPTT_OOM",
                    "physical_regime": "terrestrial_finite_n",
                },
                historical_anchors=[],
                status="VERIFIED_SAMPLED",
                novelty="N1",
                provenance_rel=prov_175d,
            )
        )

    s177_verdict_rel = Path("track-s177-aletheia-flow-stage1").joinpath("STAGE1_VERDICT.json")
    s177_report_rel = Path("track-s177-aletheia-flow-stage1").joinpath("STAGE1_REPORT.md")
    if expedition_root.joinpath(s177_verdict_rel).is_file() and expedition_root.joinpath(s177_report_rel).is_file():
        v177 = parse_strict_json_bytes(
            strict_read_bytes_nofollow(expedition_root.joinpath(s177_verdict_rel), "s177_verdict"),
            "s177_verdict",
            allow_float=False,
        )
        require_ok(
            v177.get("exp_q71a", {}).get("verdict") == "PROMOTE_TO_STAGE2"
            and v177.get("exp_q71b", {}).get("verdict") == "PROMOTE_TO_STAGE2"
            and v177.get("exp_q71c", {}).get("verdict") == "PROMOTE_TO_STAGE2",
            "S177_NOT_PROMOTED",
            "unexpected S177 arm verdicts",
        )
        pins[str(s177_verdict_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s177_verdict_rel), "s177_verdict_sha"))
        prov_177 = _pin_rel(s177_report_rel, "s177_report")
        cards.append(
            s178.make_card(
                card_id="track:S177",
                source_kind="track",
                org="Foundation-0",
                pillar="verification_swarm",
                title="Track S177: Pure-Q Aletheia Delta-Flow (30.26x), Kirchhoff PLC Governor (-72.41% CPU) & Smith Stage Ordering (13.72x)",
                primitives=(
                    "clamped_integrator_anti_windup",
                    "conserved_hydraulic_kirchhoff_flow",
                    "scan_cycle_atomic_commit",
                    "fail_fast_watchdog_cutoff",
                    "crossover_horizon_scaling",
                    "r5_mutation_refusal",
                ),
                glyphs=("\u29c4", "\u2ae9", "\u27e0", "\u29c7"),
                operator_tags=(
                    "plc_anti_windup_control",
                    "host_contention_control",
                    "formal_statement_fidelity",
                    "galactic_crossover_horizon",
                ),
                regime_tags=(
                    "empirical_eval_governance",
                    "multi_agent_coordination",
                    "saturated_discrete_actuator_or_quantizer",
                    "terrestrial_finite_n",
                    "asymptotic_vs_finite_cutoff_regime",
                    "conserved_directed_flow_network",
                ),
                forbidden_regimes=(
                    "vacuous_fake_harness_or_axiom_smuggle",
                    "numerology_or_pop_correlation",
                ),
                locks=[
                    {
                        "lock_id": "LOCK-S177-ODELTA-INODE",
                        "obstruction_class": "monolithic_mutable_inode_prefix_blindness",
                        "domain_regime": "distributed_split_evidence",
                        "failing_hypothesis": "Monolithic mutable ledger shares one inode so naive tail-seeking misses prefix tamper without immutable segment rotation",
                        "exact_bound_q": "1/1",
                        "required_key_types": [
                            "cech_h1_split_fiber_gluing_criterion",
                            "bounded_weight_space_rollback",
                        ],
                        "glyph": "\u29c7",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S177-SMITH-SAFEHALT",
                        "key_type": "watchdog_safehalt_failfast_cutoff",
                        "domain_regime": "empirical_eval_governance",
                        "assumptions_relaxed": ["non_failfast_verification_waste", "uncontrolled_burst_dispatch"],
                        "mechanism_signature": "Exact pure-Q Smith's-rule stage scheduler (preflight -> ro_3xi -> live_lean -> fast_mutate -> external_cli, 7.36x-13.72x waste cut) + 0-cycle SafeHalt",
                        "exact_guarantee_q": "1372/100",
                        "valid_regimes": ["empirical_eval_governance", "multi_agent_coordination", "asymptotic_vs_finite_cutoff_regime"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u2ae9",
                    },
                    {
                        "key_id": "KEY-S177-PIWL-GOVERNOR",
                        "key_type": "anti_windup_clamped_integrator",
                        "domain_regime": "saturated_discrete_actuator_or_quantizer",
                        "assumptions_relaxed": ["retry_queue_windup", "cpu_cap_burst_chatter"],
                        "mechanism_signature": "Coupled Kirchhoff B_ext^T I_ext=0 + FT_PIWL retry clamp (21->0 rejects) + tracked LowSelect OverrideLoop (-72.41% peak CPU, -100% cap violations)",
                        "exact_guarantee_q": "21/21",
                        "valid_regimes": ["saturated_discrete_actuator_or_quantizer", "midstack_transformer_dynamics", "empirical_eval_governance"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    },
                    {
                        "key_id": "KEY-S177-COORD-DISPATCH",
                        "key_type": "thin_coordinator_offload_governor",
                        "domain_regime": "multi_agent_coordination",
                        "assumptions_relaxed": ["killed_worker_status_bloat_93pct"],
                        "mechanism_signature": "Segmented O(Delta) kernel-stat verifier (30.26x wall / 295.59x byte cut) + O_NOFOLLOW dead-PID drain eliminating coordinator bloat",
                        "exact_guarantee_q": "3026/100",
                        "valid_regimes": ["multi_agent_coordination", "empirical_eval_governance"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u27e0",
                    },
                ],
                crossover_n_star={
                    "present": True,
                    "variable": "fast_mutate_s",
                    "value_q": "194/25",
                    "relation": "single_file_fast_mutate_7.76s_lt_live_lean_15s_flips_Smith_order",
                    "physical_regime": "terrestrial_finite_n",
                },
                historical_anchors=[
                    {
                        "tradition": "T1_islamicate_golden_age",
                        "scholar": "Banu Musa / Al-Jazari",
                        "operator_tag": "plc_anti_windup_control",
                    }
                ],
                status="VERIFIED_EXACT",
                novelty="N1",
                provenance_rel=prov_177,
            )
        )

    s178_verdict_rel = S178_VERDICT_REL
    s178_report_rel = Path("track-s178-convergence-engine-s1").joinpath("STAGE1_REPORT.md")
    if expedition_root.joinpath(s178_verdict_rel).is_file() and expedition_root.joinpath(s178_report_rel).is_file():
        v178 = parse_strict_json_bytes(
            strict_read_bytes_nofollow(expedition_root.joinpath(s178_verdict_rel), "s178_verdict"),
            "s178_verdict",
            allow_float=False,
        )
        require_ok(
            v178.get("payload", {}).get("overall_stage1_disposition") == "PROMOTE_TO_STAGE2",
            "S178_NOT_PROMOTED",
            "unexpected S178 Stage-1 disposition",
        )
        pins[str(s178_verdict_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s178_verdict_rel), "s178_verdict_sha"))
        prov_178 = _pin_rel(s178_report_rel, "s178_report")
        cards.append(
            s178.make_card(
                card_id="track:S178",
                source_kind="track",
                org="Foundation-0",
                pillar="verification_swarm",
                title="Track S178: 975-Card OPERATOR_CARD_V1 Convergence Engine (100% Recall, 0% FPR, Fisher p=1/4588)",
                primitives=(
                    "thin_coordinator_offload_bound",
                    "statement_fidelity_audit_gate",
                    "r5_mutation_refusal",
                    "split_fiber_cech_gluing",
                    "pure_q_exact_interval_closure",
                ),
                glyphs=("\u29c4", "\u29c7", "\u2a69", "\u2ae9"),
                operator_tags=("formal_statement_fidelity", "sheaf_split_evidence_hub", "aletheia_calculus"),
                regime_tags=(
                    "empirical_eval_governance",
                    "multi_agent_coordination",
                    "distributed_split_evidence",
                    "formal_proof_verification",
                    "exact_pure_zq_interval_verification",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-S178-DEPTH1-CLOSURE",
                        "obstruction_class": "cs31_unexplored_recursive_unlock_horizon",
                        "domain_regime": "empirical_eval_governance",
                        "failing_hypothesis": "Stage-1 S178 stops at depth-1 k=2,3 convergence without recursive depth-2 U-1..U-5 expansion or Smith EV/cost scheduling",
                        "exact_bound_q": "975/1",
                        "required_key_types": [
                            "watchdog_safehalt_failfast_cutoff",
                            "crossover_horizon_and_cs09_dual_detector",
                            "trajectory_laminarity_sensitivity_predictor",
                        ],
                        "glyph": "\u29c5",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S178-CECH-INDEX",
                        "key_type": "cech_h1_split_fiber_gluing_criterion",
                        "domain_regime": "distributed_split_evidence",
                        "assumptions_relaxed": ["quadratic_rescan_on_upsert", "lexical_only_smuggling"],
                        "mechanism_signature": "O(deg) <3.5 ms inverted-index LOCK x KEY & k=3 convergence graph across 975 OPERATOR_CARD_V1 cards (10/10 recall, 0/10 FPR)",
                        "exact_guarantee_q": "4588/1",
                        "valid_regimes": ["distributed_split_evidence", "multi_agent_coordination", "empirical_eval_governance"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c7",
                    },
                    {
                        "key_id": "KEY-S178-PUREQ-GATE",
                        "key_type": "pure_q_exact_certificate",
                        "domain_regime": "empirical_eval_governance",
                        "assumptions_relaxed": ["float_threshold_ranking_drift"],
                        "mechanism_signature": "Pure-Q exact Fisher & Law-5 regime firewall separating real unlocks from 10/10 vocabulary decoys",
                        "exact_guarantee_q": "1/4588",
                        "valid_regimes": ["empirical_eval_governance", "exact_pure_zq_interval_verification", "formal_proof_verification"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u2a69",
                    },
                ],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="VERIFIED_EXACT",
                novelty="N1",
                provenance_rel=prov_178,
            )
        )

    # Wave-22 Fold Pass 76 verified winners + PI SOP-12 Reverse-Functor SiliQwen 1.0 & Form B targets
    s168_audit_rel = Path("verification").joinpath("reports").joinpath("AUDIT-S168-EXP-Q56A-DELTA5.md")
    s168_report_rel = Path("track-s168-aletheia-velocity-engine").joinpath("REPORT.md")
    if expedition_root.joinpath(s168_audit_rel).is_file() and expedition_root.joinpath(s168_report_rel).is_file():
        pins[str(s168_audit_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s168_audit_rel), "s168_audit"))
        prov_168 = _pin_rel(s168_report_rel, "s168_report")
        cards.append(
            s178.make_card(
                card_id="track:S168",
                source_kind="track",
                org="Foundation-0",
                pillar="verification_swarm",
                title="Track S168: Velocity Engine Delta-5 PASS 0/0/7 (14/14 Lean 4.36.0, 547/547 Parity, 5.742x E2E)",
                primitives=(
                    "thin_coordinator_offload_bound",
                    "statement_fidelity_audit_gate",
                    "r5_mutation_refusal",
                    "pure_q_exact_interval_closure",
                ),
                glyphs=("\u29c4", "\u2a69", "\u2ae9"),
                operator_tags=("lean4_pure_init", "formal_statement_fidelity", "aletheia_calculus"),
                regime_tags=(
                    "empirical_eval_governance",
                    "formal_proof_verification",
                    "multi_agent_coordination",
                    "exact_pure_zq_interval_verification",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-S168-GPU-KERNEL-SCOPE",
                        "obstruction_class": "python_cli_verification_vs_sm86_cuda_barrier",
                        "domain_regime": "gpu_warp_level_execution",
                        "failing_hypothesis": "Python trust_core/fast_mutate velocity gates leave sm_86 CUDA kernel register-spill and Woodbury warp latency outside Stage-1 acceleration",
                        "exact_bound_q": "547/1",
                        "required_key_types": ["hoisted_prefix_woodbury_cache", "in_loop_discrete_lattice_step"],
                        "glyph": "\u27e0",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S168-TRUSTCORE-FASTMUTATE",
                        "key_type": "watchdog_safehalt_failfast_cutoff",
                        "domain_regime": "empirical_eval_governance",
                        "assumptions_relaxed": ["slow_full_repo_mutation_bottleneck"],
                        "mechanism_signature": "O_NOFOLLOW trust_core + <2s preflight + lossless fast_mutate (1094/1094 parity, 5.742x E2E, 14/14 pure-Init Lean 4.36.0, D5 PASS 0/0/7)",
                        "exact_guarantee_q": "5742/1000",
                        "valid_regimes": ["empirical_eval_governance", "formal_proof_verification", "multi_agent_coordination"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u2ae9",
                    }
                ],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="VERIFIED_EXACT",
                novelty="N1",
                provenance_rel=prov_168,
            )
        )

    s179_verdict_rel = Path("track-s179-lora-a16-tomography").joinpath("STAGE1_VERDICT.json")
    s179_report_rel = Path("track-s179-lora-a16-tomography").joinpath("STAGE1_REPORT.md")
    if expedition_root.joinpath(s179_verdict_rel).is_file() and expedition_root.joinpath(s179_report_rel).is_file():
        pins[str(s179_verdict_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s179_verdict_rel), "s179_verdict"))
        prov_179 = _pin_rel(s179_report_rel, "s179_report")
        cards.append(
            s178.make_card(
                card_id="track:S179",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="optimization_quantization",
                title="Track S179: +0 B In-Loop FT_PIWL Retains 101.8% LoRA-ES Gain & Block-H4 Beats RTN-4.5 (p=0.0036)",
                primitives=(
                    "block_lattice_codebook_secded",
                    "laminar_midstack_layer_selector",
                    "zeroth_order_perturbation_es",
                ),
                glyphs=("\u29c4", "\u2a69"),
                operator_tags=("secded_a16_hamming", "laminar_trajectory_flow", "low_rank_subspace_es", "plc_anti_windup_control"),
                regime_tags=(
                    "finite_discrete_codebook",
                    "low_vram_zeroth_order_post_training",
                    "midstack_transformer_dynamics",
                    "layered_neural_quantization",
                ),
                forbidden_regimes=("infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
                locks=[
                    {
                        "lock_id": "LOCK-S179-E_L-ORTHOGONAL-ADAPTATION",
                        "obstruction_class": "lora_es_manifold_orthogonal_to_quant_error",
                        "domain_regime": "low_vram_zeroth_order_post_training",
                        "failing_hypothesis": "Zero-order LoRA-ES directly heals E_l = W_BF16 - W_A16 quantization error (falsified: cos=+0.00016, OOD transfer fails under single WT2 clamp)",
                        "exact_bound_q": "1/5000",
                        "required_key_types": ["plastic_phid_qmc_es_direction", "hoisted_prefix_woodbury_cache", "reverse_functor_qwen_valves"],
                        "glyph": "\u29c4",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S179-INLOOP-PIWL-STEP",
                        "key_type": "in_loop_discrete_lattice_step",
                        "domain_regime": "finite_discrete_codebook",
                        "assumptions_relaxed": ["continuous_fp16_sidecar_vram_overhead", "voronoi_step_collapse"],
                        "mechanism_signature": "+0 B C1_InLoop_PIWL_14L discrete A_16 codebook updates retain 101.8% of B2 gain (0.4742 nats, 57.52% codeword flips, 0 SECDED across 4.82M blocks)",
                        "exact_guarantee_q": "509/500",
                        "valid_regimes": ["finite_discrete_codebook", "low_vram_zeroth_order_post_training", "midstack_transformer_dynamics", "gpu_warp_level_execution", "hybrid_ram_vram_streaming"],
                        "invalid_regimes": ["infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    }
                ],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="VERIFIED_SAMPLED",
                novelty="N1",
                provenance_rel=prov_179,
            )
        )

    s180c_verdict_rel = Path("track-s180c-hoist-optimization-s1").joinpath("STAGE1_VERDICT.json")
    s180c_report_rel = Path("track-s180c-hoist-optimization-s1").joinpath("STAGE1_REPORT.md")
    if expedition_root.joinpath(s180c_verdict_rel).is_file() and expedition_root.joinpath(s180c_report_rel).is_file():
        v180c = parse_strict_json_bytes(
            strict_read_bytes_nofollow(expedition_root.joinpath(s180c_verdict_rel), "s180c_verdict"),
            "s180c_verdict",
            allow_float=True,
        )
        arm_v180c = v180c.get("payload", {}).get("arm_verdicts", {})
        require_ok(
            arm_v180c.get("KG-H1") == "PROMOTE_TO_STAGE2"
            and arm_v180c.get("KG-H2") == "PROMOTE_TO_STAGE2"
            and arm_v180c.get("KG-H3") == "PROMOTE_TO_STAGE2",
            "S180C_NOT_PROMOTED",
            "unexpected S180c arm_verdicts",
        )
        pins[str(s180c_verdict_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s180c_verdict_rel), "s180c_verdict_sha"))
        prov_180c = _pin_rel(s180c_report_rel, "s180c_report")
        cards.append(
            s178.make_card(
                card_id="track:S180c",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="architecture_silicon",
                title="Track S180c: Hoisted Woodbury & Pre-u[4] 48-Reg sm_86 (25/25 0B-Spill, 1894.91 tok/s, 1.4915x Qwen L0..9 Hoist)",
                primitives=(
                    "cayley_woodbury_retraction",
                    "zero_spill_sm86_kernel",
                    "frozen_prefix_cache_hoist",
                    "block_lattice_codebook_secded",
                ),
                glyphs=("\u29c4", "\u2a69", "\u27e0"),
                operator_tags=("woodbury_rank_update", "cayley_su2_unitary", "zero_spill_sm86_ptx", "secded_a16_hamming", "laminar_trajectory_flow"),
                regime_tags=(
                    "gpu_warp_level_execution",
                    "zero_spill_ptx_register_limit",
                    "finite_discrete_codebook",
                    "midstack_transformer_dynamics",
                    "low_vram_zeroth_order_post_training",
                    "hybrid_ram_vram_streaming",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-S180C-CROSS-ARCH-LOOP-DECODE",
                        "obstruction_class": "donor_prefix_hoist_to_duplex_kv_and_looped_moe",
                        "domain_regime": "hybrid_ram_vram_streaming",
                        "failing_hypothesis": "Qwen L0..9 prefix hoist transfers naively to looped MoE (Inkling-2-Mini) and CPU-PLE shared-KV models (Gemma-4) without controller BF16 guard and bare-metal Form B kernel rework",
                        "exact_bound_q": "14915/10000",
                        "required_key_types": ["looped_moe_controller_bf16_guard", "duplex_kv_band_router", "bare_metal_native_kernel_rework"],
                        "glyph": "\u27e0",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S180C-HOISTED-WOODBURY-U4",
                        "key_type": "hoisted_prefix_woodbury_cache",
                        "domain_regime": "gpu_warp_level_execution",
                        "assumptions_relaxed": ["per_cta_a_rot_recompute_register_spill", "warp0_serial_gauss_jordan"],
                        "mechanism_signature": "256 B hoisted 8x8 Woodbury (-19.57%/+18.75% D=512) + pre-u[4] 48/44-reg 25/25 0B-spill sm_86 kernels pushing HoloSphere-V5 6L to 1,894.91 tok/s",
                        "exact_guarantee_q": "189491/100",
                        "valid_regimes": ["gpu_warp_level_execution", "zero_spill_ptx_register_limit", "hybrid_ram_vram_streaming", "finite_discrete_codebook"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    },
                    {
                        "key_id": "KEY-S180C-PREFIX-HOIST-ROUTER",
                        "key_type": "frozen_prefix_cache_hoist",
                        "domain_regime": "midstack_transformer_dynamics",
                        "assumptions_relaxed": ["redundant_frozen_prefix_recompute_es"],
                        "mechanism_signature": "Exact 0.0-diff hidden-state prefix hoist over frozen L0..9 cuts Qwen2.5-1.5B pass time 42.84->28.72 ms (1.4915x)",
                        "exact_guarantee_q": "14915/10000",
                        "valid_regimes": ["midstack_transformer_dynamics", "low_vram_zeroth_order_post_training", "gpu_warp_level_execution"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u2a69",
                    },
                ],
                crossover_n_star={
                    "present": True,
                    "variable": "dp4a_k_dim",
                    "value_q": "512/1",
                    "relation": "D=512_256B_hoisted_Woodbury_crosses_over_recompute_at_1894.91_tok_s",
                    "physical_regime": "gpu_warp_level_execution",
                },
                historical_anchors=[],
                status="VERIFIED_EXACT",
                novelty="N1",
                provenance_rel=prov_180c,
            )
        )

    s181_verdict_rel = Path("track-s181-golden-polytopes-s1").joinpath("STAGE1_VERDICT.json")
    s181_report_rel = Path("track-s181-golden-polytopes-s1").joinpath("STAGE1_REPORT.md")
    if expedition_root.joinpath(s181_verdict_rel).is_file() and expedition_root.joinpath(s181_report_rel).is_file():
        pins[str(s181_verdict_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s181_verdict_rel), "s181_verdict"))
        prov_181 = _pin_rel(s181_report_rel, "s181_report")
        cards.append(
            s178.make_card(
                card_id="track:S181",
                source_kind="track",
                org="Foundation-0",
                pillar="pure_math_formal",
                title="Track S181: Exact Q(sqrt5) 2I 11-Design, 240/240 E8, & Plastic_PhiD_QMC +19.2% ES Variance Cut",
                primitives=(
                    "icosian_11_design_sphere",
                    "plastic_phid_low_discrepancy_es",
                    "pure_q_exact_interval_closure",
                ),
                glyphs=("\u29c4", "\u2a69"),
                operator_tags=("lattice_sphere_packing", "spherical_harmonic_gegenbauer", "low_rank_subspace_es"),
                regime_tags=(
                    "exact_pure_zq_interval_verification",
                    "low_vram_zeroth_order_post_training",
                    "midstack_transformer_dynamics",
                    "terrestrial_finite_n",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-S181-GALACTIC-E8-AND-CS06",
                        "obstruction_class": "cs06_p_lt_d_design_drop_and_e8_lut_bloat",
                        "domain_regime": "finite_discrete_codebook",
                        "failing_hypothesis": "E8 2bpw spherical codebook (910,096 B LUT) stays feasible on fast SRAM and 2I spherical 11-design suppresses variance when P < d (d=64, P=60)",
                        "exact_bound_q": "910096/1",
                        "required_key_types": ["secded_block_h4_zero_lut", "in_loop_discrete_lattice_step"],
                        "glyph": "\u27e0",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S181-PLASTIC-PHID-QMC",
                        "key_type": "plastic_phid_qmc_es_direction",
                        "domain_regime": "low_vram_zeroth_order_post_training",
                        "assumptions_relaxed": ["gaussian_es_moment_variance_at_p_lt_d"],
                        "mechanism_signature": "Exact 2I 11-design (0.0 deg-6 var d=4) + E8 (d=8) + Plastic_PhiD_QMC (+14.57% to +19.18% at d=64, P=60) for SiliQwen & Gemma-4 ES",
                        "exact_guarantee_q": "11918/10000",
                        "valid_regimes": ["low_vram_zeroth_order_post_training", "midstack_transformer_dynamics", "exact_pure_zq_interval_verification"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    }
                ],
                crossover_n_star={
                    "present": True,
                    "variable": "lora_es_dim_d",
                    "value_q": "8/1",
                    "relation": "spherical_t_design_exact_0_var_d_4_8_vs_Plastic_PhiD_QMC_dominance_d_ge_16",
                    "physical_regime": "low_vram_zeroth_order_post_training",
                },
                historical_anchors=[
                    {
                        "tradition": "T1_islamicate_golden_age",
                        "scholar": "Topkapi Girih Scroll (1/2 Z[phi])",
                        "operator_tag": "lattice_sphere_packing",
                    }
                ],
                status="VERIFIED_EXACT",
                novelty="N1",
                provenance_rel=prov_181,
            )
        )

    s182_report_rel = Path("track-s182-gemma4-siliquant-s1").joinpath("GEMMA4_PREP_REPORT.md")
    s182_functor_rel = Path("track-s182-gemma4-siliquant-s1").joinpath("QWEN_TO_GEMMA4_FUNCTOR_FULL.md")
    s182_meas_rel = Path("track-s182-gemma4-siliquant-s1").joinpath("gemma4_cpu_prep_measurements.json")
    if expedition_root.joinpath(s182_report_rel).is_file() and expedition_root.joinpath(s182_functor_rel).is_file():
        if expedition_root.joinpath(s182_meas_rel).is_file():
            pins[str(s182_meas_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s182_meas_rel), "s182_meas"))
        pins[str(s182_functor_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s182_functor_rel), "s182_functor"))
        prov_182 = _pin_rel(s182_report_rel, "s182_report")
        cards.append(
            s178.make_card(
                card_id="track:S182",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="optimization_quantization",
                title="Track S182: Gemma-4-E2B-it Prep & Exact 6-Comp Qwen -> Gemma-4 Functor (A_16 3.82x > RTN, L16..33 Shift)",
                primitives=(
                    "architecture_functor_transport",
                    "laminar_midstack_layer_selector",
                    "block_lattice_codebook_secded",
                ),
                glyphs=("\u29c4", "\u2a69"),
                operator_tags=("laminar_trajectory_flow", "secded_a16_hamming", "low_rank_subspace_es"),
                regime_tags=(
                    "midstack_transformer_dynamics",
                    "low_vram_zeroth_order_post_training",
                    "finite_discrete_codebook",
                    "layered_neural_quantization",
                ),
                forbidden_regimes=("infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
                locks=[
                    {
                        "lock_id": "LOCK-S182-GEMMA4-KV-WALL-AND-FORM-B",
                        "obstruction_class": "gemma4_ple_kv_share_donor_barrier",
                        "domain_regime": "midstack_transformer_dynamics",
                        "failing_hypothesis": "Qwen L10..23 mask hits Gemma-4 L13/14 KV-store wall and Qwen donor Form A omits bare-metal CPU-PLE + dual-KV Form B kernel specialization",
                        "exact_bound_q": "276/1",
                        "required_key_types": ["frozen_prefix_cache_hoist", "bare_metal_native_kernel_rework", "reverse_functor_qwen_valves"],
                        "glyph": "\u29c5",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S182-FUNCTOR-DUPLEX-SHIFT",
                        "key_type": "duplex_kv_band_router",
                        "domain_regime": "midstack_transformer_dynamics",
                        "assumptions_relaxed": ["uniform_decoder_kv_assumption", "dead_kv_head_compute_waste"],
                        "mechanism_signature": "6-comp Qwen->Gemma-4 functor shifts laminar band past L13/14 KV-donor wall to L16..33, prunes 60 dead k/v_proj (45/30/41% faster), A_16 beats RTN 2.56x/3.82x",
                        "exact_guarantee_q": "38248/10000",
                        "valid_regimes": ["midstack_transformer_dynamics", "low_vram_zeroth_order_post_training", "gpu_warp_level_execution", "hybrid_ram_vram_streaming"],
                        "invalid_regimes": ["infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    }
                ],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="VERIFIED_SAMPLED",
                novelty="N2",
                provenance_rel=prov_182,
            )
        )

    s183b_receipt_rel = Path("track-s183b-inkling2-fusion-s1").joinpath("s183b_convert_receipt.json")
    s183b_needles_rel = Path("track-s183b-inkling2-fusion-s1").joinpath("s183b_parity_needles.json")
    s183b_plan_rel = Path("track-s183b-inkling2-fusion-s1").joinpath("INKLING2_DEEP_FUSION_PLAN.md")
    if expedition_root.joinpath(s183b_receipt_rel).is_file() and expedition_root.joinpath(s183b_plan_rel).is_file():
        if expedition_root.joinpath(s183b_needles_rel).is_file():
            pins[str(s183b_needles_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s183b_needles_rel), "s183b_needles"))
        pins[str(s183b_receipt_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s183b_receipt_rel), "s183b_receipt"))
        prov_183b = _pin_rel(s183b_plan_rel, "s183b_plan")
        cards.append(
            s178.make_card(
                card_id="track:S183b",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="architecture_silicon",
                title="Track S183b: Inkling-2-Mini 26.39B A_16 3.18x-5.29x > RTN, 13x Controller Rank-4, & 2.58 GiB Streaming",
                primitives=(
                    "looped_moe_hybrid_streaming",
                    "block_lattice_codebook_secded",
                    "zipf_hot_expert_vram_cache",
                ),
                glyphs=("\u29c4", "\u27e0", "\u2a69"),
                operator_tags=("secded_a16_hamming", "avx512_vnni_l3", "zipf_tier_roofline", "laminar_trajectory_flow"),
                regime_tags=(
                    "hybrid_ram_vram_streaming",
                    "finite_discrete_codebook",
                    "gpu_warp_level_execution",
                    "terrestrial_finite_n",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-S183B-LOOP-CONTROLLER-FORM-B",
                        "obstruction_class": "looped_moe_controller_rank4_and_pcie_wall",
                        "domain_regime": "hybrid_ram_vram_streaming",
                        "failing_hypothesis": "Quantizing controllers.*.down_weight breaks 13x rank-4 spectral focus and naive Path-C offloading hits PCIe B*=2 ceiling without Form B kernel rework",
                        "exact_bound_q": "13/1",
                        "required_key_types": ["hoisted_prefix_woodbury_cache", "in_loop_discrete_lattice_step", "bare_metal_native_kernel_rework"],
                        "glyph": "\u27e0",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S183B-CONTROLLER-BF16-GUARD",
                        "key_type": "looped_moe_controller_bf16_guard",
                        "domain_regime": "hybrid_ram_vram_streaming",
                        "assumptions_relaxed": ["uniform_4bpw_all_tensors_corruption", "oom_20gb_host_convert"],
                        "mechanism_signature": "BF16 controllers.*.down_weight guard (13x rank-4 cos=0.281) + 2.5836 GiB streaming A_16 Block-H4 (2.09B wts, 0 syndromes, 3.18x-5.29x > RTN)",
                        "exact_guarantee_q": "5295/1000",
                        "valid_regimes": ["hybrid_ram_vram_streaming", "finite_discrete_codebook", "gpu_warp_level_execution"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    }
                ],
                crossover_n_star={
                    "present": True,
                    "variable": "avx512_vs_pcie_batch",
                    "value_q": "2/1",
                    "relation": "batch_le_2_AVX512_RAM_cold_experts_and_1910_VRAM_hot_experts_beat_PCIe_transfer",
                    "physical_regime": "terrestrial_finite_n",
                },
                historical_anchors=[],
                status="VERIFIED_SAMPLED",
                novelty="N2",
                provenance_rel=prov_183b,
            )
        )

    # PI SOP-12 Reverse Functor SiliQwen 1.0 & Anchor-Free Form B Candidate Leads (unlockable as U-4 + Form B)
    s182c_rev_rel = Path("track-s182c-siliqwen-revfunctor").joinpath("QWEN_REVERSE_FUNCTOR_SILIQWEN.md")
    if expedition_root.joinpath(s182c_rev_rel).is_file():
        prov_182c = _pin_rel(s182c_rev_rel, "s182c_revfunctor")
        cards.append(
            s178.make_card(
                card_id="track:S182c-SiliQwen-1.0",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="optimization_quantization",
                title="PI SOP-12 U-4 Reverse Functor: SiliQwen 1.0 (Gemma-4 -> Qwen2.5-1.5B, Half-Split RoPE H_128, Valves, & L0..9 Hoist)",
                primitives=(
                    "reverse_functor_siliqwen",
                    "half_split_rope_h128_gauge",
                    "continuous_rmsnorm_bias_valves",
                    "frozen_prefix_cache_hoist",
                ),
                glyphs=("\u29c4", "\u29c5", "\u2a69"),
                operator_tags=("laminar_trajectory_flow", "low_rank_subspace_es", "secded_a16_hamming", "woodbury_rank_update"),
                regime_tags=(
                    "midstack_transformer_dynamics",
                    "low_vram_zeroth_order_post_training",
                    "finite_discrete_codebook",
                    "gpu_warp_level_execution",
                ),
                forbidden_regimes=("infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
                locks=[
                    {
                        "lock_id": "LOCK-S182C-REVFUNCTOR-GAUGE-VALVES",
                        "obstruction_class": "gemma4_to_qwen_reverse_functor_tie_and_rope_gauge",
                        "domain_regime": "midstack_transformer_dynamics",
                        "failing_hypothesis": "Naive forward Qwen-LoRA misses H_1536 tie_word_embeddings obstruction, half-split RoPE (k,k+64) H_128 + o_proj=axis cancellation, and 87,040 RMSNorm/bias valves without S180c L0..9 hoist & Plastic_PhiD_QMC",
                        "exact_bound_q": "1131520/1",
                        "required_key_types": [
                            "frozen_prefix_cache_hoist",
                            "duplex_kv_band_router",
                            "continuous_low_rank_subspace_adapter_before_quant_merge",
                            "plastic_phid_qmc_es_direction",
                        ],
                        "glyph": "\u29c5",
                    },
                    {
                        "lock_id": "LOCK-S182C-SILIQWEN-STAGE1-VERIFY",
                        "obstruction_class": "reverse_functor_siliqwen_stage1_es_variance",
                        "domain_regime": "low_vram_zeroth_order_post_training",
                        "failing_hypothesis": "SiliQwen 1.0 L10..26 down_proj + 87,040 continuous valves stall without Plastic_PhiD_QMC and +0 B PIWL discrete lock verification",
                        "exact_bound_q": "87040/1",
                        "required_key_types": [
                            "plastic_phid_qmc_es_direction",
                            "continuous_low_rank_subspace_adapter_before_quant_merge",
                            "in_loop_discrete_lattice_step",
                        ],
                        "glyph": "\u29c4",
                    },
                ],
                keys=[
                    {
                        "key_id": "KEY-S182C-REVERSE-FUNCTOR-VALVES",
                        "key_type": "reverse_functor_qwen_valves",
                        "domain_regime": "midstack_transformer_dynamics",
                        "assumptions_relaxed": ["forward_only_architecture_transfer", "tied_embedding_isotropic_collapse"],
                        "mechanism_signature": "G1..G4 gauge + half-split RoPE H_128 o_proj=axis fix + 87,040 RMSNorm/bias valves + L10..26 down_proj reverse functor -> SiliQwen 1.0",
                        "exact_guarantee_q": "14915/10000",
                        "valid_regimes": ["midstack_transformer_dynamics", "low_vram_zeroth_order_post_training"],
                        "invalid_regimes": ["infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    }
                ],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="CANDIDATE_STAGE0",
                novelty="N2",
                provenance_rel=prov_182c,
            )
        )

    if expedition_root.joinpath(s182_report_rel).is_file():
        cards.append(
            s178.make_card(
                card_id="track:S182b-Gemma4-FormB",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="architecture_silicon",
                title="PI SOP-12 Form B Unlock: Anchor-Free Bare-Metal Gemma-4-E2B-it Rework (CPU-PLE + Shared-KV CUDA/AVX-512)",
                primitives=(
                    "bare_metal_kernel_rework",
                    "architecture_functor_transport",
                    "zero_spill_sm86_kernel",
                ),
                glyphs=("\u29c4", "\u27e0"),
                operator_tags=("zero_spill_sm86_ptx", "woodbury_rank_update", "avx512_vnni_l3", "laminar_trajectory_flow"),
                regime_tags=(
                    "gpu_warp_level_execution",
                    "midstack_transformer_dynamics",
                    "zero_spill_ptx_register_limit",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-GEMMA4-FORMB-BARE-METAL",
                        "obstruction_class": "anchor_free_gemma4_ple_kv_kernel_specialization",
                        "domain_regime": "gpu_warp_level_execution",
                        "failing_hypothesis": "Drop Qwen donor constraints and engineer fused sm_86 + AVX-512 kernels directly for 2472 MiB CPU-PLE and shared-KV [0..14]/[15..34]",
                        "exact_bound_q": "2472/1",
                        "required_key_types": ["hoisted_prefix_woodbury_cache", "in_loop_discrete_lattice_step", "duplex_kv_band_router"],
                        "glyph": "\u27e0",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-GEMMA4-FORMB-BARE-METAL",
                        "key_type": "bare_metal_native_kernel_rework",
                        "domain_regime": "midstack_transformer_dynamics",
                        "assumptions_relaxed": ["qwen_donor_mask_legacy_scaffolding"],
                        "mechanism_signature": "Anchor-free bare-metal Gemma-4 Form B rework decoupling CPU-PLE prefetch & KV-donor L0..14 / L15..34 fused CUDA/AVX-512 kernels",
                        "exact_guarantee_q": "38248/10000",
                        "valid_regimes": ["midstack_transformer_dynamics", "gpu_warp_level_execution"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u27e0",
                    }
                ],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="CANDIDATE_STAGE0",
                novelty="N2",
                provenance_rel=str(s182_report_rel),
            )
        )

    if expedition_root.joinpath(s183b_plan_rel).is_file():
        cards.append(
            s178.make_card(
                card_id="track:S183b-Inkling2-FormB",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="architecture_silicon",
                title="PI SOP-12 Form B Unlock: Anchor-Free Bare-Metal Inkling-2-Mini [6,18)x3 Controller + AVX-512 LRU Fusion",
                primitives=(
                    "bare_metal_kernel_rework",
                    "looped_moe_hybrid_streaming",
                    "zipf_hot_expert_vram_cache",
                ),
                glyphs=("\u29c4", "\u27e0"),
                operator_tags=("avx512_vnni_l3", "zipf_tier_roofline", "zero_spill_sm86_ptx", "secded_a16_hamming"),
                regime_tags=(
                    "hybrid_ram_vram_streaming",
                    "gpu_warp_level_execution",
                    "terrestrial_finite_n",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-INKLING2-FORMB-BARE-METAL",
                        "obstruction_class": "anchor_free_looped_moe_controller_and_lru_fusion",
                        "domain_regime": "hybrid_ram_vram_streaming",
                        "failing_hypothesis": "Fused Form B bare-metal [6,18)x3 loop controller + 1,910 VRAM LRU + AVX-512 B*=2 streaming surpasses PyTorch hybrid path",
                        "exact_bound_q": "2092/1",
                        "required_key_types": [
                            "hoisted_prefix_woodbury_cache",
                            "looped_moe_controller_bf16_guard",
                            "in_loop_discrete_lattice_step",
                            "zero_kv_laminar_sanctuary_loop",
                            "bare_metal_native_kernel_rework",
                        ],
                        "glyph": "\u27e0",
                    },
                    {
                        "lock_id": "LOCK-INKLING2-FORMB-0BKV-CONTROLLER",
                        "obstruction_class": "looped_moe_recurrent_contraction_without_kv_growth",
                        "domain_regime": "midstack_transformer_dynamics",
                        "failing_hypothesis": "Form B bare-metal [6,18)x3 controller needs S184 U-4 0 B-KV sanctuary contraction lessons & BF16 guard across depth passes",
                        "exact_bound_q": "618/1000",
                        "required_key_types": ["zero_kv_laminar_sanctuary_loop", "bare_metal_native_kernel_rework"],
                        "glyph": "\u29c4",
                    },
                ],
                keys=[
                    {
                        "key_id": "KEY-INKLING2-FORMB-BARE-METAL",
                        "key_type": "bare_metal_native_kernel_rework",
                        "domain_regime": "hybrid_ram_vram_streaming",
                        "assumptions_relaxed": ["donor_autoregressive_single_pass_schedule"],
                        "mechanism_signature": "Anchor-free bare-metal Inkling-2-Mini Form B rework preserving BF16 controllers with SiliNative [6,18)x3 loop & AVX-512 expert streaming",
                        "exact_guarantee_q": "5295/1000",
                        "valid_regimes": ["hybrid_ram_vram_streaming", "gpu_warp_level_execution", "midstack_transformer_dynamics"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u27e0",
                    }
                ],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="CANDIDATE_STAGE0",
                novelty="N2",
                provenance_rel=str(s183b_plan_rel),
            )
        )

    if expedition_root.joinpath(s183b_plan_rel).is_file():
        cards.append(
            s178.make_card(
                card_id="track:S183b-Inkling2-FormA",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="optimization_quantization",
                title="PI SOP-12 Form A Unlock: Inkling-2-Mini 10.057 GiB A_16 GPU+AVX-512 Streaming + 0 B-KV Contraction",
                primitives=(
                    "looped_moe_hybrid_streaming",
                    "zero_kv_laminar_sanctuary_loop",
                    "block_lattice_codebook_secded",
                ),
                glyphs=("\u29c4", "\u27e0", "\u2a69"),
                operator_tags=("laminar_trajectory_flow", "damped_euler_midstack_loop", "secded_a16_hamming", "avx512_vnni_l3", "woodbury_rank_update"),
                regime_tags=(
                    "hybrid_ram_vram_streaming",
                    "midstack_transformer_dynamics",
                    "gpu_warp_level_execution",
                    "finite_discrete_codebook",
                    "terrestrial_finite_n",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-INKLING2-FORMA-0BKV-LOOP",
                        "obstruction_class": "looped_moe_recurrent_contraction_without_kv_growth",
                        "domain_regime": "midstack_transformer_dynamics",
                        "failing_hypothesis": "Inkling-2-Mini Form A GPU backbone (5.46 GiB A_16) + B*=2 AVX-512 streaming leaves [6,18)x3 loop contractive gain & 0 B-KV exit rule uncalibrated without S184 U-4 KG-GFB4 lessons",
                        "exact_bound_q": "2079/10000",
                        "required_key_types": ["zero_kv_laminar_sanctuary_loop", "looped_moe_controller_bf16_guard", "in_loop_discrete_lattice_step"],
                        "glyph": "\u29c4",
                    },
                    {
                        "lock_id": "LOCK-INKLING2-FORMA-SM86-WOODBURY",
                        "obstruction_class": "hybrid_looped_controller_register_and_woodbury_drift",
                        "domain_regime": "gpu_warp_level_execution",
                        "failing_hypothesis": "Inkling-2-Mini Form A GPU backbone requires <=48-reg 0 B-spill sm_86 kernels & hoisted 256 B Woodbury invariant from S184 KG-GFB2",
                        "exact_bound_q": "10057/1000",
                        "required_key_types": ["bare_metal_native_kernel_rework", "hoisted_prefix_woodbury_cache"],
                        "glyph": "\u27e0",
                    },
                ],
                keys=[
                    {
                        "key_id": "KEY-INKLING2-FORMA-HYBRID-A16",
                        "key_type": "looped_moe_controller_bf16_guard",
                        "domain_regime": "hybrid_ram_vram_streaming",
                        "assumptions_relaxed": ["full_20gb_vram_residency_requirement"],
                        "mechanism_signature": "Form A SiliQuant A_16 GPU backbone (5.464 GiB) + BF16 controllers + AVX-512 B*=2 cold streaming ready for S184 0 B-KV loop + sm_86 fusion",
                        "exact_guarantee_q": "10057/1000",
                        "valid_regimes": ["hybrid_ram_vram_streaming", "midstack_transformer_dynamics", "gpu_warp_level_execution"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    }
                ],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="CANDIDATE_STAGE0",
                novelty="N2",
                provenance_rel=str(s183b_plan_rel),
            )
        )

    s184_verdict_rel = Path("track-s184-gemma4-formb-native").joinpath("STAGE1_VERDICT.json")
    s184_report_rel = Path("track-s184-gemma4-formb-native").joinpath("STAGE1_REPORT.md")
    s184_kernels_rel = Path("track-s184-gemma4-formb-native").joinpath("siligemma_kernels_sm86.cu")
    if expedition_root.joinpath(s184_verdict_rel).is_file() and expedition_root.joinpath(s184_report_rel).is_file():
        v184 = parse_strict_json_bytes(
            strict_read_bytes_nofollow(expedition_root.joinpath(s184_verdict_rel), "s184_verdict"),
            "s184_verdict",
            allow_float=True,
        )
        kg184 = v184.get("kill_gates", {})
        require_ok(
            kg184.get("KG-GFB2", {}).get("disposition") == "PASS"
            and kg184.get("KG-GFB4", {}).get("disposition") == "PASS",
            "S184_UNEXPECTED_KILL_GATES",
            "expected S184 KG-GFB2 and KG-GFB4 PASS",
        )
        pins[str(s184_verdict_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s184_verdict_rel), "s184_verdict_sha"))
        if expedition_root.joinpath(s184_kernels_rel).is_file():
            pins[str(s184_kernels_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s184_kernels_rel), "s184_kernels"))
        prov_184 = _pin_rel(s184_report_rel, "s184_report")
        cards.append(
            s178.make_card(
                card_id="track:S184",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="architecture_silicon",
                title="Track S184 (EXP-Q81): SiliGemma-Native sm_86 Form B (20/20 0B-Spill, Live U-4 0 B-KV L25..33 Loop WT2 -0.2079, CD +0.1807)",
                primitives=(
                    "zero_kv_laminar_sanctuary_loop",
                    "bare_metal_kernel_rework",
                    "cayley_woodbury_retraction",
                    "zero_spill_sm86_kernel",
                ),
                glyphs=("\u29c4", "\u27e0", "\u2a69", "\u29b7"),
                operator_tags=(
                    "zero_spill_sm86_ptx",
                    "woodbury_rank_update",
                    "secded_a16_hamming",
                    "laminar_trajectory_flow",
                    "damped_euler_midstack_loop",
                    "swar_bitpacked_reduction",
                ),
                regime_tags=(
                    "gpu_warp_level_execution",
                    "zero_spill_ptx_register_limit",
                    "finite_discrete_codebook",
                    "midstack_transformer_dynamics",
                    "low_vram_zeroth_order_post_training",
                    "hybrid_ram_vram_streaming",
                    "terrestrial_finite_n",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-S184-STAGE2-GEMV-BW-FP32-ACCUM",
                        "obstruction_class": "sm86_gemv_memory_bw_and_dp4a_accum_drift",
                        "domain_regime": "gpu_warp_level_execution",
                        "failing_hypothesis": "Stage-1 SiliGemma-Native sm_86 hits 89.50 tok/s B=1 (vs 190 roofline) and 5.177 Form A logit diff before Stage-2 GEMV bandwidth tiling and FP32-accum parity cure",
                        "exact_bound_q": "8950/100",
                        "required_key_types": ["hoisted_prefix_woodbury_cache", "in_loop_discrete_lattice_step", "duplex_kv_band_router"],
                        "glyph": "\u27e0",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S184-ZERO-KV-LAMINAR-LOOP",
                        "key_type": "zero_kv_laminar_sanctuary_loop",
                        "domain_regime": "midstack_transformer_dynamics",
                        "assumptions_relaxed": ["looped_depth_requires_linear_kv_cache_growth", "qwen_to_gemma4_zero_kv_loop_untested"],
                        "mechanism_signature": "KG-GFB4 live U-4 L25..33 K=2 44L (0 B extra KV, rho_hat=0.1062 CUDA / 0.1228 Torch << 0.618): WT2 -0.2079 (5.4103->5.2025), CD_test +0.1807 (p=9.999e-5), GSM8K_OOD +0.1583",
                        "exact_guarantee_q": "2079/10000",
                        "valid_regimes": ["midstack_transformer_dynamics", "hybrid_ram_vram_streaming", "gpu_warp_level_execution", "low_vram_zeroth_order_post_training"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    },
                    {
                        "key_id": "KEY-S184-FORMB-NATIVE-SM86-STACK",
                        "key_type": "bare_metal_native_kernel_rework",
                        "domain_regime": "gpu_warp_level_execution",
                        "assumptions_relaxed": ["pytorch_runtime_ple_vram_thrashing", "per_layer_gauss_jordan_woodbury_stall"],
                        "mechanism_signature": "KG-GFB2 20/20 <=48-reg 0 B-spill 0 LDL/STL sm_86 kernels, 0-ULP tree_reduce, 3/3 SEC + 3/3 DED + 1/1 IRIS SafeHalt, 256 B Woodbury 3.67e-9 drift, +0.01% async PLE DMA, 2744.94 MiB @ 128K",
                        "exact_guarantee_q": "20/1",
                        "valid_regimes": ["gpu_warp_level_execution", "zero_spill_ptx_register_limit", "hybrid_ram_vram_streaming", "midstack_transformer_dynamics", "finite_discrete_codebook"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u27e0",
                    },
                    {
                        "key_id": "KEY-S184-HOISTED-WOODBURY-STEER",
                        "key_type": "hoisted_prefix_woodbury_cache",
                        "domain_regime": "hybrid_ram_vram_streaming",
                        "assumptions_relaxed": ["unbounded_hub_norm_drift_in_shared_kv_layers"],
                        "mechanism_signature": "256 B c_wb_inv_256b (3.67e-9 drift, +13.11% AB/BA) + L10..14 hub 1.31e-9 CUDA drift & -0.0380 nats WT2 (+0.19% overhead)",
                        "exact_guarantee_q": "1311/10000",
                        "valid_regimes": ["hybrid_ram_vram_streaming", "gpu_warp_level_execution", "midstack_transformer_dynamics"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29b7",
                    },
                ],
                crossover_n_star={
                    "present": True,
                    "variable": "laminar_loop_passes_K",
                    "value_q": "2/1",
                    "relation": "K=2_44L_0B_KV_sanctuary_loop_maximizes_CD_0.1807_GSM_0.1583_WT2_5.2025_with_rho_0.1062",
                    "physical_regime": "midstack_transformer_dynamics",
                },
                historical_anchors=[],
                status="VERIFIED_SAMPLED",
                novelty="N2",
                provenance_rel=prov_184,
            )
        )

        cards.append(
            s178.make_card(
                card_id="track:S184-Gemma4-E4B-it",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="optimization_quantization",
                title="SOP-22 Transfer Unlock: Gemma-4-E4B-it Bare-Metal Form B + U-4 0 B-KV Sanctuary Loop",
                primitives=(
                    "zero_kv_laminar_sanctuary_loop",
                    "bare_metal_kernel_rework",
                    "cayley_woodbury_retraction",
                ),
                glyphs=("\u29c4", "\u27e0", "\u29b7"),
                operator_tags=("zero_spill_sm86_ptx", "laminar_trajectory_flow", "damped_euler_midstack_loop", "woodbury_rank_update", "secded_a16_hamming"),
                regime_tags=(
                    "gpu_warp_level_execution",
                    "midstack_transformer_dynamics",
                    "zero_spill_ptx_register_limit",
                    "hybrid_ram_vram_streaming",
                    "terrestrial_finite_n",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-GEMMA4-E4B-0BKV-LOOP",
                        "obstruction_class": "gemma4_e4b_deep_loop_without_kv_overflow",
                        "domain_regime": "midstack_transformer_dynamics",
                        "failing_hypothesis": "Scaling Gemma-4-E2B-it Form B to Gemma-4-E4B-it exhausts 8 GiB VRAM KV budget unless S184 KG-GFB4 0 B-KV sanctuary loop + shared_KV freeze transfers cleanly",
                        "exact_bound_q": "2079/10000",
                        "required_key_types": ["zero_kv_laminar_sanctuary_loop", "duplex_kv_band_router"],
                        "glyph": "\u29c4",
                    },
                    {
                        "lock_id": "LOCK-GEMMA4-E4B-SM86-GEMV-ACCUM",
                        "obstruction_class": "gemma4_e4b_gemv_bw_and_accum_parity",
                        "domain_regime": "gpu_warp_level_execution",
                        "failing_hypothesis": "Gemma-4-E4B-it Form B decode stalls below roofline without Stage-2 GEMV BW tiling, async PLE DMA, and FP32-accum alignment from S184",
                        "exact_bound_q": "190/1",
                        "required_key_types": ["bare_metal_native_kernel_rework", "hoisted_prefix_woodbury_cache"],
                        "glyph": "\u27e0",
                    },
                ],
                keys=[],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="CANDIDATE_STAGE0",
                novelty="N2",
                provenance_rel=prov_184,
            )
        )

    s184b_verdict_rel = Path("track-s184b-gemma4-formb-s2").joinpath("STAGE2_VERDICT.json")
    s184b_report_rel = Path("track-s184b-gemma4-formb-s2").joinpath("STAGE2_REPORT.md")
    s184b_kernels_rel = Path("track-s184b-gemma4-formb-s2").joinpath("siligemma_kernels_sm86.cu")
    if expedition_root.joinpath(s184b_verdict_rel).is_file() and expedition_root.joinpath(s184b_report_rel).is_file():
        v184b = parse_strict_json_bytes(
            strict_read_bytes_nofollow(expedition_root.joinpath(s184b_verdict_rel), "s184b_verdict"),
            "s184b_verdict",
            allow_float=True,
        )
        kg184b = v184b.get("kill_gates", {})
        require_ok(
            kg184b.get("KG-GFB1") == "PASS"
            and kg184b.get("KG-GFB2") == "PASS"
            and kg184b.get("KG-GFB4") == "PASS",
            "S184B_UNEXPECTED_KILL_GATES",
            "expected S184b KG-GFB1, KG-GFB2, and KG-GFB4 PASS",
        )
        pins[str(s184b_verdict_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s184b_verdict_rel), "s184b_verdict_sha"))
        if expedition_root.joinpath(s184b_kernels_rel).is_file():
            pins[str(s184b_kernels_rel)] = sha256_bytes(strict_read_bytes_nofollow(expedition_root.joinpath(s184b_kernels_rel), "s184b_kernels"))
        prov_184b = _pin_rel(s184b_report_rel, "s184b_report")
        cards.append(
            s178.make_card(
                card_id="track:S184b",
                source_kind="track",
                org="Moissanite-Labs",
                pillar="architecture_silicon",
                title="Track S184b (EXP-Q81b): SiliGemma 1.0 Stage-2 Form B (33/33 0B-Spill, 873.20 tok/s B=16 3.87x, Joint H1xL25..33 WT2 128.413, GSM -0.2559)",
                primitives=(
                    "zero_kv_laminar_sanctuary_loop",
                    "bare_metal_kernel_rework",
                    "cayley_woodbury_retraction",
                    "zero_spill_sm86_kernel",
                ),
                glyphs=("\u29c4", "\u27e0", "\u2a69", "\u29b7"),
                operator_tags=(
                    "zero_spill_sm86_ptx",
                    "woodbury_rank_update",
                    "secded_a16_hamming",
                    "laminar_trajectory_flow",
                    "damped_euler_midstack_loop",
                    "swar_bitpacked_reduction",
                ),
                regime_tags=(
                    "gpu_warp_level_execution",
                    "zero_spill_ptx_register_limit",
                    "finite_discrete_codebook",
                    "midstack_transformer_dynamics",
                    "low_vram_zeroth_order_post_training",
                    "hybrid_ram_vram_streaming",
                    "terrestrial_finite_n",
                ),
                forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
                locks=[
                    {
                        "lock_id": "LOCK-S184B-B1-CANONICAL-BW-FLOOR",
                        "obstruction_class": "sm86_gemv_memory_bw_and_dp4a_accum_drift",
                        "domain_regime": "gpu_warp_level_execution",
                        "failing_hypothesis": "B=16 clears all throughput targets at 873.20 tok/s (3.87x) while B=1 canonical 0-ULP barrier decode reaches 135.02 tok/s K=1 and 106.15 tok/s K=2 (1.51x) below the 150, 122, 120, 98 floor at 357.78 GB/s STREAM",
                        "exact_bound_q": "13502/100",
                        "required_key_types": ["bare_metal_native_kernel_rework", "hoisted_prefix_woodbury_cache", "duplex_kv_band_router"],
                        "glyph": "\u27e0",
                    }
                ],
                keys=[
                    {
                        "key_id": "KEY-S184B-33KERNEL-MMA-PARITY",
                        "key_type": "bare_metal_native_kernel_rework",
                        "domain_regime": "gpu_warp_level_execution",
                        "assumptions_relaxed": ["stage1_dp4a_logit_drift", "unbatched_gemv_bandwidth_ceiling"],
                        "mechanism_signature": "KG-GFB1 PASS (dp4a22 6.509e-5 cos=0.9999999999993, mma 1.125e-4, 2388.06 MiB @ 128K, 0.802% PLE stall) + KG-GFB2 PASS (33/33 <=48-reg 0 B-spill sm_86, 0-ULP tree_reduce) + B=16 873.20 tok/s (3.87x)",
                        "exact_guarantee_q": "33/1",
                        "valid_regimes": ["gpu_warp_level_execution", "zero_spill_ptx_register_limit", "hybrid_ram_vram_streaming", "midstack_transformer_dynamics", "finite_discrete_codebook"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u27e0",
                    },
                    {
                        "key_id": "KEY-S184B-JOINT-H1-L25-33-LOOP",
                        "key_type": "zero_kv_laminar_sanctuary_loop",
                        "domain_regime": "midstack_transformer_dynamics",
                        "assumptions_relaxed": ["looped_depth_requires_linear_kv_cache_growth", "form_a_form_b_additive_untested"],
                        "mechanism_signature": "KG-GFB4 PASS Joint H1 Form A x L25..33 K=2 (0 B extra KV & bulk): WT2 140.702->128.413, GSM -0.2559 (p=9.999e-5), CD -0.0444 (p=9.999e-5), rho_hat=0.1720 / rho_cuda=0.0005174",
                        "exact_guarantee_q": "2559/10000",
                        "valid_regimes": ["midstack_transformer_dynamics", "hybrid_ram_vram_streaming", "gpu_warp_level_execution", "low_vram_zeroth_order_post_training"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29c4",
                    },
                    {
                        "key_id": "KEY-S184B-WOODBURY-1P89-HOIST",
                        "key_type": "hoisted_prefix_woodbury_cache",
                        "domain_regime": "hybrid_ram_vram_streaming",
                        "assumptions_relaxed": ["woodbury_correction_latency_tax"],
                        "mechanism_signature": "Stage-2 hoisted 256 B Woodbury invariant hits 1.192e-7 err & 2.299e-9 norm drift at 1.89028% overhead across Form B decode",
                        "exact_guarantee_q": "189/10000",
                        "valid_regimes": ["hybrid_ram_vram_streaming", "gpu_warp_level_execution", "midstack_transformer_dynamics"],
                        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                        "glyph": "\u29b7",
                    },
                ],
                crossover_n_star={
                    "present": True,
                    "variable": "laminar_loop_passes_K",
                    "value_q": "2/1",
                    "relation": "Joint_H1_FormA_x_L25_33_K2_0B_KV_loop_cuts_WT2_140.702_to_128.413_and_GSM_0.2559_at_873.20_toks_B16",
                    "physical_regime": "midstack_transformer_dynamics",
                },
                historical_anchors=[],
                status="VERIFIED_SAMPLED",
                novelty="N2",
                provenance_rel=prov_184b,
            )
        )

    return cards, pins


def _load_s178_convergence_xref(expedition_root: Path) -> dict[str, Any]:
    """Load S178's verified/top-unmined LOCK x KEY pairs and 3-way triangles for back-checking."""
    vpath = expedition_root.joinpath(S178_VERDICT_REL)
    if not vpath.is_file():
        return {"known_pairs": {}, "known_triangles": [], "verdict_sha256": ""}
    raw = strict_read_bytes_nofollow(vpath, "s178_verdict_xref")
    doc = parse_strict_json_bytes(raw, "s178_verdict_xref", allow_float=False)
    payload = doc.get("payload", {})
    known_pairs: dict[tuple[str, str], dict[str, Any]] = {}

    for row in payload.get("exp_q72b_kg_c1", {}).get("true_breakthrough_rows", []):
        a, b = str(row["src_card"]), str(row["dst_card"])
        key = (a, b) if a < b else (b, a)
        known_pairs[key] = {
            "source": f"EXP-Q72b:{row['pair_id']}",
            "label": str(row["label"]),
            "verdict": str(row["engine_verdict"]),
            "score_q": str(row["engine_score_q"]),
        }

    for idx, row in enumerate(payload.get("exp_q72c_frontier", {}).get("top_unmined_lock_key_convergences", []), start=1):
        a, b = str(row["pair"][0]), str(row["pair"][1])
        key = (a, b) if a < b else (b, a)
        known_pairs[key] = {
            "source": f"EXP-Q72c:TOP{idx}",
            "label": f"{a} x {b}",
            "verdict": str(row["verdict"]),
            "score_q": str(row["score_q"]),
        }

    triangles: list[frozenset[str]] = []
    for tri in payload.get("exp_q72c_frontier", {}).get("top_3way_triangles", []):
        triangles.append(frozenset(str(x) for x in tri.get("triple", [])))

    return {
        "known_pairs": known_pairs,
        "known_triangles": triangles,
        "verdict_sha256": sha256_bytes(raw),
    }


def _canonical_base_id(card_id: str) -> str:
    return card_id[4:] if card_id.startswith("rag:") else card_id


def check_transitive_law5_compatibility(card_a: dict[str, Any], card_b: dict[str, Any]) -> tuple[bool, str, list[str]]:
    """Verify two endpoints (e.g. depth-2 S and D) have zero Law-5 regime contradiction or soundness leak."""
    if _canonical_base_id(card_a["card_id"]) == _canonical_base_id(card_b["card_id"]):
        return False, "CANONICAL_SELF_MIRROR", []
    reg_a = set(card_a["regime_tags"])
    reg_b = set(card_b["regime_tags"])
    forb_a = set(card_a["forbidden_regimes"])
    forb_b = set(card_b["forbidden_regimes"])
    conflicts = sorted((reg_a & forb_b) | (reg_b & forb_a))
    if conflicts:
        return False, "LAW5_TRANSITIVE_REGIME_CONTRADICTION", conflicts
    if card_a["status"] == "FALSIFIED_KILL" or card_b["status"] == "FALSIFIED_KILL":
        return False, "LAW4_FALSIFIED_KILL_TRANSITIVE_FIREWALL", []
    return True, "", []


def _collect_sop16_anchors(*cards: dict[str, Any]) -> list[dict[str, str]]:
    seen: set[tuple[str, str, str]] = set()
    out: list[dict[str, str]] = []
    for c in cards:
        for ha in c.get("historical_anchors", []):
            key = (str(ha["tradition"]), str(ha["scholar"]), str(ha["operator_tag"]))
            if key not in seen:
                seen.add(key)
                out.append({"tradition": key[0], "scholar": key[1], "operator_tag": key[2]})
        if c.get("org") == "historical_corpus" and not c.get("historical_anchors"):
            key = ("T1_islamicate_golden_age", str(c["title"])[:60], str(c["exact_operators"]["tags"][0]))
            if key not in seen:
                seen.add(key)
                out.append({"tradition": key[0], "scholar": key[1], "operator_tag": key[2]})
    out.sort(key=lambda d: (d["tradition"], d["scholar"], d["operator_tag"]))
    return out


def _classify_depth1_unlock_classes(
    src: dict[str, Any],
    dst: dict[str, Any],
    ev: dict[str, Any],
) -> tuple[list[str], str]:
    """Classify an accepted Law-5 edge S -> M into applicable U-1..U-4 unlock operators."""
    classes: list[str] = []
    union_ops = set(src["exact_operators"]["tags"]) | set(dst["exact_operators"]["tags"])
    union_glyphs = set(src["exact_operators"]["glyphs"]) | set(dst["exact_operators"]["glyphs"])
    unlocks = ev.get("unlocks", [])

    # U-1: Compositional multiply (A o B) across distinct operators/pillars or chained mechanism
    if (len(union_ops) >= 2 and (src["pillar"] != dst["pillar"] or len(ev.get("shared_operators", [])) >= 1)) or (
        len(unlocks) >= 1 and len(union_ops) >= 2
    ):
        classes.append("U-1")

    # U-2: Parameter-free invariant generalization (exact status or invariant glyphs generalizing scope)
    if (
        src["status"] in ("VERIFIED_EXACT", "HISTORICAL_PRIMARY")
        or dst["status"] in ("VERIFIED_EXACT", "HISTORICAL_PRIMARY")
    ) and bool(set(ev.get("shared_glyphs", [])) & INVARIANT_GLYPHS or (union_glyphs & {"\u2a69", "\u27e0", "\u29c4"} and len(ev.get("shared_primitives", [])) >= 1)):
        classes.append("U-2")

    # U-3: Crossover-horizon N* regime break / CS-09 <-> CS-Galactic dual
    src_nstar = bool(src.get("crossover_N_star", {}).get("present"))
    dst_nstar = bool(dst.get("crossover_N_star", {}).get("present"))
    if src_nstar or dst_nstar or ("galactic_crossover_horizon" in union_ops):
        classes.append("U-3")

    # U-4: Reverse/dual LOCK x KEY unlock or SOP-16 historical anchor cross-unlock
    has_sop16 = bool(_collect_sop16_anchors(src, dst))
    if len(unlocks) >= 1 or has_sop16:
        classes.append("U-4")

    if not classes:
        classes.append("U-1")

    # Primary class priority: concrete U-4 LOCK x KEY > U-3 N* break > U-2 parameter-free > U-1 compositional
    concrete_unlocks = [u for u in unlocks if not str(u.get("lock_id", "")).startswith("LOCK-RAG-")]
    if concrete_unlocks and "U-4" in classes:
        primary = "U-4"
    elif "U-3" in classes and (src_nstar or dst_nstar):
        primary = "U-3"
    elif "U-2" in classes and (src["status"] == "VERIFIED_EXACT" and dst["status"] == "VERIFIED_EXACT"):
        primary = "U-2"
    elif "U-4" in classes:
        primary = "U-4"
    else:
        primary = classes[0]

    return classes, primary


def _stage1_cost_for_cards(cards: Sequence[dict[str, Any]], depth: int) -> Fraction:
    """Compute pure-Q normalized Stage-1 verification cost (Track S177 Smith cost model)."""
    cost = Fraction(0, 1)
    for idx, c in enumerate(cards):
        base = PILLAR_STAGE1_COST_Q.get(c["pillar"], Fraction(3, 2))
        tags = set(c["exact_operators"]["tags"])
        if "lean4_pure_init" in tags:
            base = base + Fraction(1, 2)
        if idx == 0:
            # Seed baseline is already verified; only incremental composition step pays partial re-verify
            cost = cost + Fraction(1, 2)
        else:
            cost = cost + base
    if depth == 2:
        # Depth-2 integration pays explicit 2-hop composition verification surcharge
        cost = cost + Fraction(1, 2)
    return cost


def _build_stage1_kill_gate(
    primary_class: str,
    cards: Sequence[dict[str, Any]],
    unlocks: Sequence[dict[str, Any]],
    nstars: Sequence[dict[str, Any]],
) -> str:
    ids = " -> ".join(c["card_id"] for c in cards)
    concrete = [u for u in unlocks if not str(u.get("lock_id", "")).startswith("LOCK-RAG-")]
    if concrete:
        u0 = concrete[0]
        return (
            f"KILL_IF({ids}): {u0['key_id']} fails to resolve {u0['lock_id']} "
            f"in regime '{u0['domain_regime']}' or violates Law-5 / 3x -I parity under R5 tamper"
        )
    if nstars:
        ns = nstars[0]
        return (
            f"KILL_IF({ids}): regime crossover {ns['variable']}={ns['value_q']} "
            f"({ns['relation']}) fails pure-Q inequality reversal on N < N* vs N >= N*"
        )
    if primary_class == "U-2":
        return f"KILL_IF({ids}): parameter-free invariant fails coordinate/scale/radix invariance across >=2 regimes"
    return f"KILL_IF({ids}): composed operator A o B fails to outperform both isolated single-card baselines in Stage-1 (<10 min)"


def _score_path_smith_pure_q(
    *,
    cards: Sequence[dict[str, Any]],
    depth: int,
    unlock_classes: Sequence[str],
    primary_class: str,
    unlocks: Sequence[dict[str, Any]],
    pair_scores_q: Sequence[Fraction],
    triangle_closed: bool,
    sop16_anchors: Sequence[dict[str, str]],
) -> dict[str, Any]:
    """Compute exact pure-Q Expected Value, Stage-1 Cost, and Smith EV/cost priority."""
    prob = Fraction(1, 1)
    for c in cards:
        prob = prob * STATUS_PROB_Q.get(c["status"], Fraction(1, 2))
    if depth == 2:
        # Multiplicative uncertainty discount on 2-hop composition vs 1-hop
        prob = prob * Fraction(9, 10)

    concrete_unlocks = [u for u in unlocks if not str(u.get("lock_id", "")).startswith("LOCK-RAG-")]
    rag_unlocks = [u for u in unlocks if str(u.get("lock_id", "")).startswith("LOCK-RAG-")]

    lk_value = Fraction(0, 1)
    seen_lk: set[tuple[str, str]] = set()
    for u in concrete_unlocks:
        k = (str(u["lock_id"]), str(u["key_id"]))
        if k not in seen_lk:
            seen_lk.add(k)
            lk_value = lk_value + parse_q_str(u["unlock_score_q"], "unlock_score_q")
    for u in rag_unlocks[:2]:
        k = (str(u["lock_id"]), str(u["key_id"]))
        if k not in seen_lk:
            seen_lk.add(k)
            lk_value = lk_value + Fraction(1, 2)

    backbone_val = sum(pair_scores_q, Fraction(0, 1)) * Fraction(1, max(1, len(pair_scores_q)))
    pillars = {c["pillar"] for c in cards}
    orgs = {c["org"] for c in cards}
    cross_val = Fraction(max(0, len(pillars) - 1), 1) + Fraction(max(0, len(orgs) - 1), 2)
    sop16_val = Fraction(1, 1) if sop16_anchors else Fraction(0, 1)
    nstar_val = Fraction(3, 4) if any(bool(c.get("crossover_N_star", {}).get("present")) for c in cards) else Fraction(0, 1)
    u_breadth_val = Fraction(len(set(unlock_classes)), 2)
    tri_val = Fraction(3, 2) if triangle_closed else Fraction(0, 1)

    gross_value_q = lk_value + backbone_val + cross_val + sop16_val + nstar_val + u_breadth_val + tri_val
    if gross_value_q <= Fraction(0, 1):
        gross_value_q = Fraction(1, 1)

    expected_value_q = prob * gross_value_q
    stage1_cost_q = _stage1_cost_for_cards(cards, depth=depth)
    smith_priority_q = q_div(expected_value_q, stage1_cost_q)
    smith_cost_ev_ratio_q = q_div(stage1_cost_q, expected_value_q)

    return {
        "p_success_q": q_str(prob),
        "gross_value_q": q_str(gross_value_q),
        "expected_value_q": q_str(expected_value_q),
        "stage1_cost_q": q_str(stage1_cost_q),
        "smith_priority_q": q_str(smith_priority_q),
        "smith_priority_dec": dec_from_q(smith_priority_q, places=4),
        "smith_cost_ev_ratio_q": q_str(smith_cost_ev_ratio_q),
        "_priority_frac": smith_priority_q,
        "_ratio_frac": smith_cost_ev_ratio_q,
        "_ev_frac": expected_value_q,
    }


def validate_smith_priority_order(paths: Sequence[Mapping[str, Any]]) -> None:
    """Fail-closed R5 verifier enforcing non-increasing Smith EV/cost (cost/EV ascending)."""
    for idx in range(len(paths) - 1):
        a = paths[idx]
        b = paths[idx + 1]
        ev_a = parse_q_str(a["expected_value_q"], "a.ev")
        cost_a = parse_q_str(a["stage1_cost_q"], "a.cost")
        ev_b = parse_q_str(b["expected_value_q"], "b.ev")
        cost_b = parse_q_str(b["stage1_cost_q"], "b.cost")
        # Require EV_a / cost_a >= EV_b / cost_b  <=>  EV_a * cost_b >= EV_b * cost_a
        lhs = ev_a * cost_b
        rhs = ev_b * cost_a
        require_ok(
            lhs >= rhs,
            "SMITH_ORDER_VIOLATION",
            f"Smith EV/cost inversion at index {idx}: "
            f"{a.get('path_id')} ({q_str(q_div(ev_a, cost_a))}) < {b.get('path_id')} ({q_str(q_div(ev_b, cost_b))})",
        )


def _rank_sort_key(rec: Mapping[str, Any]) -> tuple[Any, ...]:
    return (
        -rec["_priority_frac"],
        -rec["_ev_frac"],
        0 if rec.get("law4_status") == "VERIFIED_BRIDGE" else 1,
        int(rec["depth"]),
        tuple(rec["path"]),
    )


def _strip_internal_fields(rec: Mapping[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in rec.items() if not str(k).startswith("_")}


def _is_eligible_target(card: Mapping[str, Any], *, allow_rag: bool = False) -> bool:
    cid = str(card["card_id"])
    if not allow_rag and cid.startswith("rag:"):
        return False
    if card["source_kind"] in ("decoy_control", "obstruction", "exact_operator"):
        return False
    return True


def explore_forward_unlocks(
    index: Any,
    s178: Any,
    seed_ids: Sequence[str],
    *,
    s178_xref: Mapping[str, Any] | None = None,
    max_depth1_per_seed: int = 8,
    max_depth2_per_mid: int = 4,
    allow_rag_targets: bool = False,
) -> dict[str, Any]:
    """Run cycle-safe depth-1 -> depth-2 U-1..U-5 forward-unlock expansion on verified seeds."""
    require_ok(type(max_depth1_per_seed) is int and max_depth1_per_seed >= 1, "BAD_LIMIT", "max_depth1_per_seed >= 1 required")
    require_ok(type(max_depth2_per_mid) is int and max_depth2_per_mid >= 1, "BAD_LIMIT", "max_depth2_per_mid >= 1 required")
    xref = s178_xref or {"known_pairs": {}, "known_triangles": [], "verdict_sha256": ""}
    known_pairs: Mapping[tuple[str, str], dict[str, Any]] = xref.get("known_pairs", {})
    known_triangles: Sequence[frozenset[str]] = xref.get("known_triangles", ())

    verified_statuses = set(s178.VERIFIED_STATUSES)
    resolved_seeds: list[str] = []
    skipped_unverified_seeds: list[dict[str, str]] = []
    for raw_sid in seed_ids:
        sid = SEED_ALIASES.get(raw_sid.lower(), raw_sid)
        require_ok(sid in index.cards, "UNKNOWN_SEED_CARD", f"seed card not found in ConvergenceIndex: {raw_sid!r}")
        sc = index.cards[sid]
        if sc["status"] not in verified_statuses:
            skipped_unverified_seeds.append({"card_id": sid, "status": sc["status"], "reason": "NOT_VERIFIED_OR_PROMOTED"})
            continue
        resolved_seeds.append(sid)

    rejected_law5_samples: list[dict[str, Any]] = []
    # Collect diverse Law-5 rejection samples (prioritize regime contradictions, FALSIFIED_KILL blocks, and no-backbone decoys)
    def _record_rejection(entry: dict[str, Any]) -> None:
        prio = {
            "LAW5_TRANSITIVE_REGIME_CONTRADICTION": 0,
            "LAW5_REGIME_CONTRADICTION": 1,
            "LAW4_FALSIFIED_KILL_SOUNDNESS_FIREWALL": 2,
            "LAW5_NO_EXACT_OPERATOR_OR_LOCK_KEY_BACKBONE": 3,
        }
        if len(rejected_law5_samples) < 40:
            rejected_law5_samples.append(entry)
            return
        new_p = prio.get(entry.get("reject_reason", ""), 9)
        worst_idx = max(range(len(rejected_law5_samples)), key=lambda i: prio.get(rejected_law5_samples[i].get("reject_reason", ""), 9))
        if new_p < prio.get(rejected_law5_samples[worst_idx].get("reject_reason", ""), 9):
            rejected_law5_samples[worst_idx] = entry
    all_depth1: list[dict[str, Any]] = []
    all_depth2: list[dict[str, Any]] = []
    seed_summaries: list[dict[str, Any]] = []
    seen_depth2_sigs: set[tuple[str, str, str]] = set()

    for sid in resolved_seeds:
        seed_card = index.cards[sid]
        seed_base = _canonical_base_id(sid)
        neighbors = index.candidate_neighbors(seed_card)

        d1_candidates: list[dict[str, Any]] = []
        d1_by_mid: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {}

        for mid_id in neighbors:
            mid_card = index.cards[mid_id]
            if _canonical_base_id(mid_id) == seed_base:
                continue
            if not _is_eligible_target(mid_card, allow_rag=allow_rag_targets):
                if mid_card["source_kind"] == "decoy_control":
                    ev_dec = s178.evaluate_pair_convergence(seed_card, mid_card)
                    if not ev_dec["accepted"]:
                        _record_rejection({
                            "path": [sid, mid_id],
                            "reject_reason": ev_dec["reject_reason"],
                            "regime_conflicts": ev_dec["regime_conflicts"],
                        })
                continue

            ev = s178.evaluate_pair_convergence(seed_card, mid_card)
            if not ev["accepted"]:
                _record_rejection({
                    "path": [sid, mid_id],
                    "reject_reason": ev["reject_reason"],
                    "regime_conflicts": ev["regime_conflicts"],
                })
                continue

            u_classes, primary_u = _classify_depth1_unlock_classes(seed_card, mid_card, ev)
            sop16 = _collect_sop16_anchors(seed_card, mid_card)
            nstars = [
                c["crossover_N_star"]
                for c in (seed_card, mid_card)
                if bool(c.get("crossover_N_star", {}).get("present"))
            ]
            pair_key = (sid, mid_id) if sid < mid_id else (mid_id, sid)
            xref_hit = known_pairs.get(pair_key)
            score_f = parse_q_str(ev["score_q"], "score_q")
            smith = _score_path_smith_pure_q(
                cards=(seed_card, mid_card),
                depth=1,
                unlock_classes=u_classes,
                primary_class=primary_u,
                unlocks=ev["unlocks"],
                pair_scores_q=(score_f,),
                triangle_closed=False,
                sop16_anchors=sop16,
            )
            law4 = (
                "VERIFIED_BRIDGE"
                if (seed_card["status"] in verified_statuses and mid_card["status"] in verified_statuses)
                else "CANDIDATE_LEAD"
            )
            rec_d1: dict[str, Any] = {
                "path_id": f"D1:{sid}->{mid_id}",
                "seed_card": sid,
                "depth": 1,
                "path": [sid, mid_id],
                "titles": [seed_card["title"], mid_card["title"]],
                "primary_unlock_class": primary_u,
                "unlock_classes": u_classes,
                "unlock_class_label": UNLOCK_CLASS_NAMES[primary_u],
                "law4_status": law4,
                "pillars": sorted({seed_card["pillar"], mid_card["pillar"]}),
                "orgs": sorted({seed_card["org"], mid_card["org"]}),
                "convergence_score_q": ev["score_q"],
                "shared_operators": ev["shared_operators"],
                "shared_glyphs": ev["shared_glyphs"],
                "shared_primitives": ev["shared_primitives"],
                "lock_key_unlocks": ev["unlocks"],
                "n_star_horizons": nstars,
                "sop16_anchors": sop16,
                "s178_convergence_xref": {
                    "matched": xref_hit is not None,
                    "source": xref_hit["source"] if xref_hit is not None else "NEW_SOP22_DISCOVERY",
                    "s178_verdict": xref_hit["verdict"] if xref_hit is not None else "",
                },
                "stage1_kill_gate": _build_stage1_kill_gate(primary_u, (seed_card, mid_card), ev["unlocks"], nstars),
                **smith,
            }
            d1_candidates.append(rec_d1)
            d1_by_mid[mid_id] = (mid_card, ev)

        d1_candidates.sort(key=_rank_sort_key)
        top_d1 = d1_candidates[:max_depth1_per_seed]
        all_depth1.extend(top_d1)

        # Depth-2 recursive expansion (U-5): S -> M -> D (strictly cycle-free + transitive Law-5)
        d2_candidates: list[dict[str, Any]] = []
        for edge1 in top_d1:
            mid_id = edge1["path"][1]
            mid_card, ev1 = d1_by_mid[mid_id]
            mid_base = _canonical_base_id(mid_id)
            visited_bases = {seed_base, mid_base}

            mid_neighbors = index.candidate_neighbors(mid_card)
            local_d2: list[dict[str, Any]] = []
            for leaf_id in mid_neighbors:
                leaf_base = _canonical_base_id(leaf_id)
                if leaf_base in visited_bases:
                    # Strictly cycle-safe: never revisit seed or intermediate (or rag: mirror)
                    continue
                leaf_card = index.cards[leaf_id]
                if not _is_eligible_target(leaf_card, allow_rag=allow_rag_targets):
                    continue

                # Transitive Law-5 guard across endpoint pair (S, D) BEFORE expanding!
                t_ok, t_reason, t_conflicts = check_transitive_law5_compatibility(seed_card, leaf_card)
                if not t_ok:
                    _record_rejection({
                        "path": [sid, mid_id, leaf_id],
                        "reject_reason": t_reason,
                        "regime_conflicts": t_conflicts,
                    })
                    continue

                ev2 = s178.evaluate_pair_convergence(mid_card, leaf_card)
                if not ev2["accepted"]:
                    _record_rejection({
                        "path": [sid, mid_id, leaf_id],
                        "reject_reason": ev2["reject_reason"],
                        "regime_conflicts": ev2["regime_conflicts"],
                    })
                    continue

                # Check whether D brings incremental unlock/pillar/anchor/N* or 3-way triangle closure
                ev_sd = s178.evaluate_pair_convergence(seed_card, leaf_card)
                tri_closed = bool(ev_sd["accepted"])
                adds_pillar = leaf_card["pillar"] not in {seed_card["pillar"], mid_card["pillar"]}
                adds_unlock = len([u for u in ev2["unlocks"] if not str(u.get("lock_id", "")).startswith("LOCK-RAG-")]) > 0
                adds_sop16 = bool(_collect_sop16_anchors(leaf_card)) and not bool(_collect_sop16_anchors(seed_card, mid_card))
                adds_nstar = bool(leaf_card.get("crossover_N_star", {}).get("present")) and not bool(
                    seed_card.get("crossover_N_star", {}).get("present") or mid_card.get("crossover_N_star", {}).get("present")
                )
                if not (tri_closed or adds_pillar or adds_unlock or adds_sop16 or adds_nstar):
                    continue

                sig = (sid, mid_id, leaf_id)
                if sig in seen_depth2_sigs:
                    continue
                seen_depth2_sigs.add(sig)

                u2_subclasses, _ = _classify_depth1_unlock_classes(mid_card, leaf_card, ev2)
                combined_classes = ["U-5"] + sorted(set(edge1["unlock_classes"]) | set(u2_subclasses))
                combined_unlocks = list(ev1["unlocks"]) + list(ev2["unlocks"])
                if ev_sd["accepted"]:
                    combined_unlocks.extend(ev_sd["unlocks"])
                sop16_all = _collect_sop16_anchors(seed_card, mid_card, leaf_card)
                nstars_all = [
                    c["crossover_N_star"]
                    for c in (seed_card, mid_card, leaf_card)
                    if bool(c.get("crossover_N_star", {}).get("present"))
                ]

                pair1_score = parse_q_str(ev1["score_q"], "ev1.score")
                pair2_score = parse_q_str(ev2["score_q"], "ev2.score")
                smith2 = _score_path_smith_pure_q(
                    cards=(seed_card, mid_card, leaf_card),
                    depth=2,
                    unlock_classes=combined_classes,
                    primary_class="U-5",
                    unlocks=combined_unlocks,
                    pair_scores_q=(pair1_score, pair2_score),
                    triangle_closed=tri_closed,
                    sop16_anchors=sop16_all,
                )
                all_verified = all(c["status"] in verified_statuses for c in (seed_card, mid_card, leaf_card))
                law4_2 = "VERIFIED_BRIDGE" if all_verified else "CANDIDATE_LEAD"

                tri_set = frozenset((sid, mid_id, leaf_id))
                in_s178_tri = tri_set in known_triangles
                p2_key = (mid_id, leaf_id) if mid_id < leaf_id else (leaf_id, mid_id)
                p1_key = (sid, mid_id) if sid < mid_id else (mid_id, sid)
                xref_matches = []
                if p1_key in known_pairs:
                    xref_matches.append(known_pairs[p1_key]["source"])
                if p2_key in known_pairs:
                    xref_matches.append(known_pairs[p2_key]["source"])
                if in_s178_tri:
                    xref_matches.append("EXP-Q72c:3WAY_TRIANGLE")

                rec_d2: dict[str, Any] = {
                    "path_id": f"D2:{sid}->{mid_id}->{leaf_id}",
                    "seed_card": sid,
                    "depth": 2,
                    "path": [sid, mid_id, leaf_id],
                    "titles": [seed_card["title"], mid_card["title"], leaf_card["title"]],
                    "primary_unlock_class": "U-5",
                    "unlock_classes": combined_classes,
                    "unlock_class_label": UNLOCK_CLASS_NAMES["U-5"],
                    "law4_status": law4_2,
                    "triangle_closed": tri_closed,
                    "pillars": sorted({seed_card["pillar"], mid_card["pillar"], leaf_card["pillar"]}),
                    "orgs": sorted({seed_card["org"], mid_card["org"], leaf_card["org"]}),
                    "hop1_score_q": ev1["score_q"],
                    "hop2_score_q": ev2["score_q"],
                    "direct_sd_score_q": ev_sd["score_q"] if ev_sd["accepted"] else "0/1",
                    "lock_key_unlocks": combined_unlocks,
                    "n_star_horizons": nstars_all,
                    "sop16_anchors": sop16_all,
                    "s178_convergence_xref": {
                        "matched": len(xref_matches) > 0,
                        "sources": sorted(set(xref_matches)) if xref_matches else ["NEW_SOP22_DEPTH2_CHAIN"],
                    },
                    "stage1_kill_gate": _build_stage1_kill_gate("U-5", (seed_card, mid_card, leaf_card), combined_unlocks, nstars_all),
                    **smith2,
                }
                local_d2.append(rec_d2)

            local_d2.sort(key=_rank_sort_key)
            d2_candidates.extend(local_d2[:max_depth2_per_mid])

        d2_candidates.sort(key=_rank_sort_key)
        all_depth2.extend(d2_candidates)

        seed_combined = sorted(top_d1 + d2_candidates, key=_rank_sort_key)
        validate_smith_priority_order(seed_combined)
        seed_summaries.append({
            "seed_card": sid,
            "seed_title": seed_card["title"],
            "seed_pillar": seed_card["pillar"],
            "seed_status": seed_card["status"],
            "depth1_count": len(top_d1),
            "depth2_count": len(d2_candidates),
            "top_unlock_path": seed_combined[0]["path"] if seed_combined else [],
            "top_smith_priority_q": seed_combined[0]["smith_priority_q"] if seed_combined else "0/1",
            "top_smith_priority_dec": seed_combined[0]["smith_priority_dec"] if seed_combined else "0.0000",
        })

    all_depth1.sort(key=_rank_sort_key)
    all_depth2.sort(key=_rank_sort_key)
    global_ranked = sorted(all_depth1 + all_depth2, key=_rank_sort_key)
    validate_smith_priority_order(global_ranked)
    validate_smith_priority_order(all_depth2)

    u_counts = {u: 0 for u in UNLOCK_CLASSES}
    for r in global_ranked:
        for uc in r["unlock_classes"]:
            if uc in u_counts:
                u_counts[uc] += 1

    clean_d1 = [_strip_internal_fields(r) for r in all_depth1]
    clean_d2 = [_strip_internal_fields(r) for r in all_depth2]
    clean_global = [_strip_internal_fields(r) for r in global_ranked]

    # Deduplicate unordered 3-card cliques in top_depth2_unlocks so Top-15 surfaces diverse frontiers
    diverse_d2: list[dict[str, Any]] = []
    seen_cliques: set[frozenset[str]] = set()
    for row in clean_d2:
        clique = frozenset(_canonical_base_id(x) for x in row["path"])
        if clique in seen_cliques:
            continue
        seen_cliques.add(clique)
        diverse_d2.append(row)
        if len(diverse_d2) >= 15:
            break
    validate_smith_priority_order(diverse_d2)

    rej_prio = {
        "LAW5_TRANSITIVE_REGIME_CONTRADICTION": 0,
        "LAW5_REGIME_CONTRADICTION": 1,
        "LAW4_FALSIFIED_KILL_SOUNDNESS_FIREWALL": 2,
        "LAW5_NO_EXACT_OPERATOR_OR_LOCK_KEY_BACKBONE": 3,
    }
    rejected_sorted = sorted(
        rejected_law5_samples,
        key=lambda r: (rej_prio.get(r.get("reject_reason", ""), 9), tuple(r.get("path", []))),
    )

    payload = {
        "schema": SCHEMA_UNLOCK_TREE,
        "sop": "SOP-22 / CS-31",
        "s178_verdict_sha256": xref.get("verdict_sha256", ""),
        "corpus_cards_total": len(index.cards),
        "seeds_requested": list(seed_ids),
        "seeds_expanded": resolved_seeds,
        "skipped_unverified_seeds": skipped_unverified_seeds,
        "summary": {
            "depth1_paths": len(clean_d1),
            "depth2_paths": len(clean_d2),
            "total_paths": len(clean_global),
            "verified_bridges": sum(1 for r in clean_global if r["law4_status"] == "VERIFIED_BRIDGE"),
            "candidate_leads": sum(1 for r in clean_global if r["law4_status"] == "CANDIDATE_LEAD"),
            "unlock_class_hits": u_counts,
            "law5_rejections_sampled": len(rejected_sorted),
        },
        "seed_summaries": seed_summaries,
        "top_global_paths": clean_global[:20],
        "top_depth2_unlocks": diverse_d2,
        "depth1_unlocks": clean_d1,
        "depth2_unlocks": clean_d2,
        "law5_rejection_samples": rejected_sorted,
    }
    det_sha = sha256_bytes(canonical_json_bytes(payload))
    return {"schema": SCHEMA_UNLOCK_TREE, "deterministic_payload_sha256": det_sha, "payload": payload}


def render_unlock_frontier_markdown(tree_result: Mapping[str, Any]) -> str:
    """Render concise deterministic Markdown report for cartography/UNLOCK_FRONTIER.md."""
    p = tree_result["payload"]
    sm = p["summary"]
    lines: list[str] = [
        "# Wave-22 Recursive Forward-Unlock Frontier (`SOP-22` / `CS-31`)",
        "",
        f"- **Schema:** `{tree_result['schema']}`",
        f"- **Deterministic Payload SHA-256:** `{tree_result['deterministic_payload_sha256']}`",
        f"- **Indexed Corpus Coupled Read-Only (`Track S178` + Wave-22 Winners):** `{p['corpus_cards_total']}` `OPERATOR_CARD_V1` cards",
        f"- **Seeds Expanded (`{len(p['seeds_expanded'])}`):** `{'`, `'.join(p['seeds_expanded'])}`",
        f"- **Counts:** Depth-1=`{sm['depth1_paths']}`, Depth-2 (`U-5`)=`{sm['depth2_paths']}`, Total=`{sm['total_paths']}` (`VERIFIED_BRIDGE={sm['verified_bridges']}`, `CANDIDATE_LEAD={sm['candidate_leads']}`, Law-5 Rejections=`{sm['law5_rejections_sampled']}`)",
        f"- **`U-1..U-5` Class Coverage:** "
        + ", ".join(f"`{k}` (`{UNLOCK_CLASS_NAMES[k]}`)=`{sm['unlock_class_hits'][k]}`" for k in UNLOCK_CLASSES),
        "",
        "---",
        "",
        "## 1. Top Recursive Depth-2 Forward Unlocks (`U-5`, Ranked by Pure-`Q` Smith `EV/cost`)",
        "",
        "| # | Law-4 Status | Recursive Chain (`S -> M -> D`) | Classes | Pillars | Smith `EV/cost` (`Q`) | S178 / SOP-16 Cross-Check | Falsifiable Stage-1 Kill Gate |",
        "|---:|---|---|---|---|---:|---|---|",
    ]
    for idx, row in enumerate(p["top_depth2_unlocks"][:10], start=1):
        chain = " -> ".join(f"`{x}`" for x in row["path"])
        ucls = ",".join(row["unlock_classes"])
        pils = ", ".join(row["pillars"])
        sop16_s = "; ".join(a["scholar"] for a in row["sop16_anchors"]) or "—"
        xref_s = ", ".join(row["s178_convergence_xref"]["sources"])
        lines.append(
            f"| {idx} | `{row['law4_status']}` | {chain} | `{ucls}` | {pils} | "
            f"`{row['smith_priority_q']}` (`{row['smith_priority_dec']}`) | {xref_s} / SOP-16: {sop16_s} | {row['stage1_kill_gate']} |"
        )

    lines.extend([
        "",
        "---",
        "",
        "## 2. Per-Seed Wave-22 Unlock Horizon Summary",
        "",
        "| Seed Card | Pillar | Status | D1 | D2 | Top Recursive/Direct Unlock Path | Top Smith `EV/cost` (`Q`) |",
        "|---|---|---|---:|---:|---|---:|",
    ])
    for ss in p["seed_summaries"]:
        top_p = " -> ".join(f"`{x}`" for x in ss["top_unlock_path"]) if ss["top_unlock_path"] else "—"
        lines.append(
            f"| `{ss['seed_card']}` | `{ss['seed_pillar']}` | `{ss['seed_status']}` | "
            f"{ss['depth1_count']} | {ss['depth2_count']} | {top_p} | `{ss['top_smith_priority_q']}` (`{ss['top_smith_priority_dec']}`) |"
        )

    lines.extend([
        "",
        "---",
        "",
        "## 3. Top Global Depth-1 + Depth-2 Queue (`Smith EV/cost` Priority)",
        "",
        "| # | Depth | Law-4 Status | Unlock Path | Primary | EV (`Q`) | Cost (`Q`) | Smith `EV/cost` (`Q`) |",
        "|---:|---:|---|---|---|---|---|---|",
    ])
    for idx, row in enumerate(p["top_global_paths"][:15], start=1):
        pth = " -> ".join(f"`{x}`" for x in row["path"])
        lines.append(
            f"| {idx} | {row['depth']} | `{row['law4_status']}` | {pth} | "
            f"`{row['primary_unlock_class']}` | `{row['expected_value_q']}` | `{row['stage1_cost_q']}` | "
            f"`{row['smith_priority_q']}` (`{row['smith_priority_dec']}`) |"
        )

    lines.extend([
        "",
        "---",
        "",
        "## 4. Law-5 Anti-Smuggling Quarantine Samples (Vocabulary-Only & Transitive Regime Blocks)",
        "",
        "| Path Blocked | Rejection Code | Regime Conflicts |",
        "|---|---|---|",
    ])
    for rej in p["law5_rejection_samples"][:12]:
        pth = " -> ".join(f"`{x}`" for x in rej["path"])
        confs = ", ".join(rej["regime_conflicts"]) if rej["regime_conflicts"] else "—"
        lines.append(f"| {pth} | `{rej['reject_reason']}` | {confs} |")

    return "\n".join(lines) + "\n"


def build_corpus_and_index(expedition_root: Path = EXPEDITION_ROOT, *, include_wave22_winners: bool = True) -> tuple[Any, Any, dict[str, Any]]:
    s178 = load_s178_engine(expedition_root)
    rag_cards, rag_meta = s178.extract_rag_sqlite_cards(expedition_root)
    atlas_cards, atlas_meta = s178.extract_atlas_bridge_cards(expedition_root)
    w22_cards, w22_meta = s178.extract_wave22_typed_cards(expedition_root)
    base_cards = rag_cards + atlas_cards + w22_cards
    require_ok(len(base_cards) >= 975, "S178_CARD_COUNT_TOO_LOW", f"expected >=975 S178 base cards, got {len(base_cards)}")

    extra_cards: list[dict[str, Any]] = []
    extra_pins: dict[str, str] = {}
    if include_wave22_winners:
        base_ids = {c["card_id"] for c in base_cards}
        raw_extra, extra_pins = _build_wave22_winner_cards(expedition_root, s178)
        extra_cards = [c for c in raw_extra if c["card_id"] not in base_ids]

    index = s178.ConvergenceIndex(db_path=None)
    index.bulk_load(base_cards + extra_cards)
    meta = {
        "s178_base_cards": len(base_cards),
        "wave22_winner_cards_added": len(extra_cards),
        "total_cards": len(index.cards),
        "rag_meta": rag_meta,
        "atlas_meta": atlas_meta,
        "wave22_meta": w22_meta,
        "winner_pins": extra_pins,
    }
    return s178, index, meta


def _audit_ast_pure_q_invariants(path_obj: Path) -> dict[str, Any]:
    src = strict_read_bytes_nofollow(path_obj, f"ast_audit({path_obj.name})").decode("utf-8", "strict")
    tree = ast.parse(src, filename=str(path_obj))
    asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    floats = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    divs = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Div)]
    return {"file": path_obj.name, "bare_asserts": asserts, "float_consts": floats, "ast_divs": divs}


def run_self_test(expedition_root: Path = EXPEDITION_ROOT) -> dict[str, Any]:
    """Run fail-closed R1-R5, pure-Q AST, cycle-safety, Law-5 decoy, Smith-swap, and 975-card live checks."""
    ast_self = _audit_ast_pure_q_invariants(Path(__file__).resolve())
    require_ok(
        not ast_self["bare_asserts"] and not ast_self["float_consts"] and not ast_self["ast_divs"],
        "AST_PURE_Q_VIOLATION",
        f"AST invariant violation on self: {ast_self}",
    )

    # 1. Pure-Q rational & strict JSON must-fail controls
    require_ok(q_div(Fraction(3, 4), Fraction(2, 5)) == Fraction(15, 8), "SELF_TEST_FAIL", "q_div mismatch")
    require_ok(is_exact_int(7) and not is_exact_int(True), "SELF_TEST_FAIL", "is_exact_int bool gate failed")
    r5_kills = 0

    for bad_fn in (
        lambda: q_div(Fraction(1, 2), Fraction(0, 1)),
        lambda: parse_q_str("1/0", "bad"),
        lambda: parse_q_str("0.5", "bad"),
        lambda: parse_strict_json_bytes(b'{"x": 0.25}', "bad_float"),
        lambda: parse_strict_json_bytes(b'{"x": NaN}', "bad_nan"),
        lambda: parse_strict_json_bytes(b'{"a": 1, "a": 2}', "bad_dup"),
        lambda: parse_strict_json_bytes(b'{"a": 1}\r\n', "bad_crlf"),
        lambda: parse_strict_json_bytes(b'\xef\xbb\xbf{"a": 1}', "bad_bom"),
    ):
        caught = False
        try:
            bad_fn()
        except ForwardUnlockError:
            caught = True
        require_ok(caught, "R5_CONTROL_SURVIVED", "strict JSON/rational bad control did not reject")
        r5_kills += 1

    # 2. O_NOFOLLOW symlink refusal & atomic write check
    with tempfile.TemporaryDirectory(prefix="sop22_selftest_") as tdir_s:
        tdir = Path(tdir_s)
        real_f = tdir.joinpath("real.json")
        real_f.write_text('{"ok": true}\n', encoding="utf-8")
        sym_f = tdir.joinpath("sym.json")
        sym_f.symlink_to(real_f)
        sym_caught = False
        try:
            strict_read_bytes_nofollow(sym_f, "sym_probe")
        except ForwardUnlockError as exc:
            sym_caught = exc.code == "SYMLINK_REFUSED"
        require_ok(sym_caught, "R5_SYMLINK_SURVIVED", "O_NOFOLLOW failed to reject symlink")
        r5_kills += 1

    # 3. Load S178 engine read-only & verify cycle-safety + transitive Law-5 + vocab decoy kills
    s178 = load_s178_engine(expedition_root)
    base_cards, _ = s178.extract_wave22_typed_cards(expedition_root)
    by_id = {c["card_id"]: c for c in base_cards}

    # Build isolated synthetic graph with intentional 3-cycle S -> M -> D -> S AND transitive Law-5 trap
    card_s = copy.deepcopy(by_id["portal:P212"])
    card_m = copy.deepcopy(by_id["track:S174"])
    card_d_trap = copy.deepcopy(by_id["track:S163"])
    # Allow M -> D_trap to pass locally while S <-> D_trap contradicts (CCR vs finite_discrete_codebook)
    card_d_trap["keys_mechanisms"].append({
        "key_id": "KEY-SYNTH-BRIDGE",
        "key_type": "crossover_horizon_and_cs09_dual_detector",
        "domain_regime": "asymptotic_vs_finite_cutoff_regime",
        "assumptions_relaxed": ["synthetic_bridge"],
        "mechanism_signature": "Synthetic bridge probe verifying transitive S <-> D Law-5 firewall blocks P212 -> S174 -> S163",
        "exact_guarantee_q": "1/1",
        "valid_regimes": ["asymptotic_vs_finite_cutoff_regime"],
        "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
        "glyph": "\u29c5",
    })
    vocab_decoy = s178.make_card(
        card_id="decoy:sop22_vocab_unlock",
        source_kind="decoy_control",
        org="expedition",
        pillar="bio_connectome",
        title="Recursive Forward Unlock Crossover Holography Sheaf Buzzwords Only",
        primitives=("unrelated_surface_prose",),
        glyphs=("\u27e0",),
        operator_tags=("celestial_astrometry",),
        regime_tags=("unrelated_regime",),
        forbidden_regimes=(),
        locks=[],
        keys=[],
        crossover_n_star={"present": False},
        historical_anchors=[],
        status="CANDIDATE_STAGE0",
        novelty="N0",
        provenance_rel="track-s178-convergence-engine-s1/STAGE1_REPORT.md",
    )
    cycle_idx = s178.ConvergenceIndex(db_path=None)
    cycle_idx.bulk_load([card_s, card_m, card_d_trap, vocab_decoy, by_id["heritage:banu_musa_al_jazari_float_valve"]])
    cycle_res = explore_forward_unlocks(cycle_idx, s178, ["portal:P212"], max_depth1_per_seed=8, max_depth2_per_mid=4)
    # Transitive Law-5 trap must NOT surface P212 -> S174 -> S163
    trap_paths = [r["path"] for r in cycle_res["payload"]["depth2_unlocks"] if "track:S163" in r["path"]]
    require_ok(len(trap_paths) == 0, "R5_TRANSITIVE_LAW5_SURVIVED", f"transitive Law-5 failed to block {trap_paths}")
    r5_kills += 1
    # Decoy must not appear in accepted paths
    decoy_paths = [
        r["path"]
        for r in cycle_res["payload"]["depth1_unlocks"] + cycle_res["payload"]["depth2_unlocks"]
        if "decoy:sop22_vocab_unlock" in r["path"]
    ]
    require_ok(len(decoy_paths) == 0, "R5_DECOY_SURVIVED", f"vocabulary decoy leaked into unlocks: {decoy_paths}")
    r5_kills += 1

    # FALSIFIED_KILL unverified seed must be skipped by SOP-22 trigger gate
    killed_card = copy.deepcopy(by_id["portal:P217"])
    cycle_idx.bulk_load([killed_card])
    killed_res = explore_forward_unlocks(cycle_idx, s178, ["portal:P217"])
    require_ok(
        len(killed_res["payload"]["seeds_expanded"]) == 0
        and len(killed_res["payload"]["skipped_unverified_seeds"]) == 1,
        "R5_KILLED_SEED_SURVIVED",
        "FALSIFIED_KILL seed was not skipped by SOP-22 gate",
    )
    r5_kills += 1

    # 4. R5 Smith EV/cost order swap must fail
    swap_caught = False
    try:
        validate_smith_priority_order([
            {"path_id": "low", "expected_value_q": "1/1", "stage1_cost_q": "2/1"},
            {"path_id": "high", "expected_value_q": "3/1", "stage1_cost_q": "1/1"},
        ])
    except ForwardUnlockError as exc:
        swap_caught = exc.code == "SMITH_ORDER_VIOLATION"
    require_ok(swap_caught, "R5_SMITH_SWAP_SURVIVED", "validate_smith_priority_order failed to catch inversion")
    r5_kills += 1

    # 5. Live >=975-card + Wave-22 winners coupling check
    _, live_idx, meta = build_corpus_and_index(expedition_root, include_wave22_winners=True)
    require_ok(meta["s178_base_cards"] >= 975, "S178_COUNT_MISMATCH", f"expected >=975 base cards, got {meta['s178_base_cards']}")
    xref = _load_s178_convergence_xref(expedition_root)
    live_res = explore_forward_unlocks(
        live_idx,
        s178,
        WAVE22_DEFAULT_SEEDS,
        s178_xref=xref,
        max_depth1_per_seed=8,
        max_depth2_per_mid=4,
    )
    sm = live_res["payload"]["summary"]
    require_ok(sm["depth1_paths"] >= 9, "LIVE_DEPTH1_TOO_SMALL", f"depth1={sm['depth1_paths']}")
    require_ok(sm["depth2_paths"] >= 3, "LIVE_DEPTH2_TOO_SMALL", f"depth2={sm['depth2_paths']}")
    for ucls in UNLOCK_CLASSES:
        require_ok(sm["unlock_class_hits"][ucls] >= 1, "MISSING_UNLOCK_CLASS", f"{ucls} had 0 hits")

    return {
        "schema": SCHEMA_SELF_TEST,
        "passed": True,
        "s178_base_cards": meta["s178_base_cards"],
        "total_coupled_cards": meta["total_cards"],
        "seeds_expanded": len(live_res["payload"]["seeds_expanded"]),
        "depth1_paths": sm["depth1_paths"],
        "depth2_paths": sm["depth2_paths"],
        "unlock_class_hits": sm["unlock_class_hits"],
        "r5_controls_killed": r5_kills,
        "ast_invariants": {"bare_asserts": 0, "float_consts": 0, "ast_divs": 0},
        "live_tree_sha256": live_res["deterministic_payload_sha256"],
    }


def _build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="SOP-22 / CS-31 Pure-Q Recursive Forward-Unlock Horizon Explorer",
        allow_abbrev=False,
    )
    ap.add_argument("--self-test", action="store_true", help="Run deterministic R5 + live S178 coupling self-test")
    ap.add_argument("--live-wave22", action="store_true", help="Run live recursive U-1..U-5 expansion across Wave-22 winners")
    ap.add_argument("--seeds", nargs="+", default=list(WAVE22_DEFAULT_SEEDS), help="Seed card IDs or Wave-22 short aliases")
    ap.add_argument("--write", action="store_true", help="Write cartography/UNLOCK_FRONTIER.md and cartography/UNLOCK_TREE.json")
    ap.add_argument("--out-md", type=Path, default=None, help="Override Markdown output path")
    ap.add_argument("--out-json", type=Path, default=None, help="Override JSON output path")
    ap.add_argument("--max-depth1", type=int, default=8, help="Max depth-1 branches expanded per seed")
    ap.add_argument("--max-depth2", type=int, default=4, help="Max depth-2 expansions per depth-1 bridge")
    ap.add_argument("--json", action="store_true", help="Emit canonical JSON to stdout")
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    ap = _build_parser()
    args = ap.parse_args(raw_argv)

    if args.self_test or not raw_argv:
        report = run_self_test(EXPEDITION_ROOT)
        sys.stdout.write(canonical_pretty_json(report))
        return 0

    s178, index, meta = build_corpus_and_index(EXPEDITION_ROOT, include_wave22_winners=True)
    xref = _load_s178_convergence_xref(EXPEDITION_ROOT)
    tree_res = explore_forward_unlocks(
        index,
        s178,
        args.seeds,
        s178_xref=xref,
        max_depth1_per_seed=args.max_depth1,
        max_depth2_per_mid=args.max_depth2,
    )
    md_text = render_unlock_frontier_markdown(tree_res)

    written: dict[str, str] = {}
    if args.write:
        out_md = args.out_md if args.out_md is not None else EXPEDITION_ROOT.joinpath(DEFAULT_OUT_MD_REL)
        out_json = args.out_json if args.out_json is not None else EXPEDITION_ROOT.joinpath(DEFAULT_OUT_JSON_REL)
        json_sha = atomic_write_bytes_nofollow(out_json, canonical_pretty_json(tree_res).encode("utf-8"), "unlock_tree_json")
        md_sha = atomic_write_text_nofollow(out_md, md_text, "unlock_frontier_md")
        md_rel = str(out_md.resolve().relative_to(EXPEDITION_ROOT.resolve())) if out_md.resolve().is_relative_to(EXPEDITION_ROOT.resolve()) else out_md.name
        json_rel = str(out_json.resolve().relative_to(EXPEDITION_ROOT.resolve())) if out_json.resolve().is_relative_to(EXPEDITION_ROOT.resolve()) else out_json.name
        written = {"out_md_rel": md_rel, "out_md_sha256": md_sha, "out_json_rel": json_rel, "out_json_sha256": json_sha}

    if args.json:
        out_obj = {
            "schema": SCHEMA_UNLOCK_TREE,
            "deterministic_payload_sha256": tree_res["deterministic_payload_sha256"],
            "corpus_meta": meta,
            "written": written,
            "summary": tree_res["payload"]["summary"],
            "top_depth2_unlocks": tree_res["payload"]["top_depth2_unlocks"][:10],
            "seed_summaries": tree_res["payload"]["seed_summaries"],
        }
        sys.stdout.write(canonical_pretty_json(out_obj))
    else:
        sm = tree_res["payload"]["summary"]
        sys.stdout.write(
            f"SOP-22 FORWARD UNLOCK EXPLORER: cards={meta['total_cards']} "
            f"(S178_base={meta['s178_base_cards']}), depth1={sm['depth1_paths']}, "
            f"depth2={sm['depth2_paths']}, det_sha={tree_res['deterministic_payload_sha256']}\n"
        )
        for idx, row in enumerate(tree_res["payload"]["top_depth2_unlocks"][:5], start=1):
            sys.stdout.write(
                f"  #{idx} [{row['law4_status']}] {' -> '.join(row['path'])} "
                f"| Smith EV/cost={row['smith_priority_q']} ({row['smith_priority_dec']})\n"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
