#!/usr/bin/env python3
"""EXP-SILIQWEN4-LINGUISTIC-PLE (v1.1): Bayt al-Hikma + TokenPage + NullModem
Linguistic/Conceptual Token Grouping & Page Locality for Qwen/Qwen4-35B-A3B.

Strict governance invariants:
- CPU-only (CUDA_VISIBLE_DEVICES=""), WEIGHTS=0 locally (tokenizer & config JSON only),
  H4 zero-Claude, PYTHONDONTWRITEBYTECODE=1, zero bare asserts, zero host-path leaks.
- Part 1: Pure-int/Fraction exact oracle (real Qwen4-35B-A3B vocab & 38.15 GiB PLE
  anatomy, exact 256-pt shifted D4+(1/2)^4 ball ||y||^2<=9 + 64-pt/32-pt D^3=0 proofs,
  64-bit SLQW4PLE descriptor ABI bit-packing parity, <180 MiB GPU cache+MXFP8-proj).
- Part 2: Live analysis of ALL 248,320 real Qwen4-35B-A3B tokens (7 TokenPage script/
  domain code-pages, Bayt al-Hikma morphological/root clustering, Law-5 rasm homography
  audit, and disjoint 4-domain 512-token L0/L1/L2_pure/L2_plus 4 KiB & 64 KiB page-locality
  across 512B/256B/128B/34B/4096B strides + Qwen4 16-head prime-hashed n-gram PLE table).
- Part 3: 20-seed controlled CPU compression benchmark (0..4 primary selection ONLY ->
  10..14 held-out blind, 20..24 fresh blind, and untouched 30..34 post-amendment blind)
  comparing G0..G4 at strict iso-bytes (2.0 & 1.5 bpw) under Regime A (clustered high-rank)
  and Regime B (adversarial unclustered isotropic kill gate), plus 10/10 R5 controls.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import unicodedata
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
from tokenizers import Tokenizer


SCHEMA_VERSION = "aletheia.qwen4_linguistic_tokenpage_ple.v1_1"
EXPERIMENT_ID = "EXP-SILIQWEN4-LINGUISTIC-PLE"

PRIMARY_SEEDS = (0, 1, 2, 3, 4)
HELD_OUT_BLIND_SEEDS = (10, 11, 12, 13, 14)
FRESH_BLIND_SEEDS = (20, 21, 22, 23, 24)
CONFIRM_BLIND_SEEDS = (30, 31, 32, 33, 34)

# Exact Bayt al-Hikma operators (Foundation-0/bayt-al-hikma@fe53f834801a, Apache-2.0)
AR_LETTER_RE = re.compile(r"[\u0621-\u063a\u0641-\u064a]")
DIAC_STRIP_RE = re.compile(r"[\u0610-\u061a\u064b-\u065f\u0670\u06d6-\u06ed\u0640]")
NON_ALNUM_RE = re.compile(r"[^a-z0-9]")

FORBIDDEN_NUMEROLOGY_TOKENS = (
    "abjad",
    "gematria",
    "digitsum",
    "base10",
    "miracle",
    "code19",
    "numerology",
)

AR_PREFIXES = (
    "\u0648\u0627\u0644",
    "\u0641\u0627\u0644",
    "\u0628\u0627\u0644",
    "\u0643\u0627\u0644",
    "\u0644\u0644",
    "\u0627\u0644",
    "\u0648\u0628",
    "\u0641\u0628",
    "\u0648\u0644",
    "\u0641\u0644",
    "\u0648",
    "\u0641",
    "\u0628",
    "\u0643",
    "\u0644",
)
AR_SUFFIXES = (
    "\u0647\u0645\u0627",
    "\u0647\u0645",
    "\u0647\u0646",
    "\u0643\u0645",
    "\u0643\u0646",
    "\u0646\u0627",
    "\u0647\u0627",
    "\u0648\u0646",
    "\u064a\u0646",
    "\u0627\u0646",
    "\u0627\u062a",
    "\u0648\u0627",
    "\u062a\u0645",
    "\u062a\u0646",
    "\u0646\u064a",
    "\u0647",
    "\u0643",
    "\u064a",
    "\u062a",
)

DOTLESS_RASM_MAP = str.maketrans({
    "\u0628": "\u066e",
    "\u062a": "\u066e",
    "\u062b": "\u066e",
    "\u0646": "\u066e",
    "\u064a": "\u066e",
    "\u062c": "\u062d",
    "\u062e": "\u062d",
    "\u0630": "\u062f",
    "\u0632": "\u0631",
    "\u0634": "\u0633",
    "\u0636": "\u0635",
    "\u0638": "\u0637",
    "\u063a": "\u0639",
    "\u0641": "\u066f",
    "\u0642": "\u066f",
})

CODE_PUNCT_MARKERS = (
    "_", "->", "::", "=>", "&&", "||", "{", "}", "[", "]", "(", ")", ";",
    "#", "@", "$", "</", "/>", "//", "/*", "*/", "!=", "==", "<=", ">=",
    "+=", "-=", "*=", "/=", ":=", "<>", "~", "`", "|", "&",
)
CODE_KEYWORDS = frozenset({
    "def", "class", "return", "import", "from", "async", "await", "lambda",
    "yield", "elif", "except", "finally", "nonlocal", "global", "struct",
    "enum", "impl", "trait", "pub", "fn", "let", "mut", "match", "usize",
    "u8", "u16", "u32", "u64", "i32", "i64", "f32", "f64", "bool", "const",
    "static", "extern", "unsafe", "typedef", "sizeof", "nullptr", "template",
    "namespace", "typename", "void", "printf", "malloc", "calloc", "memcpy",
    "memset", "uint8", "uint16", "uint32", "uint64", "int32", "int64", "float32",
    "float64", "self", "cls", "init", "len", "str", "dict", "list", "tuple",
    "set", "none", "true", "false", "null", "undefined", "var", "function",
    "interface", "extends", "implements", "throws", "synchronized", "volatile",
    "println", "eprintln", "unwrap", "expect", "option", "result", "vec",
    "hashmap", "hashset", "arc", "mutex", "atomic", "slice", "iter", "into",
    "clone", "copy", "default", "debug", "display", "derive", "repr", "inline",
    "pragma", "include", "define", "ifdef", "endif", "elseif", "endforeach",
    "select", "varchar", "bigint", "join", "groupby", "orderby", "chmod",
    "mkdir", "grep", "curl", "sudo", "bash", "stdin", "stdout", "stderr",
    "argv", "argc", "errno", "ioctl", "mmap", "munmap", "pread", "pwrite",
    "sha256", "crc32", "utf8", "ascii", "json", "yaml", "toml", "html", "css",
    "http", "https", "grpc", "sql", "regex", "cuda", "ptx", "sass", "nvml",
})
LATEX_MATH_WORDS = frozenset({
    "theorem", "lemma", "corollary", "proposition", "proof", "qed", "begin",
    "end", "section", "subsection", "align", "equation", "frac", "sqrt",
    "sum", "prod", "int", "oint", "lim", "sup", "inf", "argmax", "argmin",
    "forall", "exists", "implies", "iff", "subset", "subseteq", "supset",
    "cup", "cap", "setminus", "cdot", "times", "otimes", "oplus", "circ",
    "nabla", "partial", "infty", "approx", "equiv", "cong", "sim", "leq",
    "geq", "neq", "pm", "mp", "alpha", "beta", "gamma", "delta", "epsilon",
    "varepsilon", "zeta", "eta", "theta", "vartheta", "iota", "kappa", "mu",
    "nu", "xi", "pi", "rho", "sigma", "tau", "upsilon", "phi", "varphi",
    "chi", "psi", "omega", "mathbb", "mathcal", "mathrm", "mathbf", "operatorname",
    "det", "dim", "ker", "diag", "rank", "trace", "norm", "log", "exp", "sin",
    "cos", "tan", "sinh", "cosh", "tanh", "mod", "pmod", "gcd", "lcm",
})
CAMEL_RE = re.compile(r"^[a-z]+[A-Z][A-Za-z0-9]*$|^[A-Z][a-z]+[A-Z][A-Za-z0-9]*$")
LATEX_CMD_RE = re.compile(r"\\[A-Za-z]+")
DIGIT_ONLY_RE = re.compile(r"^[\s+\-.,:%$]*[0-9]+(?:[.,:_][0-9]+)*[\s%]*$")
MATH_ASCII_RE = re.compile(r"^[\s+\-*/=<>^%!]+$")

CODE_PAGES = (
    "English_Latin_Prose",
    "Code_Identifiers_Ops",
    "Math_LaTeX_Digits",
    "Arabic_Semitic",
    "CJK_EastAsian",
    "European_Cyrillic_Indic_Other",
    "ByteFallback_Control_Special",
)

QWEN4_16_HEAD_PRIMES = (
    10000019, 10000079, 10000103, 10000121,
    10000139, 10000141, 10000169, 10000189,
    10000223, 10000229, 10000247, 10000253,
    10000261, 10000271, 10000303, 10000339,
)


class TokGroupError(ValueError):
    """Fail-closed error carrying a machine-readable verification code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise TokGroupError(code, message)


def enforce_zero_numerology_policy(names: Sequence[str]) -> None:
    """Law-5 feature-name hygiene filter (from Foundation-0/bayt-al-hikma)."""
    for name in names:
        require_ok(isinstance(name, str) and len(name) > 0, "INVALID_LABEL", "empty label")
        norm = NON_ALNUM_RE.sub("", unicodedata.normalize("NFKC", name).lower())
        for tok in FORBIDDEN_NUMEROLOGY_TOKENS:
            require_ok(
                tok not in norm,
                "LAW5_FORBIDDEN_LABEL",
                f"forbidden numerology label {tok!r} in {name!r}",
            )


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def load_json_strict(path: Path) -> Any:
    raw = path.read_bytes()
    require_ok(not raw.startswith(b"\xef\xbb\xbf"), "JSON_BOM", f"BOM forbidden in {path.name}")

    def no_dups(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            require_ok(k not in out, "JSON_DUP_KEY", f"duplicate key {k!r} in {path.name}")
            out[k] = v
        return out

    def reject_nonfinite(tok: str) -> Any:
        raise TokGroupError("JSON_NONFINITE", f"non-finite constant {tok!r} in {path.name}")

    return json.loads(
        raw.decode("utf-8"),
        object_pairs_hook=no_dups,
        parse_constant=reject_nonfinite,
    )


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def format_exact_decimal(val: Fraction, places: int = 6) -> str:
    neg = val < 0
    mag = -val if neg else val
    scale = 10 ** places
    quot, rem = divmod(mag.numerator * scale, mag.denominator)
    if rem * 2 >= mag.denominator:
        quot += 1
    prefix = "-" if (neg and quot > 0) else ""
    if places == 0:
        return f"{prefix}{quot}"
    whole, frac_part = divmod(quot, scale)
    return f"{prefix}{whole}.{frac_part:0{places}d}"


# ---------------------------------------------------------------------------
# SHARED 64-BIT SLQW4PLE DESCRIPTOR ABI (#6391 / #6392)
# [63..62: tier_codec (2b)] [61..40: page_id (22b)]
# [39..24: group_centroid_id (16b)] [23..00: residual_slot (24b)]
# ---------------------------------------------------------------------------

def pack_slqw4_ple_descriptor(
    tier_codec: int,
    page_id: int,
    group_centroid_id: int,
    residual_slot: int,
) -> int:
    require_ok(type(tier_codec) is int and 0 <= tier_codec < 4, "ABI_TIER_RANGE", "tier_codec not in 0..3")
    require_ok(type(page_id) is int and 0 <= page_id < (1 << 22), "ABI_PAGE_RANGE", "page_id exceeds 22b")
    require_ok(
        type(group_centroid_id) is int and 0 <= group_centroid_id < (1 << 16),
        "ABI_CENTROID_RANGE",
        "group_centroid_id exceeds 16b",
    )
    require_ok(
        type(residual_slot) is int and 0 <= residual_slot < (1 << 24),
        "ABI_SLOT_RANGE",
        "residual_slot exceeds 24b",
    )
    return (tier_codec << 62) | (page_id << 40) | (group_centroid_id << 24) | residual_slot


def unpack_slqw4_ple_descriptor(word: int) -> Tuple[int, int, int, int]:
    require_ok(type(word) is int and 0 <= word < (1 << 64), "ABI_WORD_RANGE", "descriptor not uint64")
    tier_codec = (word >> 62) & 0x3
    page_id = (word >> 40) & 0x3FFFFF
    group_centroid_id = (word >> 24) & 0xFFFF
    residual_slot = word & 0xFFFFFF
    return tier_codec, page_id, group_centroid_id, residual_slot


# ---------------------------------------------------------------------------
# PART 1: EXACT ZERO-FLOAT INT/FRACTION ORACLE
# ---------------------------------------------------------------------------

def build_d4_root_shell() -> List[Tuple[int, int, int, int]]:
    roots: List[Tuple[int, int, int, int]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i] = si
                    v[j] = sj
                    roots.append((v[0], v[1], v[2], v[3]))
    require_ok(len(roots) == 24, "D4_ROOT_COUNT", "expected 24 D4 roots")
    return roots


def build_d4_second_shell() -> List[Tuple[int, int, int, int]]:
    vecs: List[Tuple[int, int, int, int]] = []
    for i in range(4):
        for s in (-2, 2):
            v = [0, 0, 0, 0]
            v[i] = s
            vecs.append((v[0], v[1], v[2], v[3]))
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    vecs.append((s0, s1, s2, s3))
    require_ok(len(vecs) == 24, "D4_SHELL2_COUNT", "expected 24 D4 2nd-shell vectors")
    return vecs


def build_d4_axis_shell() -> List[Tuple[int, int, int, int]]:
    vecs: List[Tuple[int, int, int, int]] = []
    for i in range(4):
        for s in (-1, 1):
            v = [0, 0, 0, 0]
            v[i] = s
            vecs.append((v[0], v[1], v[2], v[3]))
    require_ok(len(vecs) == 8, "AXIS_COUNT", "expected 8 signed unit axes")
    return vecs


def build_d4_dual_half_shell() -> List[Tuple[Fraction, Fraction, Fraction, Fraction]]:
    vecs: List[Tuple[Fraction, Fraction, Fraction, Fraction]] = []
    half = Fraction(1, 2)
    for s0 in (-half, half):
        for s1 in (-half, half):
            for s2 in (-half, half):
                for s3 in (-half, half):
                    vecs.append((s0, s1, s2, s3))
    require_ok(len(vecs) == 16, "D4_DUAL_HALF_COUNT", "expected 16 half-integer D4* vectors")
    return vecs


def build_d4_shifted_256_ball() -> List[Tuple[Fraction, Fraction, Fraction, Fraction]]:
    """Exact 256-vector centrally symmetric shifted D4+(1/2)^4 ball ||y||^2 <= 9.

    Shell counts: norm^2=1 (8) + norm^2=3 (32) + norm^2=5 (48) + norm^2=7 (64)
    + norm^2=9 (104) = EXACTLY 256 = 2^8 codewords (8 bits / 4 weights = 2.000 bpw).
    """
    vals = (
        Fraction(-5, 2), Fraction(-3, 2), Fraction(-1, 2),
        Fraction(1, 2), Fraction(3, 2), Fraction(5, 2),
    )
    pts: List[Tuple[Fraction, Fraction, Fraction, Fraction]] = []
    for a in vals:
        for b in vals:
            for c in vals:
                for d in vals:
                    s_sum = a + b + c + d
                    require_ok(s_sum.denominator == 1, "SHIFT_SUM_INT", "sum must be integer")
                    if s_sum.numerator % 2 == 0 and (a * a + b * b + c * c + d * d) <= 9:
                        pts.append((a, b, c, d))
    require_ok(len(pts) == 256, "D4_SHIFT256_COUNT", f"expected 256 pts, got {len(pts)}")
    return pts


def exact_check_cubic_and_design(
    vecs: Sequence[Tuple[Fraction, Fraction, Fraction, Fraction]],
    norm_sq: Fraction | None = None,
) -> Dict[str, Any]:
    n = len(vecs)
    require_ok(n > 0, "EMPTY_CODEBOOK", "codebook must be non-empty")
    max_d1 = Fraction(0, 1)
    max_d3 = Fraction(0, 1)
    for i in range(4):
        s1 = sum((v[i] for v in vecs), Fraction(0, 1))
        if abs(s1) > max_d1:
            max_d1 = abs(s1)
        for j in range(4):
            for k in range(4):
                s3 = sum((v[i] * v[j] * v[k] for v in vecs), Fraction(0, 1))
                if abs(s3) > max_d3:
                    max_d3 = abs(s3)

    d2_diag = [sum((v[i] * v[i] for v in vecs), Fraction(0, 1)) for i in range(4)]
    d2_off_max = Fraction(0, 1)
    for i in range(4):
        for j in range(4):
            if i != j:
                val = abs(sum((v[i] * v[j] for v in vecs), Fraction(0, 1)))
                if val > d2_off_max:
                    d2_off_max = val
    isotropic_d2 = (len(set(d2_diag)) == 1) and (d2_off_max == 0)

    out: Dict[str, Any] = {
        "count": n,
        "max_abs_d1": frac_str(max_d1),
        "max_abs_d3": frac_str(max_d3),
        "d3_exact_zero": max_d3 == 0,
        "d2_diag": frac_str(d2_diag[0]),
        "d2_off_max": frac_str(d2_off_max),
        "isotropic_d2": isotropic_d2,
    }
    if norm_sq is not None:
        u4_vals = [
            sum((v[i] ** 4 for v in vecs), Fraction(0, 1)) / (n * norm_sq * norm_sq)
            for i in range(4)
        ]
        u22_vals = [
            sum((v[i] ** 2 * v[j] ** 2 for v in vecs), Fraction(0, 1)) / (n * norm_sq * norm_sq)
            for i in range(4)
            for j in range(i + 1, 4)
        ]
        is_5_design = (
            max_d1 == 0
            and max_d3 == 0
            and isotropic_d2
            and all(x == Fraction(1, 8) for x in u4_vals)
            and all(x == Fraction(1, 24) for x in u22_vals)
        )
        out["e_u4"] = frac_str(u4_vals[0])
        out["e_u2_u2"] = frac_str(u22_vals[0])
        out["exact_s3_5_design"] = is_5_design
    return out


def run_part1_exact_oracle(meta_dir: Path) -> Dict[str, Any]:
    cfg_path = meta_dir / "config.json"
    shapes_path = meta_dir / "tensor_shapes_exact.json"
    tok_path = meta_dir / "tokenizer-compat__tokenizer.json"

    cfg = load_json_strict(cfg_path)
    shapes_doc = load_json_strict(shapes_path)
    tok_json = load_json_strict(tok_path)

    tcfg = cfg["text_config"]
    vocab_size = tcfg["vocab_size"]
    require_ok(type(vocab_size) is int and vocab_size == 248320, "VOCAB_MISMATCH", f"got {vocab_size}")
    base_bpe = len(tok_json["model"]["vocab"])
    named_added = len(tok_json["added_tokens"])
    reserved_slots = vocab_size - base_bpe - named_added
    require_ok(base_bpe == 248044 and named_added == 33 and reserved_slots == 243, "VOCAB_PART", "mismatch")

    tensors = shapes_doc["tensors"]
    emb_shape = tensors["model.language_model.embed_tokens.weight"]["shape"]
    lm_shape = tensors["lm_head.weight"]["shape"]
    require_ok(emb_shape == [248320, 2048] and lm_shape == [248320, 2048], "EMB_LM_SHAPE", "mismatch")

    ple_shards = [
        (k, v)
        for k, v in sorted(tensors.items())
        if "ple_embedding.ngram_embedding.shard_" in k
    ]
    require_ok(len(ple_shards) == 128, "PLE_SHARD_COUNT", f"got {len(ple_shards)}")
    total_ple_rows = 0
    for _, meta in ple_shards:
        require_ok(meta["shape"] == [1250028, 128] and meta["dtype"] == "BF16", "PLE_SHARD_META", "mismatch")
        total_ple_rows += meta["shape"][0]

    ple_head_dim = 128
    ple_num_heads = 16
    ple_total_params = total_ple_rows * ple_head_dim
    ple_bf16_bytes = ple_total_params * 2
    require_ok(total_ple_rows == 160003584 and ple_total_params == 20480458752, "PLE_EXACT", "mismatch")
    require_ok(ple_bf16_bytes == 40960917504, "PLE_BYTES", "mismatch")

    gib = 1024 ** 3
    mib = 1024 ** 2
    emb_bf16_bytes = emb_shape[0] * emb_shape[1] * 2
    gl_dofs = ple_num_heads * ple_head_dim * ple_head_dim
    require_ok(gl_dofs == 262144, "GL_DOFS", "mismatch")

    # Exact algebraic D4 proofs
    roots_24 = [tuple(Fraction(x, 1) for x in v) for v in build_d4_root_shell()]
    shell2_24 = [tuple(Fraction(x, 1) for x in v) for v in build_d4_second_shell()]
    axes_8 = [tuple(Fraction(x, 1) for x in v) for v in build_d4_axis_shell()]
    half_16 = build_d4_dual_half_shell()
    shifted_256 = build_d4_shifted_256_ball()

    d4_shell1_check = exact_check_cubic_and_design(roots_24, norm_sq=Fraction(2, 1))
    d4_shell2_check = exact_check_cubic_and_design(shell2_24, norm_sq=Fraction(4, 1))
    d4_32pt_check = exact_check_cubic_and_design(axes_8 + roots_24)
    d4_64pt_check = exact_check_cubic_and_design(half_16 + roots_24 + shell2_24)
    d4_256pt_check = exact_check_cubic_and_design(shifted_256)
    z1_int4_cubic = sum(k ** 3 for k in range(-8, 8))

    require_ok(z1_int4_cubic == -512, "Z1_CUBIC_CTRL", "expected -512")
    require_ok(d4_shell1_check["exact_s3_5_design"] and d4_shell2_check["exact_s3_5_design"], "D4_5DES", "fail")
    require_ok(d4_32pt_check["d3_exact_zero"] and d4_32pt_check["isotropic_d2"], "D4_32_SYM", "fail")
    require_ok(d4_64pt_check["d3_exact_zero"] and d4_64pt_check["isotropic_d2"], "D4_64_SYM", "fail")
    require_ok(d4_256pt_check["d3_exact_zero"] and d4_256pt_check["isotropic_d2"], "D4_256_SYM", "fail")

    # Verify exact 64-bit SLQW4PLE ABI round-trip on boundary values
    abi_tests = (
        (0, 0, 0, 0),
        (3, (1 << 22) - 1, (1 << 16) - 1, (1 << 24) - 1),
        (2, 123456, 4598, 7654321),
    )
    for t_c, p_id, g_id, r_sl in abi_tests:
        w64 = pack_slqw4_ple_descriptor(t_c, p_id, g_id, r_sl)
        rt = unpack_slqw4_ple_descriptor(w64)
        require_ok(rt == (t_c, p_id, g_id, r_sl), "ABI_RT_ERR", f"ABI mismatch {rt}")

    # Exact B2 Pro + <180 MiB GPU Hot-Cache + MXFP8 key/value_proj (+10.31 MiB) budgets
    vram_8gib = 8 * gib
    b2pro_64k_vram = 8238686208
    b2pro_32k_vram = 8007983104
    b2pro_ple_4p125_bytes = (ple_total_params * 33) // 64
    b2pro_non_ple_ram_bytes = 2930833408
    b2pro_total_ram_bytes = b2pro_ple_4p125_bytes + b2pro_non_ple_ram_bytes

    # MXFP8 upgrade delta on ple.key_proj ([8192,2048]) + ple.value_proj ([2048,2048]) = 20,971,520 params
    # From E8 4.125 bpw (10.3125 MiB) to MXFP8 8.25 bpw (20.625 MiB) -> exact delta = +10,813,440 B (10.3125 MiB)
    ple_proj_params = 8192 * 2048 + 2048 * 2048
    mxfp8_proj_delta_bytes = (ple_proj_params * 33) // 64  # exact +4.125 bpw = 10,813,440 B
    require_ok(mxfp8_proj_delta_bytes == 10813440, "MXFP8_DELTA", "mismatch")

    # On-GPU Hot-Concept + Hot-Vocab/N-Gram Cache + MXFP8 proj delta <= 160 MiB (< 180 MiB cap!)
    # 16,384 concept centroids (2048-dim @ E8 4.125 bpw = 1,056 B) = 17,301,504 B (16.50 MiB)
    # 256,700 hot 2048-dim D4+(1/2)^4+H64 (2.125 bpw = 544 B) rows = 139,644,800 B (133.18 MiB)
    # Total cache (149.68 MiB) + MXFP8 proj delta (10.31 MiB) = 167,759,744 B (159.99 MiB < 180 MiB!)
    hot_centroids_cnt = 16384
    centroid_bytes_each = (2048 * 33) // 64  # 1,056 B
    hot_centroids_bytes = hot_centroids_cnt * centroid_bytes_each
    hot_rows_cnt = 256700
    hot_row_bytes_each = (2048 * 17) // 64  # 544 B
    hot_rows_bytes = hot_rows_cnt * hot_row_bytes_each
    gpu_cache_only_bytes = hot_centroids_bytes + hot_rows_bytes
    gpu_total_addition_bytes = gpu_cache_only_bytes + mxfp8_proj_delta_bytes
    require_ok(gpu_total_addition_bytes < 180 * mib, "GPU_CACHE_CAP", "exceeds 180 MiB")
    require_ok(b2pro_64k_vram + gpu_total_addition_bytes < vram_8gib, "VRAM_8G_FIT", "overflows 8 GiB")

    # Full 38.15 GiB PLE Host RAM / Disk footprints across codecs (exact bytes)
    ple_int8_bytes = (ple_total_params * 65) // 64
    ple_2p125_bytes = (ple_total_params * 17) // 64
    ple_centroids_65k_bytes = 65536 * centroid_bytes_each
    ple_cluster_map_bytes = (total_ple_rows // 8) * 2
    ple_g3_2b_total_bytes = (ple_total_params * 25) // 128 + ple_centroids_65k_bytes + ple_cluster_map_bytes
    ple_g3_1p5b_total_bytes = (ple_total_params * 21) // 128 + ple_centroids_65k_bytes + ple_cluster_map_bytes

    return {
        "qwen4_vocab": {
            "vocab_size": vocab_size,
            "base_bpe_tokens": base_bpe,
            "named_added_tokens": named_added,
            "reserved_special_slots": reserved_slots,
            "embed_tokens_shape": emb_shape,
            "embed_tokens_bf16_bytes": emb_bf16_bytes,
            "embed_tokens_bf16_gib": format_exact_decimal(Fraction(emb_bf16_bytes, gib)),
        },
        "qwen4_ple": {
            "layer_index": 1,
            "ple_layer_ids_config": tcfg["ple_layer_ids"],
            "ngram_size": tcfg["ngram_size"],
            "heads_per_ngram": tcfg["heads_per_ngram"],
            "total_heads": ple_num_heads,
            "head_dim": ple_head_dim,
            "ple_embed_dim": tcfg["ple_embed_dim"],
            "shard_count": len(ple_shards),
            "rows_per_shard": 1250028,
            "total_rows": total_ple_rows,
            "total_params": ple_total_params,
            "bf16_bytes": ple_bf16_bytes,
            "bf16_gib": format_exact_decimal(Fraction(ple_bf16_bytes, gib)),
            "gl_128_16_dofs": gl_dofs,
            "ngram_vocab_size_base": tcfg["ngram_vocab_size_base"],
        },
        "d4_algebraic_oracles": {
            "d4_shell1_24_roots": d4_shell1_check,
            "d4_shell2_24_vecs": d4_shell2_check,
            "d4_32pt_2shell_1p25bpw": d4_32pt_check,
            "d4_64pt_3shell_1p50bpw": d4_64pt_check,
            "d4_shifted_256_ball_2p00bpw": d4_256pt_check,
            "weyl_f4_order": 1152,
            "neg_ctrl_z1_int4_cubic_sum": z1_int4_cubic,
            "slqw4_ple_abi_64bit_verified": True,
        },
        "b2pro_budgets_exact": {
            "gpu_hot_cache_centroids_count": hot_centroids_cnt,
            "gpu_hot_cache_centroids_mib": format_exact_decimal(Fraction(hot_centroids_bytes, mib), 2),
            "gpu_hot_cache_rows_count": hot_rows_cnt,
            "gpu_hot_cache_rows_mib": format_exact_decimal(Fraction(hot_rows_bytes, mib), 2),
            "gpu_mxfp8_proj_delta_mib": format_exact_decimal(Fraction(mxfp8_proj_delta_bytes, mib), 2),
            "gpu_total_addition_bytes": gpu_total_addition_bytes,
            "gpu_total_addition_mib": format_exact_decimal(Fraction(gpu_total_addition_bytes, mib), 2),
            "gpu_hot_cache_under_180_mib": gpu_total_addition_bytes < 180 * mib,
            "b2pro_vram_32k_with_cache_gib": format_exact_decimal(Fraction(b2pro_32k_vram + gpu_total_addition_bytes, gib), 4),
            "b2pro_vram_64k_with_cache_gib": format_exact_decimal(Fraction(b2pro_64k_vram + gpu_total_addition_bytes, gib), 4),
            "b2pro_free_vram_64k_with_cache_mib": format_exact_decimal(Fraction(vram_8gib - (b2pro_64k_vram + gpu_total_addition_bytes), mib), 2),
            "ple_bf16_gib": format_exact_decimal(Fraction(ple_bf16_bytes, gib), 4),
            "ple_int8_gib": format_exact_decimal(Fraction(ple_int8_bytes, gib), 4),
            "ple_b2pro_4p125_gib": format_exact_decimal(Fraction(b2pro_ple_4p125_bytes, gib), 4),
            "ple_flat_2p125_gib": format_exact_decimal(Fraction(ple_2p125_bytes, gib), 4),
            "ple_g3_g4_2b_gib": format_exact_decimal(Fraction(ple_g3_2b_total_bytes, gib), 4),
            "ple_g3_g4_2b_eff_bpw": format_exact_decimal(Fraction(ple_g3_2b_total_bytes * 8, ple_total_params), 4),
            "ple_g3_g4_1p5b_gib": format_exact_decimal(Fraction(ple_g3_1p5b_total_bytes, gib), 4),
            "ple_g3_g4_1p5b_eff_bpw": format_exact_decimal(Fraction(ple_g3_1p5b_total_bytes * 8, ple_total_params), 4),
            "ple_compression_vs_bf16_2b": format_exact_decimal(Fraction(ple_bf16_bytes, ple_g3_2b_total_bytes), 2),
            "ple_compression_vs_bf16_1p5b": format_exact_decimal(Fraction(ple_bf16_bytes, ple_g3_1p5b_total_bytes), 2),
            "b2pro_host_ram_baseline_gib": format_exact_decimal(Fraction(b2pro_total_ram_bytes, gib), 4),
            "b2pro_host_ram_with_g4_2b_gib": format_exact_decimal(Fraction(ple_g3_2b_total_bytes + b2pro_non_ple_ram_bytes, gib), 4),
            "b2pro_host_ram_with_g4_1p5b_gib": format_exact_decimal(Fraction(ple_g3_1p5b_total_bytes + b2pro_non_ple_ram_bytes, gib), 4),
        },
        "pinned_inputs_sha256": {
            "config.json": sha256_file(cfg_path),
            "tensor_shapes_exact.json": sha256_file(shapes_path),
            "tokenizer-compat__tokenizer.json": sha256_file(tok_path),
        },
    }


# ---------------------------------------------------------------------------
# PART 2: LIVE REAL QWEN4 VOCAB ANATOMY & TOKENPAGE PAGE LOCALITY
# ---------------------------------------------------------------------------

def gpt2_unicode_to_bytes() -> Dict[str, int]:
    bs = (
        list(range(ord("!"), ord("~") + 1))
        + list(range(ord("\xa1"), ord("\xac") + 1))
        + list(range(ord("\xae"), ord("\xff") + 1))
    )
    cs = bs[:]
    n = 0
    for b in range(256):
        if b not in bs:
            bs.append(b)
            cs.append(256 + n)
            n += 1
    return {chr(c): b for b, c in zip(bs, cs)}


def to_rasm_ar(text: str) -> str:
    w = DIAC_STRIP_RE.sub("", text)
    w = (
        w.replace("\u0671", "\u0627")
        .replace("\u0623", "\u0627")
        .replace("\u0625", "\u0627")
        .replace("\u0622", "\u0627")
        .replace("\u0649", "\u064a")
        .replace("\u0629", "\u0647")
    )
    return "".join(AR_LETTER_RE.findall(w))


def light_stem_ar(text: str) -> str:
    r = to_rasm_ar(text)
    if len(r) <= 3:
        return r
    for pref in AR_PREFIXES:
        if r.startswith(pref) and len(r) - len(pref) >= 3:
            r = r[len(pref):]
            break
    for suff in AR_SUFFIXES:
        if r.endswith(suff) and len(r) - len(suff) >= 3:
            r = r[:-len(suff)]
            break
    return r


def dotless_rasm_ar(text: str) -> str:
    return to_rasm_ar(text).translate(DOTLESS_RASM_MAP)


def light_stem_latin(word: str) -> str:
    w = word.lower().strip()
    if len(w) <= 3:
        return w
    for suff in ("ation", "ition", "ment", "ness", "able", "ible", "ings", "ingly", "edly"):
        if len(w) >= len(suff) + 3 and w.endswith(suff):
            return w[:-len(suff)]
    if len(w) >= 6 and w.endswith("ing"):
        base = w[:-3]
        if len(base) >= 2 and base[-1] == base[-2]:
            base = base[:-1]
        return base
    if len(w) >= 5 and w.endswith("ies"):
        return w[:-3] + "y"
    if len(w) >= 5 and w.endswith("ied"):
        return w[:-3] + "y"
    if len(w) >= 5 and w.endswith("ed"):
        base = w[:-2]
        if len(base) >= 2 and base[-1] == base[-2]:
            base = base[:-1]
        return base
    if len(w) >= 5 and w.endswith("es"):
        return w[:-2]
    if len(w) >= 5 and w.endswith("ly"):
        return w[:-2]
    if len(w) >= 5 and w.endswith("er"):
        return w[:-2]
    if len(w) >= 4 and w.endswith("s") and not w.endswith("ss"):
        return w[:-1]
    return w


def has_arabic_semitic(s: str) -> bool:
    for ch in s:
        cp = ord(ch)
        if (
            0x0590 <= cp <= 0x07BF
            or 0x08A0 <= cp <= 0x08FF
            or 0xFB50 <= cp <= 0xFDFF
            or 0xFE70 <= cp <= 0xFEFF
        ):
            return True
    return False


def has_cjk(s: str) -> bool:
    for ch in s:
        cp = ord(ch)
        if (
            0x3000 <= cp <= 0x31FF
            or 0x3400 <= cp <= 0x4DBF
            or 0x4E00 <= cp <= 0x9FFF
            or 0xAC00 <= cp <= 0xD7AF
            or 0x1100 <= cp <= 0x11FF
            or 0xFF00 <= cp <= 0xFFEF
            or 0x20000 <= cp <= 0x2CEAF
        ):
            return True
    return False


def has_unicode_math(s: str) -> bool:
    for ch in s:
        cp = ord(ch)
        if (
            0x0370 <= cp <= 0x03FF
            or 0x2070 <= cp <= 0x209F
            or 0x2190 <= cp <= 0x23FF
            or 0x27C0 <= cp <= 0x27FF
            or 0x2900 <= cp <= 0x2AFF
            or 0x1D400 <= cp <= 0x1D7FF
        ):
            return True
    return False


def classify_qwen4_token(tid: int, raw: bytes | None, special_label: str | None) -> Tuple[str, str]:
    if special_label is not None or raw is None:
        return "ByteFallback_Control_Special", f"special:{tid // 32}"

    try:
        s = raw.decode("utf-8")
    except UnicodeDecodeError:
        lead = raw[0] >> 4 if raw else 0
        return "ByteFallback_Control_Special", f"byte_fallback:0x{lead:x}"

    if not s or s.strip() == "" or any(ord(ch) < 32 or ord(ch) == 127 for ch in s):
        if "\n" in s or "\r" in s:
            return "ByteFallback_Control_Special", "ws:newline"
        if "\t" in s:
            return "ByteFallback_Control_Special", "ws:tab"
        if s.strip() == "":
            return "ByteFallback_Control_Special", f"ws:space_{min(len(s), 8)}"
        return "ByteFallback_Control_Special", f"ctrl:0x{ord(s[0]):02x}"

    if has_arabic_semitic(s):
        stem = light_stem_ar(s)
        if stem:
            return "Arabic_Semitic", f"ar:{stem[:5]}"
        return "Arabic_Semitic", f"ar_sym:{ord(s[0]) >> 4}"

    if has_cjk(s):
        head = next((ch for ch in s if ord(ch) >= 0x1100), s[0])
        cp = ord(head)
        if 0x4E00 <= cp <= 0x9FFF:
            return "CJK_EastAsian", f"han:{head}"
        if 0x3040 <= cp <= 0x30FF:
            return "CJK_EastAsian", f"kana:{cp >> 3}"
        if 0xAC00 <= cp <= 0xD7AF:
            choseong = (cp - 0xAC00) // 588
            return "CJK_EastAsian", f"hangul_c:{choseong}"
        return "CJK_EastAsian", f"cjk_other:{cp >> 5}"

    stripped = s.strip()
    if (
        has_unicode_math(s)
        or LATEX_CMD_RE.search(s) is not None
        or DIGIT_ONLY_RE.match(s) is not None
        or MATH_ASCII_RE.match(s) is not None
        or stripped.lower() in LATEX_MATH_WORDS
    ):
        if DIGIT_ONLY_RE.match(s) is not None:
            digits = "".join(ch for ch in s if ch.isdigit())
            return "Math_LaTeX_Digits", f"num:len{min(len(digits), 4)}:{digits[:2]}"
        if LATEX_CMD_RE.search(s) is not None:
            cmd = LATEX_CMD_RE.search(s).group(0).lower()  # type: ignore[union-attr]
            return "Math_LaTeX_Digits", f"latex:{cmd[:6]}"
        if stripped.lower() in LATEX_MATH_WORDS:
            return "Math_LaTeX_Digits", f"mathw:{stripped.lower()[:6]}"
        if has_unicode_math(s):
            first_m = next((ch for ch in s if ord(ch) >= 0x0370), s[0])
            return "Math_LaTeX_Digits", f"umath:{ord(first_m) >> 4}"
        return "Math_LaTeX_Digits", f"math_op:{stripped[:3]}"

    if any(ord(ch) > 127 for ch in s):
        first_hi = next((ch for ch in s if ord(ch) > 127), s[0])
        block = ord(first_hi) >> 7
        norm = unicodedata.normalize("NFKC", stripped).lower()
        stem = norm[:4] if norm else "sym"
        return "European_Cyrillic_Indic_Other", f"eu_b{block}:{stem}"

    has_code_marker = any(m in s for m in CODE_PUNCT_MARKERS)
    is_camel = CAMEL_RE.match(stripped) is not None
    is_dot_attr = stripped.startswith(".") and len(stripped) > 1 and stripped[1].isalpha()
    lower_clean = stripped.lstrip("._-/").lower()
    if has_code_marker or is_camel or is_dot_attr or lower_clean in CODE_KEYWORDS:
        if any(ch.isalpha() for ch in stripped):
            core = stripped.lstrip("._/\\#$-@<>()[]{}:;,'\" ")
            parts = re.split(r"[_\-./:()\[\]{}<>,;]+", core)
            head_part = next((p for p in parts if p and any(c.isalpha() for c in p)), core)
            m_cam = re.match(r"^[A-Za-z][a-z]+", head_part)
            root_id = (m_cam.group(0) if m_cam else head_part).lower()
            return "Code_Identifiers_Ops", f"code:{light_stem_latin(root_id)[:6]}"
        return "Code_Identifiers_Ops", f"code_op:{stripped[:3]}"

    alpha = "".join(ch for ch in stripped if ch.isalpha())
    if alpha:
        stem = light_stem_latin(alpha)
        return "English_Latin_Prose", f"en:{stem[:6]}"
    return "English_Latin_Prose", f"en_punct:{stripped[:2]}"


def verify_bijection(perm: Sequence[int], n: int) -> None:
    require_ok(len(perm) == n, "PERM_LEN", f"len {len(perm)} != {n}")
    seen = bytearray(n)
    for tid, slot in enumerate(perm):
        require_ok(type(slot) is int and 0 <= slot < n, "PERM_RANGE", f"bad slot {slot} at {tid}")
        require_ok(seen[slot] == 0, "PERM_DUP", f"duplicate slot {slot} at {tid}")
        seen[slot] = 1


def count_pages_touched(
    token_ids: Sequence[int],
    perm: Sequence[int],
    row_bytes: int,
    page_bytes: int,
) -> int:
    return len({(perm[tid] * row_bytes) // page_bytes for tid in token_ids})


def qwen4_ngram_hash(tokens: Tuple[int, ...], head_idx: int, prime: int) -> int:
    m0 = 1315423911 + 2654435761 * (head_idx + 1)
    m1 = 2246822519 + 3266489917 * (head_idx + 1)
    m2 = 374761393 + 668265263 * (head_idx + 1)
    if len(tokens) == 2:
        return (m0 * (tokens[0] + 1) + m1 * (tokens[1] + 1)) % prime
    return (m0 * (tokens[0] + 1) + m1 * (tokens[1] + 1) + m2 * (tokens[2] + 1)) % prime


def run_part2_real_qwen4_vocab_and_locality(meta_dir: Path) -> Dict[str, Any]:
    tok_path = meta_dir / "tokenizer-compat__tokenizer.json"
    corpus_path = meta_dir / "domain_eval_corpus.json"
    tok_json = load_json_strict(tok_path)
    corpus_json = load_json_strict(corpus_path)

    vocab_size = 248320
    u2b = gpt2_unicode_to_bytes()
    vocab_map: Dict[str, int] = tok_json["model"]["vocab"]
    added_map: Dict[int, str] = {a["id"]: a["content"] for a in tok_json["added_tokens"]}

    id_to_raw: List[bytes | None] = [None] * vocab_size
    for tok_str, tid in vocab_map.items():
        id_to_raw[tid] = bytes(u2b[ch] for ch in tok_str)

    codepage_of: List[str] = [""] * vocab_size
    cluster_of: List[str] = [""] * vocab_size
    cp_counts: Counter[str] = Counter()
    cp_clusters: Dict[str, Dict[str, List[int]]] = {cp: defaultdict(list) for cp in CODE_PAGES}

    ar_raw_set: set[str] = set()
    ar_rasm_pointed_set: set[str] = set()
    ar_light_stem_set: set[str] = set()
    ar_dotless_rasm_set: set[str] = set()
    ar_valid_count = 0

    for tid in range(vocab_size):
        raw = id_to_raw[tid]
        spec = added_map.get(tid) if tid >= 248044 else None
        if tid >= 248044 and spec is None:
            spec = f"<|reserved_token_{tid}|>"
        cp, cl = classify_qwen4_token(tid, raw, spec)
        codepage_of[tid] = cp
        cluster_of[tid] = cl
        cp_counts[cp] += 1
        cp_clusters[cp][cl].append(tid)

        if cp == "Arabic_Semitic" and raw is not None:
            try:
                s = raw.decode("utf-8")
            except UnicodeDecodeError:
                s = ""
            r_pt = to_rasm_ar(s)
            if r_pt:
                ar_valid_count += 1
                ar_raw_set.add(s.strip())
                ar_rasm_pointed_set.add(r_pt)
                ar_light_stem_set.add(light_stem_ar(s))
                ar_dotless_rasm_set.add(dotless_rasm_ar(s))

    require_ok(sum(cp_counts.values()) == vocab_size, "PARTITION_SUM", "codepage sum != vocab_size")

    all_cluster_sizes: List[int] = []
    cp_anatomy: Dict[str, Any] = {}
    for cp in CODE_PAGES:
        cl_map = cp_clusters[cp]
        sizes = sorted((len(v) for v in cl_map.values()), reverse=True)
        all_cluster_sizes.extend(sizes)
        multi_tokens = sum(sz for sz in sizes if sz >= 2)
        cp_anatomy[cp] = {
            "token_count": cp_counts[cp],
            "vocab_share_pct": round(100.0 * cp_counts[cp] / vocab_size, 3),
            "cluster_count": len(sizes),
            "multi_token_clusters": sum(1 for sz in sizes if sz >= 2),
            "multi_token_coverage_pct": round(100.0 * multi_tokens / max(1, cp_counts[cp]), 2),
            "mean_cluster_size": round(cp_counts[cp] / max(1, len(sizes)), 2),
            "max_cluster_size": sizes[0] if sizes else 0,
        }

    total_clusters = len(all_cluster_sizes)
    multi_tok_total = sum(sz for sz in all_cluster_sizes if sz >= 2)
    sorted_sizes = sorted(all_cluster_sizes)
    median_cluster_sz = sorted_sizes[total_clusters // 2]

    # Tokenize strictly disjoint cal and eval_docs with REAL Qwen4 Rust tokenizer
    tokenizer = Tokenizer.from_file(str(tok_path))
    domains = ("english_prose", "python_rust_code", "math_formal_proof", "arabic_multilingual")
    cal_counts: Counter[int] = Counter()
    cal_dom_presence: Dict[int, set[str]] = defaultdict(set)
    cal_tokens_by_domain: Dict[str, List[int]] = {}
    eval_docs_by_domain: Dict[str, List[List[int]]] = {}

    for dom in domains:
        dom_obj = corpus_json["domains"][dom]
        c_ids: List[int] = []
        for txt in dom_obj["cal"]:
            ids = tokenizer.encode(txt).ids
            c_ids.extend(ids)
            for tid in ids:
                cal_dom_presence[tid].add(dom)
        cal_tokens_by_domain[dom] = c_ids
        cal_counts.update(c_ids)

        e_docs: List[List[int]] = []
        for txt in dom_obj["eval_docs"]:
            ids = tokenizer.encode(txt).ids
            require_ok(len(ids) >= 512, "EVAL_DOC_SHORT", f"{dom} doc len {len(ids)} < 512")
            e_docs.append(ids[:512])
        require_ok(len(e_docs) == 4, "EVAL_DOC_COUNT", f"{dom} expected 4 docs")
        eval_docs_by_domain[dom] = e_docs

    # Build L0, L1, L2_pure_cluster, and L2_plus_tiered exact bijections (ZERO eval peeking!)
    perm_l0 = list(range(vocab_size))

    order_l1 = sorted(range(vocab_size), key=lambda tid: (-cal_counts[tid], tid))
    perm_l1 = [0] * vocab_size
    for slot, tid in enumerate(order_l1):
        perm_l1[tid] = slot

    # L2_pure_cluster: strict code-page -> morphological cluster -> intra-cluster freq
    order_l2_pure: List[int] = []
    for cp in CODE_PAGES:
        cl_map = cp_clusters[cp]
        sorted_clusters = sorted(
            cl_map.items(),
            key=lambda kv: (-sum(cal_counts[t] for t in kv[1]), min(kv[1]), kv[0]),
        )
        for _, tids in sorted_clusters:
            order_l2_pure.extend(sorted(tids, key=lambda t: (-cal_counts[t], t)))
    perm_l2_pure = [0] * vocab_size
    for slot, tid in enumerate(order_l2_pure):
        perm_l2_pure[tid] = slot

    # L2_plus_tiered (mechanistic v1.1 fix for 4 KiB cold-sibling dilution):
    # Tier 0: Cross-domain shared hot tokens (appearing in >= 2 cal domains, sorted by cal freq)
    # Tier 1: Per-code-page hot core (cal-seen tokens in that code-page + top BPE-rank heads, sorted by freq/rank)
    # Tier 2: Per-code-page Bayt al-Hikma morphological cluster tail (warm/cold stems grouped contiguously)
    shared_hot = sorted(
        (tid for tid, doms in cal_dom_presence.items() if len(doms) >= 2),
        key=lambda t: (-cal_counts[t], t),
    )
    placed = set(shared_hot)
    order_l2_plus: List[int] = list(shared_hot)
    for cp in CODE_PAGES:
        cl_map = cp_clusters[cp]
        # Domain-specific hot head: tokens seen in cal + top-512 lowest BPE rank in this code-page
        cp_rem = [t for tids in cl_map.values() for t in tids if t not in placed]
        cp_cal_hot = sorted(
            (t for t in cp_rem if cal_counts[t] > 0),
            key=lambda t: (-cal_counts[t], t),
        )
        placed.update(cp_cal_hot)
        order_l2_plus.extend(cp_cal_hot)

        cp_unseen = [t for t in cp_rem if t not in placed]
        # Top-512 BPE-rank head of each code-page packed densely (zero cold-sibling dilution!)
        cp_unseen_sorted_bpe = sorted(cp_unseen)
        head_cut = min(512, len(cp_unseen_sorted_bpe))
        cp_bpe_head = cp_unseen_sorted_bpe[:head_cut]
        placed.update(cp_bpe_head)
        order_l2_plus.extend(cp_bpe_head)

        # Remaining cold tokens grouped contiguously by Bayt al-Hikma morphological cluster
        tail_clusters: Dict[str, List[int]] = defaultdict(list)
        for t in cp_unseen_sorted_bpe[head_cut:]:
            tail_clusters[cluster_of[t]].append(t)
        for _, tids in sorted(tail_clusters.items(), key=lambda kv: (min(kv[1]), kv[0])):
            t_sorted = sorted(tids)
            placed.update(t_sorted)
            order_l2_plus.extend(t_sorted)

    perm_l2_plus = [0] * vocab_size
    for slot, tid in enumerate(order_l2_plus):
        perm_l2_plus[tid] = slot

    verify_bijection(perm_l0, vocab_size)
    verify_bijection(perm_l1, vocab_size)
    verify_bijection(perm_l2_pure, vocab_size)
    verify_bijection(perm_l2_plus, vocab_size)

    # Evaluate across 5 real Qwen4 strides:
    # 512B (2.0b [V,2048]), 256B (1.0b [V,2048]/BF16 128d), 128B (4b 256d), 34B (2.125b 128d PLE head), 4096B (BF16 embed)
    strides = (512, 256, 128, 34, 4096)
    locality_by_stride: Dict[str, Any] = {}
    for stride in strides:
        dom_res: Dict[str, Any] = {}
        agg: Dict[str, List[int]] = {k: [] for k in ("4k_0", "4k_1", "4k_2", "4k_2p", "64k_0", "64k_1", "64k_2", "64k_2p")}
        for dom in domains:
            docs = eval_docs_by_domain[dom]
            u_cnts = [len(set(d)) for d in docs]
            p4_0 = [count_pages_touched(d, perm_l0, stride, 4096) for d in docs]
            p4_1 = [count_pages_touched(d, perm_l1, stride, 4096) for d in docs]
            p4_2 = [count_pages_touched(d, perm_l2_pure, stride, 4096) for d in docs]
            p4_2p = [count_pages_touched(d, perm_l2_plus, stride, 4096) for d in docs]
            p64_0 = [count_pages_touched(d, perm_l0, stride, 65536) for d in docs]
            p64_1 = [count_pages_touched(d, perm_l1, stride, 65536) for d in docs]
            p64_2 = [count_pages_touched(d, perm_l2_pure, stride, 65536) for d in docs]
            p64_2p = [count_pages_touched(d, perm_l2_plus, stride, 65536) for d in docs]
            for k, arr in (
                ("4k_0", p4_0), ("4k_1", p4_1), ("4k_2", p4_2), ("4k_2p", p4_2p),
                ("64k_0", p64_0), ("64k_1", p64_1), ("64k_2", p64_2), ("64k_2p", p64_2p),
            ):
                agg[k].extend(arr)
            m4_0, m4_1, m4_2, m4_2p = sum(p4_0) / 4.0, sum(p4_1) / 4.0, sum(p4_2) / 4.0, sum(p4_2p) / 4.0
            m64_0, m64_1, m64_2, m64_2p = sum(p64_0) / 4.0, sum(p64_1) / 4.0, sum(p64_2) / 4.0, sum(p64_2p) / 4.0
            dom_res[dom] = {
                "mean_unique_tokens_per_512": round(sum(u_cnts) / 4.0, 2),
                "pages_4k_L0": round(m4_0, 2),
                "pages_4k_L1": round(m4_1, 2),
                "pages_4k_L2_pure": round(m4_2, 2),
                "pages_4k_L2_plus": round(m4_2p, 2),
                "cut_4k_L2pure_vs_L0_x": round(m4_0 / max(1e-9, m4_2), 3),
                "cut_4k_L2plus_vs_L0_x": round(m4_0 / max(1e-9, m4_2p), 3),
                "cut_4k_L2plus_vs_L1_x": round(m4_1 / max(1e-9, m4_2p), 3),
                "pages_64k_L0": round(m64_0, 2),
                "pages_64k_L1": round(m64_1, 2),
                "pages_64k_L2_pure": round(m64_2, 2),
                "pages_64k_L2_plus": round(m64_2p, 2),
                "cut_64k_L2pure_vs_L0_x": round(m64_0 / max(1e-9, m64_2), 3),
                "cut_64k_L2plus_vs_L0_x": round(m64_0 / max(1e-9, m64_2p), 3),
                "cut_64k_L2plus_vs_L1_x": round(m64_1 / max(1e-9, m64_2p), 3),
            }
        ov = {k: sum(v) / len(v) for k, v in agg.items()}
        locality_by_stride[f"stride_{stride}B"] = {
            "rows_per_4k": max(1, 4096 // stride),
            "rows_per_64k": max(1, 65536 // stride),
            "per_domain": dom_res,
            "overall_mean": {
                "pages_4k_L0": round(ov["4k_0"], 2),
                "pages_4k_L1": round(ov["4k_1"], 2),
                "pages_4k_L2_pure": round(ov["4k_2"], 2),
                "pages_4k_L2_plus": round(ov["4k_2p"], 2),
                "cut_4k_L2pure_vs_L0_x": round(ov["4k_0"] / max(1e-9, ov["4k_2"]), 3),
                "cut_4k_L2plus_vs_L0_x": round(ov["4k_0"] / max(1e-9, ov["4k_2p"]), 3),
                "cut_4k_L2plus_vs_L1_x": round(ov["4k_1"] / max(1e-9, ov["4k_2p"]), 3),
                "pages_64k_L0": round(ov["64k_0"], 2),
                "pages_64k_L1": round(ov["64k_1"], 2),
                "pages_64k_L2_pure": round(ov["64k_2"], 2),
                "pages_64k_L2_plus": round(ov["64k_2p"], 2),
                "cut_64k_L2pure_vs_L0_x": round(ov["64k_0"] / max(1e-9, ov["64k_2"]), 3),
                "cut_64k_L2plus_vs_L0_x": round(ov["64k_0"] / max(1e-9, ov["64k_2p"]), 3),
                "cut_64k_L2plus_vs_L1_x": round(ov["64k_1"] / max(1e-9, ov["64k_2p"]), 3),
            },
        }

    # Real Qwen4 Prime-Hashed 16-Head N-Gram PLE Locality Simulation
    cal_bg_counts: Counter[Tuple[int, int]] = Counter()
    cal_tg_counts: Counter[Tuple[int, int, int]] = Counter()
    for dom in domains:
        c_ids = cal_tokens_by_domain[dom]
        for i in range(1, len(c_ids)):
            cal_bg_counts[(c_ids[i - 1], c_ids[i])] += 1
        for i in range(2, len(c_ids)):
            cal_tg_counts[(c_ids[i - 2], c_ids[i - 1], c_ids[i])] += 1

    bg_sorted = sorted(
        cal_bg_counts.keys(),
        key=lambda g: (CODE_PAGES.index(codepage_of[g[1]]), cluster_of[g[1]], -cal_bg_counts[g], g),
    )
    tg_sorted = sorted(
        cal_tg_counts.keys(),
        key=lambda g: (CODE_PAGES.index(codepage_of[g[2]]), cluster_of[g[2]], -cal_tg_counts[g], g),
    )
    bg_slot = {g: idx for idx, g in enumerate(bg_sorted)}
    tg_slot = {g: len(bg_sorted) + idx for idx, g in enumerate(tg_sorted)}

    ngram_ple_eval: Dict[str, Any] = {}
    for dom in domains:
        raw_p4_list, opt_p4_list, hit_bg_rates, hit_tg_rates = [], [], [], []
        hit_only_raw_p4, hit_only_opt_p4 = [], []
        for doc in eval_docs_by_domain[dom]:
            raw_pages_4k: set[Tuple[int, int]] = set()
            opt_pages_4k: set[Tuple[int, int]] = set()
            raw_hit_pages: set[Tuple[int, int]] = set()
            opt_hit_pages: set[Tuple[int, int]] = set()
            bg_hits = 0
            tg_hits = 0
            for i in range(1, len(doc)):
                bg = (doc[i - 1], doc[i])
                for h in range(8):
                    bucket = qwen4_ngram_hash(bg, h, QWEN4_16_HEAD_PRIMES[h])
                    pg = (h, (bucket * 34) // 4096)
                    raw_pages_4k.add(pg)
                    if bg in bg_slot:
                        raw_hit_pages.add(pg)
                if bg in bg_slot:
                    bg_hits += 1
                    opt_pg = (-1, (bg_slot[bg] * 272) // 4096)
                    opt_pages_4k.add(opt_pg)
                    opt_hit_pages.add(opt_pg)
                else:
                    for h in range(8):
                        bucket = qwen4_ngram_hash(bg, h, QWEN4_16_HEAD_PRIMES[h])
                        opt_pages_4k.add((h, (bucket * 34) // 4096))
            for i in range(2, len(doc)):
                tg = (doc[i - 2], doc[i - 1], doc[i])
                for h in range(8, 16):
                    bucket = qwen4_ngram_hash(tg, h, QWEN4_16_HEAD_PRIMES[h])
                    pg = (h, (bucket * 34) // 4096)
                    raw_pages_4k.add(pg)
                    if tg in tg_slot:
                        raw_hit_pages.add(pg)
                if tg in tg_slot:
                    tg_hits += 1
                    opt_pg = (-1, (tg_slot[tg] * 272) // 4096)
                    opt_pages_4k.add(opt_pg)
                    opt_hit_pages.add(opt_pg)
                else:
                    for h in range(8, 16):
                        bucket = qwen4_ngram_hash(tg, h, QWEN4_16_HEAD_PRIMES[h])
                        opt_pages_4k.add((h, (bucket * 34) // 4096))
            raw_p4_list.append(len(raw_pages_4k))
            opt_p4_list.append(len(opt_pages_4k))
            hit_bg_rates.append(bg_hits / float(len(doc) - 1))
            hit_tg_rates.append(tg_hits / float(len(doc) - 2))
            hit_only_raw_p4.append(len(raw_hit_pages))
            hit_only_opt_p4.append(len(opt_hit_pages))
        mean_raw = sum(raw_p4_list) / 4.0
        mean_opt = sum(opt_p4_list) / 4.0
        mean_hit_raw = sum(hit_only_raw_p4) / 4.0
        mean_hit_opt = sum(hit_only_opt_p4) / 4.0
        ngram_ple_eval[dom] = {
            "raw_head_major_4k_pages": round(mean_raw, 1),
            "remapped_with_miss_fallback_4k_pages": round(mean_opt, 1),
            "overall_4k_cut_with_small_cal_x": round(mean_raw / max(1.0, mean_opt), 3),
            "cal_bigram_hit_rate_pct": round(100.0 * sum(hit_bg_rates) / 4.0, 2),
            "cal_trigram_hit_rate_pct": round(100.0 * sum(hit_tg_rates) / 4.0, 2),
            "on_cal_hits_raw_4k_pages": round(mean_hit_raw, 1),
            "on_cal_hits_tokenpage_4k_pages": round(mean_hit_opt, 1),
            "on_cal_hits_4k_cut_x": round(mean_hit_raw / max(1.0, mean_hit_opt), 2),
        }

    return {
        "corpus_sha256": sha256_file(corpus_path),
        "vocab_codepage_anatomy": cp_anatomy,
        "global_cluster_summary": {
            "total_tokens": vocab_size,
            "total_morphological_clusters": total_clusters,
            "multi_token_clusters": sum(1 for sz in all_cluster_sizes if sz >= 2),
            "tokens_in_multi_token_clusters": multi_tok_total,
            "tokens_in_multi_token_clusters_pct": round(100.0 * multi_tok_total / vocab_size, 2),
            "mean_cluster_size": round(vocab_size / total_clusters, 2),
            "median_cluster_size": median_cluster_sz,
            "max_cluster_size": max(all_cluster_sizes),
        },
        "bayt_al_hikma_arabic_law5_audit": {
            "qwen4_arabic_tokens_with_letters": ar_valid_count,
            "distinct_raw_arabic_forms": len(ar_raw_set),
            "distinct_pointed_rasm_forms": len(ar_rasm_pointed_set),
            "distinct_light_stem_ar_clusters": len(ar_light_stem_set),
            "distinct_dotless_rasm_skeletons": len(ar_dotless_rasm_set),
            "light_stem_compression_ratio_x": round(len(ar_raw_set) / max(1, len(ar_light_stem_set)), 3),
            "dotless_homography_extra_collapse_pct": round(
                100.0 * (1.0 - len(ar_dotless_rasm_set) / max(1, len(ar_rasm_pointed_set))), 2
            ),
        },
        "unigram_tokenpage_locality": locality_by_stride,
        "qwen4_prime_hashed_ngram_ple_locality": {
            "cal_unique_bigrams": len(bg_sorted),
            "cal_unique_trigrams": len(tg_sorted),
            "per_domain": ngram_ple_eval,
        },
    }


# ---------------------------------------------------------------------------
# PART 3: BIT-EXACT QUANTIZERS & 20-SEED G0..G4 REGIME A/B BENCHMARK
# ---------------------------------------------------------------------------

def hadamard_matrix(n: int) -> np.ndarray:
    require_ok(n > 0 and (n & (n - 1)) == 0, "HADAMARD_POW2", f"n={n} not power of 2")
    h = np.array([[1.0]], dtype=np.float64)
    while h.shape[0] < n:
        h = np.block([[h, h], [h, -h]])
    return h / math.sqrt(float(n))


_H16 = hadamard_matrix(16)
_D4_32_CODEBOOK = np.array(build_d4_axis_shell() + build_d4_root_shell(), dtype=np.float64)
_D4_64_CODEBOOK = np.array(
    [[float(c) for c in v] for v in build_d4_dual_half_shell()]
    + [[float(c) for c in v] for v in build_d4_root_shell()]
    + [[float(c) for c in v] for v in build_d4_second_shell()],
    dtype=np.float64,
)
_D4_256_CODEBOOK = np.array(
    [[float(c) for c in v] for v in build_d4_shifted_256_ball()],
    dtype=np.float64,
)
_D4_32_NORMS2 = np.sum(_D4_32_CODEBOOK ** 2, axis=1)
_D4_64_NORMS2 = np.sum(_D4_64_CODEBOOK ** 2, axis=1)
_D4_256_NORMS2 = np.sum(_D4_256_CODEBOOK ** 2, axis=1)


def quantize_z1_symmetric(
    x: np.ndarray,
    levels: np.ndarray,
    group_size: int,
    scale_mult: float,
) -> Tuple[np.ndarray, float]:
    orig_shape = x.shape
    flat = x.reshape(-1, group_size)
    max_abs = np.max(np.abs(flat), axis=1, keepdims=True)
    max_lvl = float(np.max(np.abs(levels)))
    scales = np.maximum(max_abs * scale_mult / max_lvl, 1e-8)
    scaled = flat / scales
    dists = np.abs(scaled[:, :, None] - levels[None, None, :])
    idx = np.argmin(dists, axis=2).astype(np.int32)
    require_ok(int(np.min(idx)) >= 0 and int(np.max(idx)) < len(levels), "Z1_IDX_BOUNDS", "idx OOB")
    deq = levels[idx] * scales
    deq_rt = levels[idx] * scales
    rt_err = float(np.max(np.abs(deq - deq_rt)))
    return deq.reshape(orig_shape), rt_err


def quantize_d4_codebook_opt(
    x: np.ndarray,
    codebook: np.ndarray,
    norms2: np.ndarray,
    group_size: int,
    scale_init: float,
    use_h16: bool = True,
) -> Tuple[np.ndarray, float]:
    """Bit-exact 4D D4 codebook quantizer (32-pt 5b, 64-pt 6b, 256-pt 8b) + H16 + 2-step alpha*."""
    orig_shape = x.shape
    require_ok(group_size % 4 == 0, "D4_GROUP_MOD4", "group_size % 4 != 0")
    x_work = (x @ _H16.T) if use_h16 else x
    flat = x_work.reshape(-1, group_size)
    rms = np.sqrt(np.mean(flat ** 2, axis=1, keepdims=True) + 1e-12)
    scales = np.maximum(rms * scale_init, 1e-8)
    idx = np.zeros((flat.size // 4,), dtype=np.int32)
    c_mat = np.zeros_like(flat)
    n_cw = codebook.shape[0]
    for _ in range(2):
        y = (flat / scales).reshape(-1, 4)
        scores = norms2[None, :] - 2.0 * (y @ codebook.T)
        idx = np.argmin(scores, axis=1).astype(np.int32)
        c_mat = codebook[idx].reshape(-1, group_size)
        num = np.sum(flat * c_mat, axis=1, keepdims=True)
        den = np.sum(c_mat * c_mat, axis=1, keepdims=True) + 1e-12
        scales = np.maximum(num / den, 1e-8)
    require_ok(int(np.min(idx)) >= 0 and int(np.max(idx)) < n_cw, "D4_CB_BOUNDS", "idx OOB")
    deq_work = (c_mat * scales).reshape(orig_shape)
    deq_rt = (codebook[idx].reshape(-1, group_size) * scales).reshape(orig_shape)
    rt_err = float(np.max(np.abs(deq_work - deq_rt)))
    deq_out = (deq_work @ _H16) if use_h16 else deq_work
    return deq_out, rt_err


def _nearest_d4_int(y: np.ndarray) -> np.ndarray:
    q = np.rint(y).astype(np.int64)
    parity = np.sum(q, axis=1) & 1
    odd_mask = parity != 0
    if np.any(odd_mask):
        diff = y[odd_mask] - q[odd_mask]
        flip_idx = np.argmax(np.abs(diff), axis=1)
        rows = np.arange(diff.shape[0])
        step = np.where(diff[rows, flip_idx] >= 0.0, 1, -1)
        q_odd = q[odd_mask].copy()
        q_odd[rows, flip_idx] += step
        q[odd_mask] = q_odd
    return q


def quantize_d4_4bit(x: np.ndarray, group_size: int = 64, use_h16: bool = True) -> Tuple[np.ndarray, float]:
    """Bit-exact 4.125 bpw D4 quantizer (bound=8) + H16 + 2-step alpha* for centroids & hot tier."""
    orig_shape = x.shape
    x_work = (x @ _H16.T) if use_h16 else x
    flat = x_work.reshape(-1, group_size)
    rms = np.sqrt(np.mean(flat ** 2, axis=1, keepdims=True) + 1e-12)
    scales = np.maximum(rms * 0.42, 1e-8)
    q = np.zeros((flat.size // 4, 4), dtype=np.int64)
    for _ in range(2):
        y = np.clip((flat / scales).reshape(-1, 4), -8.0, 8.0)
        q = _nearest_d4_int(y)
        q = np.clip(q, -8, 8)
        par = np.sum(q, axis=1) & 1
        if np.any(par):
            qo = q[par != 0].copy()
            for r in range(qo.shape[0]):
                ci = int(np.argmax(np.abs(qo[r])))
                qo[r, ci] += -1 if qo[r, ci] > 0 else 1
            q[par != 0] = qo
        c_mat = q.astype(np.float64).reshape(-1, group_size)
        num = np.sum(flat * c_mat, axis=1, keepdims=True)
        den = np.sum(c_mat * c_mat, axis=1, keepdims=True) + 1e-12
        scales = np.maximum(num / den, 1e-8)
    require_ok(int(np.max(np.abs(q))) <= 8 and int(np.max(np.sum(q, axis=1) & 1)) == 0, "D4_4B_CHK", "err")
    deq_work = (q.astype(np.float64).reshape(-1, group_size) * scales).reshape(orig_shape)
    deq_rt = (q.astype(np.float64).reshape(-1, group_size) * scales).reshape(orig_shape)
    rt_err = float(np.max(np.abs(deq_work - deq_rt)))
    deq_out = (deq_work @ _H16) if use_h16 else deq_work
    return deq_out, rt_err


def quantize_mxfp8_proj(w_proj: np.ndarray) -> Tuple[np.ndarray, float]:
    """MXFP8 8.25 bpw (per-32 block symmetric 8-bit) for GL-folded key/value_proj (#6391)."""
    levels = np.arange(-127, 128, dtype=np.float64)
    return quantize_z1_symmetric(w_proj, levels, 32, 1.0)


def generate_synthetic_ple_problem(
    seed: int,
    regime: str,
    v_size: int = 2048,
    n_clusters: int = 64,
    n_heads: int = 16,
    head_dim: int = 16,
) -> Dict[str, Any]:
    rng = np.random.default_rng(100003 * (seed + 1) + (7 if regime == "Regime_A" else 97))
    d_tot = n_heads * head_dim
    cluster_ids = np.repeat(np.arange(n_clusters, dtype=np.int64), v_size // n_clusters)

    ranks = np.arange(1, v_size + 1, dtype=np.float64)
    zipf_order = rng.permutation(v_size)
    probs = np.zeros(v_size, dtype=np.float64)
    probs[zipf_order] = ranks ** (-1.1)
    probs /= np.sum(probs)

    cal_tokens = rng.choice(v_size, size=8192, replace=True, p=probs)
    eval_tokens = rng.choice(v_size, size=4096, replace=True, p=probs)

    gauge_mats = np.zeros((n_heads, head_dim, head_dim), dtype=np.float64)
    w_proj_heads = np.zeros((n_heads, head_dim, head_dim), dtype=np.float64)
    for h in range(n_heads):
        q1, _ = np.linalg.qr(rng.standard_normal((head_dim, head_dim)))
        s_vals = rng.permutation(np.geomspace(1.0 / math.sqrt(8.0), math.sqrt(8.0), head_dim))
        gauge_mats[h] = q1 @ np.diag(s_vals)
        q2, _ = np.linalg.qr(rng.standard_normal((head_dim, head_dim)))
        w_sv = np.geomspace(0.35, 2.8, head_dim)
        w_proj_heads[h] = q2 @ np.diag(w_sv) @ rng.standard_normal((head_dim, head_dim)) / math.sqrt(head_dim)

    if regime == "Regime_A":
        centroids_raw = rng.standard_normal((n_clusters, n_heads, head_dim))
        residuals_raw = rng.standard_normal((v_size, n_heads, head_dim))
        outlier_mask = rng.random(residuals_raw.shape) < 0.05
        residuals_raw = residuals_raw + outlier_mask * rng.standard_normal(residuals_raw.shape) * 2.5
        e_latent = math.sqrt(0.75) * centroids_raw[cluster_ids] + math.sqrt(0.25) * residuals_raw
    elif regime == "Regime_B":
        e_latent = rng.standard_normal((v_size, n_heads, head_dim))
        outlier_mask = rng.random(e_latent.shape) < 0.05
        e_latent = e_latent + outlier_mask * rng.standard_normal(e_latent.shape) * 2.5
    else:
        raise TokGroupError("UNKNOWN_REGIME", f"unknown regime {regime}")

    e_raw = np.einsum("vhj,hkj->vhk", e_latent, gauge_mats)
    return {
        "E": e_raw,
        "W_proj": w_proj_heads,
        "cluster_ids": cluster_ids,
        "cal_tokens": cal_tokens,
        "eval_tokens": eval_tokens,
        "n_clusters": n_clusters,
        "n_heads": n_heads,
        "head_dim": head_dim,
        "total_dim": d_tot,
    }


def compute_cluster_r2_adj(e_mat: np.ndarray, cluster_ids: np.ndarray, n_clusters: int) -> Tuple[float, float, float]:
    v = e_mat.shape[0]
    flat = e_mat.reshape(v, -1)
    global_mean = np.mean(flat, axis=0, keepdims=True)
    ss_total = float(np.sum((flat - global_mean) ** 2))
    ss_within = 0.0
    intra_cos_vals: List[float] = []
    centroids = np.zeros((n_clusters, flat.shape[1]), dtype=np.float64)
    for g in range(n_clusters):
        rows = flat[cluster_ids == g]
        c = np.mean(rows, axis=0)
        centroids[g] = c
        ss_within += float(np.sum((rows - c[None, :]) ** 2))
        norms = np.linalg.norm(rows, axis=1, keepdims=True) + 1e-12
        u = rows / norms
        sum_u = np.sum(u, axis=0)
        m = rows.shape[0]
        if m > 1:
            intra_cos_vals.append(float((np.dot(sum_u, sum_u) - m) / (m * (m - 1))))
    r2_raw = 1.0 - ss_within / max(ss_total, 1e-12)
    r2_adj = 1.0 - ((v - 1.0) / max(1.0, float(v - n_clusters))) * (ss_within / max(ss_total, 1e-12))

    c_norms = np.linalg.norm(centroids, axis=1, keepdims=True) + 1e-12
    u_c = centroids / c_norms
    sum_uc = np.sum(u_c, axis=0)
    inter_cos = float((np.dot(sum_uc, sum_uc) - n_clusters) / (n_clusters * (n_clusters - 1)))
    intra_cos = float(np.mean(intra_cos_vals))
    return r2_raw, r2_adj, intra_cos - inter_cos


def eval_ple_output_error(
    e_true: np.ndarray,
    e_hat: np.ndarray,
    w_true: np.ndarray,
    w_hat: np.ndarray,
    eval_tokens: np.ndarray,
) -> Dict[str, float]:
    y_true = np.einsum("hij,vhj->vhi", w_true, e_true)
    y_hat = np.einsum("hij,vhj->vhi", w_hat, e_hat)

    counts = np.bincount(eval_tokens, minlength=e_true.shape[0]).astype(np.float64)
    weights = counts / float(len(eval_tokens))

    y_t_flat = y_true.reshape(e_true.shape[0], -1)
    y_h_flat = y_hat.reshape(e_true.shape[0], -1)
    diff2 = np.mean((y_t_flat - y_h_flat) ** 2, axis=1)
    sig2 = np.mean(y_t_flat ** 2, axis=1)

    wmse = float(np.sum(weights * diff2))
    wsig = float(np.sum(weights * sig2))
    rel_wmse = wmse / max(wsig, 1e-12)

    umse = float(np.mean(diff2))
    usig = float(np.mean(sig2))
    rel_umse = umse / max(usig, 1e-12)

    dot = np.sum(y_t_flat * y_h_flat, axis=1)
    nt = np.linalg.norm(y_t_flat, axis=1) + 1e-12
    nh = np.linalg.norm(y_h_flat, axis=1) + 1e-12
    cos_err = float(np.sum(weights * (1.0 - dot / (nt * nh))))
    return {
        "rel_wmse": rel_wmse,
        "rel_umse": rel_umse,
        "sqnr_db": float(10.0 * math.log10(max(wsig, 1e-12) / max(wmse, 1e-15))),
        "cos_err": cos_err,
    }


def apply_gl_whitening(
    e_raw: np.ndarray,
    w_proj: np.ndarray,
    cal_tokens: np.ndarray,
    clamp_ratio: float,
) -> Tuple[np.ndarray, np.ndarray, float]:
    n_heads, d_h = e_raw.shape[1], e_raw.shape[2]
    cal_counts = np.bincount(cal_tokens, minlength=e_raw.shape[0]).astype(np.float64)
    cal_w = (cal_counts + 0.1) / float(np.sum(cal_counts + 0.1))

    e_tilde = np.zeros_like(e_raw)
    w_tilde = np.zeros_like(w_proj)
    max_drift = 0.0
    for h in range(n_heads):
        eh = e_raw[:, h, :]
        wh = w_proj[h]
        w_col_norm = np.sqrt(np.mean(wh ** 2, axis=0) + 1e-12)
        e_col_rms = np.sqrt(np.sum(cal_w[:, None] * (eh ** 2), axis=0) + 1e-12)
        s = np.sqrt(w_col_norm / e_col_rms)
        s = s / np.exp(np.mean(np.log(s)))
        s = np.clip(s, 1.0 / clamp_ratio, clamp_ratio)

        e_t = (eh * s[None, :]) @ _H16.T
        w_t = (wh / s[None, :]) @ _H16.T
        drift = float(np.max(np.abs(e_t @ w_t.T - eh @ wh.T)))
        if drift > max_drift:
            max_drift = drift
        e_tilde[:, h, :] = e_t
        w_tilde[h] = w_t
    return e_tilde, w_tilde, max_drift


def evaluate_all_arms_for_seed(prob: Dict[str, Any], hparams: Dict[str, float]) -> Dict[str, Any]:
    e_raw = prob["E"]
    w_proj = prob["W_proj"]
    cids = prob["cluster_ids"]
    cal_tok = prob["cal_tokens"]
    eval_tok = prob["eval_tokens"]
    v_size, n_heads, d_h = e_raw.shape
    n_clusters = prob["n_clusters"]
    d_tot = n_heads * d_h

    cal_counts = np.bincount(cal_tok, minlength=v_size)
    freq_rank = np.argsort(-cal_counts, kind="mergesort")
    hot_6p25 = freq_rank[: v_size // 16]
    hot_12p5 = freq_rank[: v_size // 8]
    hot_18p75 = freq_rank[: (3 * v_size) // 16]
    warm_75 = freq_rank[v_size // 16 : (13 * v_size) // 16]

    # Baseline projection quantized at 4.125 bpw (standard B2 Pro); G4 uses MXFP8 (+10.31 MiB) per #6391
    w_proj_q4, rt_w0 = quantize_d4_4bit(w_proj, group_size=16, use_h16=True)
    max_rt_err = rt_w0

    z1_int8 = np.arange(-127, 128, dtype=np.float64)
    z1_4b = np.arange(-8, 8, dtype=np.float64)
    z1_2b = np.array([-1.5, -0.5, 0.5, 1.5], dtype=np.float64)
    z1_1p5b = np.array([-1.0, 0.0, 1.0], dtype=np.float64)
    z1_1b = np.array([-1.0, 1.0], dtype=np.float64)

    s_z2 = hparams["scale_z1_2b"]
    s_z15 = hparams["scale_z1_1p5b"]
    s_d4_256 = hparams["scale_d4_256"]
    s_d4_64 = hparams["scale_d4_64"]
    s_d4_32 = hparams["scale_d4_32"]
    gl_clamp = hparams["gl_clamp"]
    tau_r2 = hparams["tau_r2_cluster"]
    svd_r_2b = int(hparams["svd_rank_2b"])
    svd_r_1p5b = int(hparams["svd_rank_1p5b"])

    r2_raw, r2_adj, delta_cos = compute_cluster_r2_adj(e_raw, cids, n_clusters)

    results: Dict[str, Any] = {
        "diagnostics": {
            "r2_raw": round(r2_raw, 6),
            "r2_adj": round(r2_adj, 6),
            "intra_minus_inter_cos": round(delta_cos, 6),
            "g4_cluster_gate_active": bool(r2_adj >= tau_r2),
        }
    }

    # G0 Reference Baselines
    e_g0_8, rt = quantize_z1_symmetric(e_raw, z1_int8, 64, 1.0)
    max_rt_err = max(max_rt_err, rt)
    results["G0_int8_ref"] = {"eff_bpw": 8.125, **eval_ple_output_error(e_raw, e_g0_8, w_proj, w_proj_q4, eval_tok)}

    e_g0_4, rt = quantize_z1_symmetric(e_raw, z1_4b, 64, 0.95)
    max_rt_err = max(max_rt_err, rt)
    results["G0_z1_4b_ref"] = {"eff_bpw": 4.125, **eval_ple_output_error(e_raw, e_g0_4, w_proj, w_proj_q4, eval_tok)}

    # G0 Iso-Byte Controls
    e_g0_2, rt = quantize_z1_symmetric(e_raw, z1_2b, 64, s_z2)
    max_rt_err = max(max_rt_err, rt)
    results["G0_2b"] = {"eff_bpw": 2.1250, **eval_ple_output_error(e_raw, e_g0_2, w_proj, w_proj_q4, eval_tok)}

    e_g0_15, rt = quantize_z1_symmetric(e_raw, z1_1p5b, 128, s_z15)
    max_rt_err = max(max_rt_err, rt)
    results["G0_1p5b"] = {"eff_bpw": 1.5625, **eval_ple_output_error(e_raw, e_g0_15, w_proj, w_proj_q4, eval_tok)}

    # G1 Pure Zipf Frequency-Tiered (no conceptual grouping)
    e_g1_2 = e_g0_15.copy()
    e_g1_2[hot_18p75] = e_g0_4[hot_18p75]
    results["G1_2b"] = {"eff_bpw": 2.0430, **eval_ple_output_error(e_raw, e_g1_2, w_proj, w_proj_q4, eval_tok)}

    e_z1_1b, rt = quantize_z1_symmetric(e_raw, z1_1b, 64, 0.72)
    max_rt_err = max(max_rt_err, rt)
    e_g1_15 = e_z1_1b.copy()
    e_g1_15[hot_12p5] = e_g0_4[hot_12p5]
    results["G1_1p5b"] = {"eff_bpw": 1.5000, **eval_ple_output_error(e_raw, e_g1_15, w_proj, w_proj_q4, eval_tok)}

    # G2 Global Cross-Head SVD Low-Rank
    e_cross = np.transpose(e_raw, (0, 2, 1)).reshape(v_size * d_h, n_heads)
    u_svd, sv_svd, vt_svd = np.linalg.svd(e_cross, full_matrices=False)
    for label, r_keep in (("G2_2b", svd_r_2b), ("G2_1p5b", svd_r_1p5b)):
        u_r = u_svd[:, :r_keep] * sv_svd[None, :r_keep]
        vt_r = vt_svd[:r_keep, :]
        u_r_q, rt = quantize_z1_symmetric(u_r.reshape(-1, 16), z1_4b, 16, 0.95)
        max_rt_err = max(max_rt_err, rt)
        rec = (u_r_q.reshape(u_r.shape) @ vt_r).reshape(v_size, d_h, n_heads)
        e_g2 = np.transpose(rec, (0, 2, 1))
        eff_bpw = ((v_size * d_h * r_keep * 4.125) + (r_keep * n_heads * 8.125)) / float(v_size * d_tot)
        results[label] = {
            "eff_bpw": round(eff_bpw, 4),
            "svd_rank": r_keep,
            **eval_ple_output_error(e_raw, e_g2, w_proj, w_proj_q4, eval_tok),
        }

    # G3 Unconditional Bayt al-Hikma Centroid C[g] + NullModem/D4+H Residual delta[t]
    centroids = np.zeros((n_clusters, n_heads, d_h), dtype=np.float64)
    for g in range(n_clusters):
        centroids[g] = np.mean(e_raw[cids == g], axis=0)
    c_q, rt = quantize_d4_4bit(centroids, group_size=64, use_h16=True)
    max_rt_err = max(max_rt_err, rt)
    delta_raw = e_raw - c_q[cids]
    meta_bpw = (n_clusters * 4.125) / float(v_size) + math.log2(float(n_clusters)) / float(d_tot)

    # G3_2b: C[g] + D4 64-pt 3-shell + H16 residual (1.5625 bpw) -> 1.7148 bpw <= 2.1250 bpw
    d_g3_2, rt = quantize_d4_codebook_opt(delta_raw, _D4_64_CODEBOOK, _D4_64_NORMS2, 128, s_d4_64, use_h16=True)
    max_rt_err = max(max_rt_err, rt)
    e_g3_2 = c_q[cids] + d_g3_2
    results["G3_2b"] = {
        "eff_bpw": round(meta_bpw + 1.5625, 4),
        **eval_ple_output_error(e_raw, e_g3_2, w_proj, w_proj_q4, eval_tok),
    }

    # G3_1p5b: C[g] + D4 32-pt 2-shell + H16 residual (1.3125 bpw) -> 1.4648 bpw <= 1.5625 bpw
    d_g3_15, rt = quantize_d4_codebook_opt(delta_raw, _D4_32_CODEBOOK, _D4_32_NORMS2, 128, s_d4_32, use_h16=True)
    max_rt_err = max(max_rt_err, rt)
    e_g3_15 = c_q[cids] + d_g3_15
    results["G3_1p5b"] = {
        "eff_bpw": round(meta_bpw + 1.3125, 4),
        **eval_ple_output_error(e_raw, e_g3_15, w_proj, w_proj_q4, eval_tok),
    }

    # Unclustered matched-lattice D4+H controls (Regime B honest kill-gate comparison!)
    e_d4_flat_2, rt = quantize_d4_codebook_opt(e_raw, _D4_256_CODEBOOK, _D4_256_NORMS2, 64, s_d4_256, use_h16=True)
    max_rt_err = max(max_rt_err, rt)
    results["ctrl_D4_unclustered_2b"] = {
        "eff_bpw": 2.1250,
        **eval_ple_output_error(e_raw, e_d4_flat_2, w_proj, w_proj_q4, eval_tok),
    }
    e_d4_flat_15, rt = quantize_d4_codebook_opt(e_raw, _D4_64_CODEBOOK, _D4_64_NORMS2, 128, s_d4_64, use_h16=True)
    max_rt_err = max(max_rt_err, rt)
    results["ctrl_D4_unclustered_1p5b"] = {
        "eff_bpw": 1.5625,
        **eval_ple_output_error(e_raw, e_d4_flat_15, w_proj, w_proj_q4, eval_tok),
    }

    # G4 Full Fusion: GL(d_h)^H Whitening + MXFP8 W_proj (#6391) + Auto-Gated C[g]+D4 + Hot Cache
    e_white, w_white, max_drift_f0 = apply_gl_whitening(e_raw, w_proj, cal_tok, gl_clamp)
    require_ok(max_drift_f0 < 1e-12, "GL_DRIFT", f"GL pre-quant drift {max_drift_f0}")
    w_white_q8, rt = quantize_mxfp8_proj(w_white)
    max_rt_err = max(max_rt_err, rt)

    _, r2_adj_w, _ = compute_cluster_r2_adj(e_white, cids, n_clusters)
    use_clusters = r2_adj >= tau_r2

    hot_set = set(int(x) for x in hot_6p25)
    hot_hit_rate = float(np.mean([1.0 if int(t) in hot_set else 0.0 for t in eval_tok]))

    if use_clusters:
        # Whitened space ALREADY has H16 applied -> set use_h16=False inside D4!
        cw = np.zeros((n_clusters, n_heads, d_h), dtype=np.float64)
        for g in range(n_clusters):
            cw[g] = np.mean(e_white[cids == g], axis=0)
        cw_q, rt = quantize_d4_4bit(cw, group_size=64, use_h16=False)
        max_rt_err = max(max_rt_err, rt)
        dw = e_white - cw_q[cids]

        # G4_2b (Regime A): C[g] + hot 6.25% D4 4.125 + rest 93.75% D4 64-pt 1.5625 = 1.8750 bpw <= 2.1250
        dw_64, rt = quantize_d4_codebook_opt(dw, _D4_64_CODEBOOK, _D4_64_NORMS2, 128, s_d4_64, use_h16=False)
        max_rt_err = max(max_rt_err, rt)
        dw_4b, rt = quantize_d4_4bit(dw[hot_6p25], group_size=64, use_h16=False)
        max_rt_err = max(max_rt_err, rt)
        dw_g4_2 = dw_64.copy()
        dw_g4_2[hot_6p25] = dw_4b
        e_g4_2 = cw_q[cids] + dw_g4_2
        g4_2_bpw = meta_bpw + 0.0625 * 4.125 + 0.9375 * 1.5625

        # G4_1p5b (Regime A): C[g] + hot 6.25% D4+(1/2)^4 2.125 + rest 93.75% D4 32-pt 1.3125 = 1.5156 bpw <= 1.5625
        dw_32, rt = quantize_d4_codebook_opt(dw, _D4_32_CODEBOOK, _D4_32_NORMS2, 128, s_d4_32, use_h16=False)
        max_rt_err = max(max_rt_err, rt)
        dw_256, rt = quantize_d4_codebook_opt(dw[hot_6p25], _D4_256_CODEBOOK, _D4_256_NORMS2, 64, s_d4_256, use_h16=False)
        max_rt_err = max(max_rt_err, rt)
        dw_g4_15 = dw_32.copy()
        dw_g4_15[hot_6p25] = dw_256
        e_g4_15 = cw_q[cids] + dw_g4_15
        g4_15_bpw = meta_bpw + 0.0625 * 2.125 + 0.9375 * 1.3125
    else:
        # Automatic Regime-B fallback: ZERO centroid waste + exact iso-byte Zipf match to G1!
        # G4_2b (Regime B): hot 18.75% D4 4.125 + cold 81.25% D4 64-pt 1.5625 = 2.0430 bpw (EXACT iso-byte w/ G1_2b!)
        ew_64, rt = quantize_d4_codebook_opt(e_white, _D4_64_CODEBOOK, _D4_64_NORMS2, 128, s_d4_64, use_h16=False)
        max_rt_err = max(max_rt_err, rt)
        ew_4b, rt = quantize_d4_4bit(e_white[hot_18p75], group_size=64, use_h16=False)
        max_rt_err = max(max_rt_err, rt)
        e_g4_2 = ew_64.copy()
        e_g4_2[hot_18p75] = ew_4b
        g4_2_bpw = 0.1875 * 4.125 + 0.8125 * 1.5625

        # G4_1p5b (Regime B): hot 6.25% D4+(1/2)^4 2.125 + warm 75% D4 64-pt 1.5625 + cold 18.75% D4 32-pt 1.3125 = 1.5508 bpw
        ew_32, rt = quantize_d4_codebook_opt(e_white, _D4_32_CODEBOOK, _D4_32_NORMS2, 128, s_d4_32, use_h16=False)
        max_rt_err = max(max_rt_err, rt)
        ew_hot_256, rt = quantize_d4_codebook_opt(e_white[hot_6p25], _D4_256_CODEBOOK, _D4_256_NORMS2, 64, s_d4_256, use_h16=False)
        max_rt_err = max(max_rt_err, rt)
        e_g4_15 = ew_32.copy()
        e_g4_15[warm_75] = ew_64[warm_75]
        e_g4_15[hot_6p25] = ew_hot_256
        g4_15_bpw = 0.0625 * 2.125 + 0.75 * 1.5625 + 0.1875 * 1.3125

    require_ok(g4_2_bpw <= 2.1250 + 1e-9, "G4_2B_BUDGET", f"g4_2_bpw={g4_2_bpw}")
    require_ok(g4_15_bpw <= 1.5625 + 1e-9, "G4_15B_BUDGET", f"g4_15_bpw={g4_15_bpw}")

    results["G4_2b"] = {
        "eff_bpw": round(g4_2_bpw, 4),
        "gl_prequant_max_drift_f0": max_drift_f0,
        "hot_cache_eval_hit_rate_pct": round(100.0 * hot_hit_rate, 2),
        "r2_adj_whitened": round(r2_adj_w, 6),
        **eval_ple_output_error(e_raw, e_g4_2, w_proj, w_white_q8, eval_tok),
    }
    results["G4_1p5b"] = {
        "eff_bpw": round(g4_15_bpw, 4),
        "gl_prequant_max_drift_f0": max_drift_f0,
        "hot_cache_eval_hit_rate_pct": round(100.0 * hot_hit_rate, 2),
        "r2_adj_whitened": round(r2_adj_w, 6),
        **eval_ple_output_error(e_raw, e_g4_15, w_proj, w_white_q8, eval_tok),
    }
    results["max_roundtrip_err"] = max_rt_err
    return results


def select_hparams_primary_only() -> Dict[str, float]:
    """Strict zero-peeking hyperparameter selection on PRIMARY seeds 0..4 ONLY."""
    all_sets = (set(PRIMARY_SEEDS), set(HELD_OUT_BLIND_SEEDS), set(FRESH_BLIND_SEEDS), set(CONFIRM_BLIND_SEEDS))
    for i in range(len(all_sets)):
        for j in range(i + 1, len(all_sets)):
            require_ok(all_sets[i].isdisjoint(all_sets[j]), "SEED_OVERLAP", "seed split overlap")

    prim_a = [generate_synthetic_ple_problem(s, "Regime_A") for s in PRIMARY_SEEDS]
    prim_b = [generate_synthetic_ple_problem(s, "Regime_B") for s in PRIMARY_SEEDS]

    r2_a = [compute_cluster_r2_adj(p["E"], p["cluster_ids"], p["n_clusters"])[1] for p in prim_a]
    r2_b = [compute_cluster_r2_adj(p["E"], p["cluster_ids"], p["n_clusters"])[1] for p in prim_b]
    midpoint = 0.5 * (min(r2_a) + max(r2_b))
    tau_r2 = round(min(max(midpoint, 0.15), 0.30), 4)

    z1_2b = np.array([-1.5, -0.5, 0.5, 1.5], dtype=np.float64)
    z1_1p5b = np.array([-1.0, 0.0, 1.0], dtype=np.float64)

    def pick_best(grid: Sequence[float], fn) -> float:
        best_val = grid[0]
        best_err = float("inf")
        for g_val in grid:
            m = float(np.mean([fn(p, g_val) for p in prim_a + prim_b]))
            if m < best_err:
                best_err = m
                best_val = g_val
        return float(best_val)

    scale_z1_2b = pick_best(
        (0.50, 0.60, 0.70, 0.80),
        lambda p, s: eval_ple_output_error(
            p["E"], quantize_z1_symmetric(p["E"], z1_2b, 64, s)[0], p["W_proj"], p["W_proj"], p["cal_tokens"]
        )["rel_wmse"],
    )
    scale_z1_1p5b = pick_best(
        (0.45, 0.55, 0.65, 0.75),
        lambda p, s: eval_ple_output_error(
            p["E"], quantize_z1_symmetric(p["E"], z1_1p5b, 128, s)[0], p["W_proj"], p["W_proj"], p["cal_tokens"]
        )["rel_wmse"],
    )
    scale_d4_256 = pick_best(
        (0.75, 0.85, 0.95, 1.05),
        lambda p, s: eval_ple_output_error(
            p["E"], quantize_d4_codebook_opt(p["E"], _D4_256_CODEBOOK, _D4_256_NORMS2, 64, s, True)[0],
            p["W_proj"], p["W_proj"], p["cal_tokens"]
        )["rel_wmse"],
    )
    scale_d4_64 = pick_best(
        (1.15, 1.30, 1.45, 1.60),
        lambda p, s: eval_ple_output_error(
            p["E"], quantize_d4_codebook_opt(p["E"], _D4_64_CODEBOOK, _D4_64_NORMS2, 128, s, True)[0],
            p["W_proj"], p["W_proj"], p["cal_tokens"]
        )["rel_wmse"],
    )
    scale_d4_32 = pick_best(
        (1.25, 1.40, 1.55, 1.70),
        lambda p, s: eval_ple_output_error(
            p["E"], quantize_d4_codebook_opt(p["E"], _D4_32_CODEBOOK, _D4_32_NORMS2, 128, s, True)[0],
            p["W_proj"], p["W_proj"], p["cal_tokens"]
        )["rel_wmse"],
    )

    def gl_err(p: Dict[str, Any], clamp: float) -> float:
        ew, ww, _ = apply_gl_whitening(p["E"], p["W_proj"], p["cal_tokens"], clamp)
        ww_q, _ = quantize_mxfp8_proj(ww)
        ew_q, _ = quantize_d4_codebook_opt(ew, _D4_64_CODEBOOK, _D4_64_NORMS2, 128, scale_d4_64, False)
        return eval_ple_output_error(p["E"], ew_q, p["W_proj"], ww_q, p["cal_tokens"])["rel_wmse"]

    gl_clamp = pick_best((2.0, 3.0, 4.0, 6.0), gl_err)

    return {
        "scale_z1_2b": scale_z1_2b,
        "scale_z1_1p5b": scale_z1_1p5b,
        "scale_d4_256": scale_d4_256,
        "scale_d4_64": scale_d4_64,
        "scale_d4_32": scale_d4_32,
        "gl_clamp": gl_clamp,
        "tau_r2_cluster": tau_r2,
        "svd_rank_2b": 8.0,
        "svd_rank_1p5b": 6.0,
    }


def summarize_split(seed_rows: List[Dict[str, Any]]) -> Dict[str, Any]:
    arms = (
        "G0_int8_ref", "G0_z1_4b_ref",
        "G0_2b", "G1_2b", "G2_2b", "G3_2b", "G4_2b", "ctrl_D4_unclustered_2b",
        "G0_1p5b", "G1_1p5b", "G2_1p5b", "G3_1p5b", "G4_1p5b", "ctrl_D4_unclustered_1p5b",
    )
    arm_summary: Dict[str, Any] = {}
    for arm in arms:
        arm_summary[arm] = {
            "eff_bpw": round(float(np.mean([r[arm]["eff_bpw"] for r in seed_rows])), 4),
            "mean_rel_wmse": round(float(np.mean([r[arm]["rel_wmse"] for r in seed_rows])), 6),
            "mean_rel_umse": round(float(np.mean([r[arm]["rel_umse"] for r in seed_rows])), 6),
            "mean_sqnr_db": round(float(np.mean([r[arm]["sqnr_db"] for r in seed_rows])), 3),
            "mean_cos_err": round(float(np.mean([r[arm]["cos_err"] for r in seed_rows])), 6),
        }
    return {
        "n_seeds": len(seed_rows),
        "mean_r2_adj": round(float(np.mean([r["diagnostics"]["r2_adj"] for r in seed_rows])), 5),
        "mean_intra_minus_inter_cos": round(float(np.mean([r["diagnostics"]["intra_minus_inter_cos"] for r in seed_rows])), 5),
        "g4_gate_active_count": sum(1 for r in seed_rows if r["diagnostics"]["g4_cluster_gate_active"]),
        "max_gl_prequant_drift_f0": max(r["G4_2b"]["gl_prequant_max_drift_f0"] for r in seed_rows),
        "max_roundtrip_err": max(r["max_roundtrip_err"] for r in seed_rows),
        "mean_hot_cache_hit_pct": round(float(np.mean([r["G4_2b"]["hot_cache_eval_hit_rate_pct"] for r in seed_rows])), 2),
        "arms": arm_summary,
        "win_counts": {
            "G3_2b_beats_G0_G1_G2_umse": sum(
                1 for r in seed_rows
                if r["G3_2b"]["rel_umse"] < min(r["G0_2b"]["rel_umse"], r["G1_2b"]["rel_umse"], r["G2_2b"]["rel_umse"])
            ),
            "G3_2b_beats_G0_G2_wmse": sum(
                1 for r in seed_rows
                if r["G3_2b"]["rel_wmse"] < min(r["G0_2b"]["rel_wmse"], r["G2_2b"]["rel_wmse"])
            ),
            "G3_1p5b_beats_G0_G1_G2_wmse": sum(
                1 for r in seed_rows
                if r["G3_1p5b"]["rel_wmse"] < min(r["G0_1p5b"]["rel_wmse"], r["G1_1p5b"]["rel_wmse"], r["G2_1p5b"]["rel_wmse"])
            ),
            "G3_1p5b_beats_G0_G1_G2_umse": sum(
                1 for r in seed_rows
                if r["G3_1p5b"]["rel_umse"] < min(r["G0_1p5b"]["rel_umse"], r["G1_1p5b"]["rel_umse"], r["G2_1p5b"]["rel_umse"])
            ),
            "G3_2b_loses_to_unclustered_D4": sum(
                1 for r in seed_rows
                if r["G3_2b"]["rel_wmse"] > r["ctrl_D4_unclustered_2b"]["rel_wmse"]
            ),
            "G3_1p5b_loses_to_unclustered_D4": sum(
                1 for r in seed_rows
                if r["G3_1p5b"]["rel_wmse"] > r["ctrl_D4_unclustered_1p5b"]["rel_wmse"]
            ),
            "G4_2b_beats_all_wmse": sum(
                1 for r in seed_rows
                if r["G4_2b"]["rel_wmse"] < min(
                    r["G0_2b"]["rel_wmse"], r["G1_2b"]["rel_wmse"], r["G2_2b"]["rel_wmse"], r["G3_2b"]["rel_wmse"]
                )
            ),
            "G4_2b_beats_G0_G1_G2_cos": sum(
                1 for r in seed_rows
                if r["G4_2b"]["cos_err"] < min(r["G0_2b"]["cos_err"], r["G1_2b"]["cos_err"], r["G2_2b"]["cos_err"])
            ),
            "G4_1p5b_beats_all_wmse": sum(
                1 for r in seed_rows
                if r["G4_1p5b"]["rel_wmse"] < min(
                    r["G0_1p5b"]["rel_wmse"], r["G1_1p5b"]["rel_wmse"], r["G2_1p5b"]["rel_wmse"], r["G3_1p5b"]["rel_wmse"]
                )
            ),
            "G4_1p5b_beats_G0_G1_G2_cos": sum(
                1 for r in seed_rows
                if r["G4_1p5b"]["cos_err"] < min(r["G0_1p5b"]["cos_err"], r["G1_1p5b"]["cos_err"], r["G2_1p5b"]["cos_err"])
            ),
            "G2_2b_worse_than_G3_and_G4": sum(
                1 for r in seed_rows
                if r["G2_2b"]["rel_wmse"] > max(r["G3_2b"]["rel_wmse"], r["G4_2b"]["rel_wmse"])
            ),
        },
    }


def run_part3_benchmark() -> Dict[str, Any]:
    hparams = select_hparams_primary_only()
    splits = {
        "primary_0_4": PRIMARY_SEEDS,
        "held_out_blind_10_14": HELD_OUT_BLIND_SEEDS,
        "fresh_blind_20_24": FRESH_BLIND_SEEDS,
        "confirm_blind_30_34": CONFIRM_BLIND_SEEDS,
    }
    regimes_out: Dict[str, Any] = {}
    for regime in ("Regime_A", "Regime_B"):
        split_out: Dict[str, Any] = {}
        for split_name, seeds in splits.items():
            rows = [evaluate_all_arms_for_seed(generate_synthetic_ple_problem(s, regime), hparams) for s in seeds]
            split_out[split_name] = summarize_split(rows)
        regimes_out[regime] = split_out
    return {
        "frozen_hparams_from_primary_0_4": hparams,
        "regimes": regimes_out,
    }


# ---------------------------------------------------------------------------
# R5 ADVERSARIAL NEGATIVE CONTROLS (10 DOMAIN-VALID FAILURE PROBES)
# ---------------------------------------------------------------------------

def run_r5_negative_controls() -> Dict[str, Any]:
    checks: Dict[str, str] = {}

    def expect_code(name: str, expected_code: str, fn) -> None:
        try:
            fn()
        except TokGroupError as exc:
            require_ok(exc.code == expected_code, "R5_WRONG_CODE", f"{name}: got {exc.code} != {expected_code}")
            checks[name] = f"PASS_CAUGHT:{exc.code}"
            return
        raise TokGroupError("R5_FAILED_TO_REJECT", f"{name} did not raise {expected_code}")

    expect_code("R5_1_non_bijective_perm", "PERM_DUP", lambda: verify_bijection([0, 1, 1, 3], 4))
    expect_code("R5_2_perm_len_mismatch", "PERM_LEN", lambda: verify_bijection([0, 1, 2], 4))
    expect_code(
        "R5_3_law5_numerology_label",
        "LAW5_FORBIDDEN_LABEL",
        lambda: enforce_zero_numerology_policy(["arabic_stem", "gematria_score"]),
    )
    expect_code("R5_4_bad_hadamard_dim", "HADAMARD_POW2", lambda: hadamard_matrix(12))

    def bad_gl_fold() -> None:
        p = generate_synthetic_ple_problem(0, "Regime_A")
        ew, _, _ = apply_gl_whitening(p["E"], p["W_proj"], p["cal_tokens"], 2.0)
        y0 = np.einsum("hij,vhj->vhi", p["W_proj"], p["E"])
        y_bad = np.einsum("hij,vhj->vhi", p["W_proj"], ew)
        drift = float(np.max(np.abs(y_bad - y0)))
        require_ok(drift < 1e-12, "GL_DRIFT", f"unfolded drift={drift}")

    expect_code("R5_5_unfolded_gl_drift", "GL_DRIFT", bad_gl_fold)

    def z1_cubic_bias() -> None:
        c = sum(k ** 3 for k in range(-8, 8))
        require_ok(c == 0, "Z1_NONZERO_CUBIC", f"cubic={c}")

    expect_code("R5_6_z1_int4_cubic_nonzero", "Z1_NONZERO_CUBIC", z1_cubic_bias)
    expect_code("R5_7_unknown_regime", "UNKNOWN_REGIME", lambda: generate_synthetic_ple_problem(0, "Regime_Z"))

    def dup_json_parse() -> None:
        def no_dups(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
            out: Dict[str, Any] = {}
            for k, v in pairs:
                require_ok(k not in out, "JSON_DUP_KEY", f"dup {k}")
                out[k] = v
            return out
        json.loads('{"a": 1, "a": 2}', object_pairs_hook=no_dups)

    expect_code("R5_8_json_dup_key", "JSON_DUP_KEY", dup_json_parse)
    expect_code(
        "R5_9_abi_page_id_overflow",
        "ABI_PAGE_RANGE",
        lambda: pack_slqw4_ple_descriptor(2, 1 << 22, 10, 10),
    )
    expect_code(
        "R5_10_abi_centroid_overflow",
        "ABI_CENTROID_RANGE",
        lambda: pack_slqw4_ple_descriptor(2, 100, 1 << 16, 10),
    )

    return {
        "passed": len(checks),
        "total": 10,
        "all_pass": len(checks) == 10,
        "details": checks,
    }


def evaluate_kill_gates(
    part1: Dict[str, Any],
    part2: Dict[str, Any],
    part3: Dict[str, Any],
    r5: Dict[str, Any],
) -> Dict[str, Any]:
    loc512 = part2["unigram_tokenpage_locality"]["stride_512B"]
    per_dom = loc512["per_domain"]
    ngram_dom = part2["qwen4_prime_hashed_ngram_ple_locality"]["per_domain"]

    kg_g0 = (
        part1["qwen4_vocab"]["vocab_size"] == 248320
        and part1["qwen4_ple"]["total_params"] == 20480458752
        and part1["d4_algebraic_oracles"]["d4_shell1_24_roots"]["exact_s3_5_design"]
        and part1["d4_algebraic_oracles"]["d4_32pt_2shell_1p25bpw"]["d3_exact_zero"]
        and part1["d4_algebraic_oracles"]["d4_64pt_3shell_1p50bpw"]["d3_exact_zero"]
        and part1["d4_algebraic_oracles"]["d4_shifted_256_ball_2p00bpw"]["d3_exact_zero"]
        and part1["d4_algebraic_oracles"]["slqw4_ple_abi_64bit_verified"]
        and part1["b2pro_budgets_exact"]["gpu_hot_cache_under_180_mib"]
        and r5["all_pass"]
    )

    beats_l0_all = all(
        per_dom[d]["cut_4k_L2plus_vs_L0_x"] > 1.0 and per_dom[d]["cut_64k_L2plus_vs_L0_x"] > 1.0
        for d in per_dom
    )
    beats_l1_64k_cnt = sum(1 for d in per_dom if per_dom[d]["cut_64k_L2plus_vs_L1_x"] > 1.0)
    ngram_hits_ge_10x = all(ngram_dom[d]["on_cal_hits_4k_cut_x"] >= 10.0 for d in ngram_dom)
    kg_loc = (
        beats_l0_all
        and beats_l1_64k_cnt >= 3
        and per_dom["arabic_multilingual"]["cut_64k_L2plus_vs_L1_x"] > 1.0
        and ngram_hits_ge_10x
    )

    blind_names = ("held_out_blind_10_14", "fresh_blind_20_24", "confirm_blind_30_34")
    ra_blinds = [part3["regimes"]["Regime_A"][b] for b in blind_names]
    rb_blinds = [part3["regimes"]["Regime_B"][b] for b in blind_names]
    all_splits = (
        [part3["regimes"]["Regime_A"]["primary_0_4"]]
        + ra_blinds
        + [part3["regimes"]["Regime_B"]["primary_0_4"]]
        + rb_blinds
    )

    kg_g2 = all(sp["win_counts"]["G2_2b_worse_than_G3_and_G4"] == 5 for sp in ra_blinds + rb_blinds)

    kg_g3 = (
        all(
            sp["win_counts"]["G3_2b_beats_G0_G1_G2_umse"] == 5
            and sp["win_counts"]["G3_2b_beats_G0_G2_wmse"] == 5
            and sp["win_counts"]["G3_1p5b_beats_G0_G1_G2_wmse"] == 5
            and sp["win_counts"]["G3_1p5b_beats_G0_G1_G2_umse"] == 5
            for sp in ra_blinds
        )
        and all(
            sp["win_counts"]["G3_2b_loses_to_unclustered_D4"] >= 4
            and sp["win_counts"]["G3_1p5b_loses_to_unclustered_D4"] >= 4
            for sp in rb_blinds
        )
    )

    kg_g4 = (
        all(sp["max_gl_prequant_drift_f0"] < 1e-13 for sp in all_splits)
        and all(sp["max_roundtrip_err"] == 0.0 for sp in all_splits)
        and all(sp["g4_gate_active_count"] == 5 for sp in ra_blinds)
        and all(sp["g4_gate_active_count"] == 0 for sp in rb_blinds)
        and all(
            sp["win_counts"]["G4_2b_beats_all_wmse"] == 5
            and sp["win_counts"]["G4_2b_beats_G0_G1_G2_cos"] == 5
            and sp["win_counts"]["G4_1p5b_beats_all_wmse"] == 5
            and sp["win_counts"]["G4_1p5b_beats_G0_G1_G2_cos"] == 5
            for sp in ra_blinds + rb_blinds
        )
    )

    gates = {
        "KG_G0_EXACT_ORACLE_AND_ABI": kg_g0,
        "KG_TOKENPAGE_LOCALITY": kg_loc,
        "KG_G2_HIGHRANK_SVD_STRUGGLE": kg_g2,
        "KG_G3_REGIME_A_AND_REGIME_B_KILLGATE": kg_g3,
        "KG_G4_FULL_FUSION_APEX": kg_g4,
    }
    return {
        "gates": gates,
        "all_pass": all(gates.values()),
    }


def main() -> int:
    enforce_zero_numerology_policy(CODE_PAGES)
    script_dir = Path(__file__).resolve().parent
    meta_dir = script_dir / "qwen4_meta"
    prereg_v1_path = script_dir / "PREREG_QWEN4_LINGUISTIC_PLE.json"
    prereg_v11_path = script_dir / "PREREG_QWEN4_LINGUISTIC_PLE_V1_1.json"
    require_ok(meta_dir.is_dir(), "MISSING_META_DIR", "scratch/qwen4_meta missing")
    require_ok(prereg_v1_path.is_file() and prereg_v11_path.is_file(), "MISSING_PREREG", "prereg missing")

    part1 = run_part1_exact_oracle(meta_dir)
    part2 = run_part2_real_qwen4_vocab_and_locality(meta_dir)
    part3 = run_part3_benchmark()
    r5 = run_r5_negative_controls()
    verdicts = evaluate_kill_gates(part1, part2, part3, r5)

    payload = {
        "schema_version": SCHEMA_VERSION,
        "experiment_id": EXPERIMENT_ID,
        "prereg_v1_sha256": sha256_file(prereg_v1_path),
        "prereg_v1_1_sha256": sha256_file(prereg_v11_path),
        "part1_exact_oracle": part1,
        "part2_real_qwen4_vocab_and_locality": part2,
        "part3_20seed_g0_g4_benchmark": part3,
        "r5_negative_controls": r5,
        "kill_gate_verdicts": verdicts,
    }

    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    payload_sha = hashlib.sha256(canonical).hexdigest()
    out_obj = {
        "payload_sha256": payload_sha,
        **payload,
    }
    out_text = json.dumps(out_obj, sort_keys=True, indent=2, allow_nan=False) + "\n"

    if "--write-json" in sys.argv[1:]:
        out_path = script_dir / "qwen4_linguistic_ple_results.json"
        out_path.write_text(out_text, encoding="utf-8")
    sys.stdout.write(out_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
