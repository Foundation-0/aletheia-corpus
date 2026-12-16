#!/usr/bin/env python3
"""Fail-closed Org/Repo Taxonomy Router Gate (LPI-122 / SOP-26).

Enforces the PI repository taxonomy across all expedition pushes and PRs:
  - Foundation-0/f0       : Mapping / index / registry / cross-link stubs ONLY.
                            Blocks AI/ML, silicon, and domain study/code dumps.
  - Foundation-0/silic0n  : Silicon, hardware, arithmetic substrate, compute tech.
  - Moissanite-Labs/*     : AI lab (ALL AI/ML-specific studies/code: quant, KV,
                            serving, MoE, adapters, interp, training, RL, kernels).
  - Foundation-0/*        : STEM frontier science org (pure math, physics theory,
                            historical STEM heritage, formal archives, verifier).
  - aska-physical/*       : Applied materials, physical devices, power grid,
                            photonics/MZI/fab, control hardware, manufacturing.

Exit codes:
  0 : PASS (target org/repo matches classified domain & artifact kind)
  2 : BLOCKED / MISMATCH (fail-closed taxonomy violation or unknown org/repo)
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import asdict, dataclass
from typing import Iterable, Sequence

SCHEMA = "aletheia.org_repo_router_gate.v1"

ALLOWED_KINDS = frozenset(
    {
        "index",
        "map",
        "manifest",
        "stub",
        "crosslink",
        "registry",
        "study",
        "code",
        "library",
        "kernel",
        "paper",
        "experiment",
        "tooling",
        "archive",
    }
)

INDEX_KINDS = frozenset({"index", "map", "manifest", "stub", "crosslink", "registry"})

F0_DISALLOWED_PATH_RE = re.compile(
    r"(?:^|/)(?:studies|experiments|benchmarks|src|lib|siliquant|exact_stability|"
    r"adapter_commutator|kernels|probes)/|"
    r"\.(?:py|cu|cuh|c|cc|cpp|h|hpp|rs|lean|v|sv|tex|pdf)$",
    re.IGNORECASE,
)

F0_ALLOWED_INDEX_PATH_RE = re.compile(
    r"(?:^|/)(?:README\.md|INDEX\.md|MAP\.md|CATALOG\.md|REGISTRY\.md|"
    r"CROSS_LINKS\.md|MIGRATION\.md|SHA256SUMS|index\.json|catalog\.json|"
    r"manifest\.json|entries/[^/]+\.(?:md|json)|maps/[^/]+\.(?:md|json)|"
    r"site/[^/]+\.(?:md|json))$",
    re.IGNORECASE,
)

# Domain pattern rules (ordered by specificity; exact word/phrase boundaries).
AI_ML_RE = re.compile(
    r"\b(?:"
    r"llm|vlm|transformer|attention|softmax|kv[-_ ]?cache|kv[-_ ]?quant|"
    r"paged[-_ ]?kv|prefill|decode|pd[-_ ]?disagg|speculative[-_ ]?decod\w*|"
    r"spec[-_ ]?decode|moe|mixture[-_ ]?of[-_ ]?experts|router[-_ ]?quant|"
    r"lora|qlora|adapter|weight[-_ ]?edit|ties[-_ ]?merg\w*|dare[-_ ]?merg\w*|"
    r"quantiz\w*|int2|int3|int4|fp4|nvfp4|mxfp8|e2m1|gguf|siliquant|pc[-_ ]?wsc|"
    r"looped[-_ ]?lm|loop[-_ ]?dropout|muon|newton[-_ ]?schulz|grpo|rlhf|"
    r"continual[-_ ]?learn\w*|sleep[-_ ]?cl|sleep[-_ ]?paper|mechanistic|"
    r"transverse[-_ ]?interp|interpretability|logit|perplexity|tokeniz\w*|"
    r"embedding|fine[-_ ]?tun\w*|qat|triton|flash[-_ ]?attention|flash[-_ ]?hadamard|"
    r"turboquant|spectralquant|m2ml|ml[-_ ]?guard|serving[-_ ]?guard|"
    r"training[-_ ]?guard|activation[-_ ]?quant|weight[-_ ]?quant|hone|holosphere"
    r")\b",
    re.IGNORECASE,
)

SILICON_RE = re.compile(
    r"\b(?:"
    r"silic0n|silicon|rtl|verilog|systemverilog|asic|fpga|wafer|transistor|"
    r"cmos|microarch\w*|isa|alu|fpu|ieee[-_ ]?754|binary16|binary32|binary64|"
    r"fma[-_ ]?unit|round[-_ ]?to[-_ ]?nearest|ulp|carry[-_ ]?chain|"
    r"sram|hbm|dram|cache[-_ ]?line|l3[-_ ]?cache|sm_100|sm_120|ptx|hmma|"
    r"hardware[-_ ]?accel\w*|compute[-_ ]?substrate|adc|dac[-_ ]?array|"
    r"silicon[-_ ]?photonic|chiplet|interconnect|wire[-_ ]?delay"
    r")\b",
    re.IGNORECASE,
)

APPLIED_PHYSICAL_RE = re.compile(
    r"\b(?:"
    r"power[-_ ]?grid|ieee[-_ ]?(?:14|30|57|118)|kron[-_ ]?swing|pmu|"
    r"optimal[-_ ]?power[-_ ]?flow|opf|ipm[-_ ]?kkt|bus[-_ ]?system|"
    r"networked[-_ ]?control|ncs[-_ ]?packet|packet[-_ ]?drop|actuator|"
    r"photonic|clements|reck|mzi|mach[-_ ]?zehnder|waveguide|cavity|"
    r"exceptional[-_ ]?point|ep2|ep3|optical[-_ ]?fab|optifab|metasurface|"
    r"cfrp|composite|material\w*|manufacturing|cad|blueprint[-_ ]?quote|"
    r"mechanical|structural|thermal[-_ ]?device|sensor[-_ ]?array|physical[-_ ]?device"
    r")\b",
    re.IGNORECASE,
)

PURE_STEM_RE = re.compile(
    r"\b(?:"
    r"pure[-_ ]?math|number[-_ ]?theory|fermat[-_ ]?quotient|zarankiewicz|"
    r"smith[-_ ]?normal[-_ ]?form|farkas|rational[-_ ]?abc|trifference|"
    r"riesz|coulomb|maxwell[-_ ]?charges|orthoplex|lasserre|reznick|"
    r"quasimodular|elliptic[-_ ]?curve|weierstrass|fuss[-_ ]?catalan|"
    r"schur[-_ ]?complement|sylvester[-_ ]?inertia|fejer[-_ ]?riesz|"
    r"bayt[-_ ]?al[-_ ]?hikma|kashi|tusi|haytham|biruni|battani|yunus|"
    r"historical[-_ ]?math|sexagesimal|nandana|pure[-_ ]?init|lean[-_ ]?4|"
    r"ground0|archive[-_ ]?dossier|aletheia[-_ ]?audit|verge|gfq[-_ ]?code|"
    r"incentre[-_ ]?lattice|point[-_ ]?charge|continuum|quotient[-_ ]?lp"
    r")\b",
    re.IGNORECASE,
)

# Sub-repo hints inside Moissanite-Labs
MOISSANITE_INTERP_RE = re.compile(
    r"\b(?:interp\w*|transverse|adapter|weight[-_ ]?edit|commutator|ties|dare|"
    r"consolidation|sleep[-_ ]?cl|sleep[-_ ]?paper|looped[-_ ]?lm|loop[-_ ]?dropout|"
    r"shield\w*|a_safe|exact[-_ ]?stability|holonomy|braid)\b",
    re.IGNORECASE,
)
MOISSANITE_KERNEL_RE = re.compile(
    r"\b(?:cuda|ptx|triton|hmma|gemm|cutlass|sm_100|sm_120|silikernels|c11[-_ ]?kernel)\b",
    re.IGNORECASE,
)
MOISSANITE_HONE_RE = re.compile(
    r"\b(?:hone|iterative[-_ ]?refinement|ternary[-_ ]?l3)\b",
    re.IGNORECASE,
)
MOISSANITE_HOLO_RE = re.compile(
    r"\b(?:holosphere|caelis|spectral[-_ ]?retriev\w*)\b",
    re.IGNORECASE,
)

KNOWN_FOUNDATION0_REPOS = frozenset(
    {
        "f0",
        "silic0n",
        "math0",
        "quotient-lp-bounds",
        "gfq-codes",
        "incentre-lattices",
        "point-charges",
        "continuum",
        "bi0",
        "bayt-al-hikma",
        "ground0",
        "aletheia",
        "verge",
        "aletheia-corpus",
        "cave-expedition",
        "rigid-realizations",
        "fractals",
        "grav",
        "spec",
    }
)


@dataclass(frozen=True)
class RouteDecision:
    allowed: bool
    exit_code: int
    repo: str
    org: str
    repo_name: str
    kind: str
    classified_domain: str
    recommended_target: str
    rule_id: str
    reason: str
    matched_signals: dict[str, list[str]]
    disallowed_paths: list[str]


def _unique_matches(pattern: re.Pattern[str], text: str) -> list[str]:
    found: list[str] = []
    seen: set[str] = set()
    for m in pattern.finditer(text):
        tok = m.group(0).lower()
        if tok not in seen:
            seen.add(tok)
            found.append(tok)
    return found


def _recommend_moissanite_repo(text: str) -> str:
    if MOISSANITE_KERNEL_RE.search(text):
        return "Moissanite-Labs/silikernels"
    if MOISSANITE_HONE_RE.search(text):
        return "Moissanite-Labs/hone"
    if MOISSANITE_HOLO_RE.search(text):
        return "Moissanite-Labs/holosphere"
    if MOISSANITE_INTERP_RE.search(text) and not re.search(
        r"\b(?:kv[-_ ]?cache|kv[-_ ]?quant|paged[-_ ]?kv|pd[-_ ]?disagg|moe|"
        r"speculative|spec[-_ ]?decode|muon|newton[-_ ]?schulz|siliquant)\b",
        text,
        re.IGNORECASE,
    ):
        return "Moissanite-Labs/transverse-interp"
    return "Moissanite-Labs/siliquant"


def _classify_domain(
    text: str,
    kind: str,
    explicit_domain: str | None = None,
) -> tuple[str, dict[str, list[str]]]:
    signals = {
        "ai_ml": _unique_matches(AI_ML_RE, text),
        "silicon": _unique_matches(SILICON_RE, text),
        "applied_physical": _unique_matches(APPLIED_PHYSICAL_RE, text),
        "pure_stem": _unique_matches(PURE_STEM_RE, text),
    }
    if explicit_domain:
        dom = explicit_domain.strip().lower()
        valid = {"index_map", "ai_ml", "silicon", "applied_physical", "pure_stem"}
        if dom not in valid:
            raise ValueError(f"Unknown --domain {explicit_domain!r}; expected one of {sorted(valid)}")
        return dom, signals

    if kind in INDEX_KINDS:
        return "index_map", signals

    # Priority order enforcing PI taxonomy:
    # 1. Applied physical devices / grids / photonics / manufacturing when no ML model target
    if signals["applied_physical"] and not signals["ai_ml"]:
        return "applied_physical", signals
    # 2. AI/ML-specific studies/code ALWAYS route to Moissanite-Labs/*
    if signals["ai_ml"]:
        return "ai_ml", signals
    # 3. Silicon / hardware / arithmetic compute substrate -> Foundation-0/silic0n
    if signals["silicon"]:
        return "silicon", signals
    # 4. Pure STEM / historical math-physics / formal archives -> Foundation-0/*
    if signals["pure_stem"]:
        return "pure_stem", signals
    return "unknown", signals


def evaluate_route(
    repo: str,
    kind: str,
    topic: str = "",
    paths: Sequence[str] = (),
    explicit_domain: str | None = None,
) -> RouteDecision:
    repo_clean = repo.strip()
    if "/" not in repo_clean or repo_clean.count("/") != 1:
        return RouteDecision(
            allowed=False,
            exit_code=2,
            repo=repo_clean,
            org="",
            repo_name="",
            kind=kind,
            classified_domain="unknown",
            recommended_target="Specify <org>/<repo>",
            rule_id="INVALID_REPO_FORMAT",
            reason=f"Repository {repo_clean!r} must be formatted as '<org>/<repo>'.",
            matched_signals={},
            disallowed_paths=[],
        )

    org, repo_name = repo_clean.split("/", 1)
    kind_clean = kind.strip().lower()
    if kind_clean not in ALLOWED_KINDS:
        return RouteDecision(
            allowed=False,
            exit_code=2,
            repo=repo_clean,
            org=org,
            repo_name=repo_name,
            kind=kind_clean,
            classified_domain="unknown",
            recommended_target=repo_clean,
            rule_id="INVALID_KIND",
            reason=f"Artifact kind {kind_clean!r} not in {sorted(ALLOWED_KINDS)}.",
            matched_signals={},
            disallowed_paths=[],
        )

    combined_text = " ".join([topic.strip(), " ".join(paths)]).strip()
    domain, signals = _classify_domain(combined_text, kind_clean, explicit_domain)

    # Compute canonical recommended target for the classified domain.
    if domain == "index_map":
        rec = "Foundation-0/f0"
    elif domain == "ai_ml":
        rec = _recommend_moissanite_repo(combined_text)
    elif domain == "silicon":
        rec = "Foundation-0/silic0n"
    elif domain == "applied_physical":
        rec = "aska-physical/optifab" if re.search(r"\boptifab\b", combined_text, re.I) else "aska-physical/works"
    elif domain == "pure_stem":
        if re.search(r"\b(?:bayt|kashi|tusi|haytham|biruni|battani|yunus|sexagesimal)\b", combined_text, re.I):
            rec = "Foundation-0/bayt-al-hikma"
        elif re.search(r"\b(?:ground0|dossier|archive)\b", combined_text, re.I):
            rec = "Foundation-0/ground0"
        elif re.search(r"\b(?:aletheia)\b", combined_text, re.I):
            rec = "Foundation-0/aletheia"
        else:
            rec = "Foundation-0/math0"
    else:
        rec = "UNCLASSIFIED (provide explicit --domain or clearer --topic)"

    # Rule 1: Foundation-0/f0 is STRICTLY mapping/index/registry/cross-link ONLY.
    if org == "Foundation-0" and repo_name == "f0":
        bad_paths = [
            p for p in paths if F0_DISALLOWED_PATH_RE.search(p) and not F0_ALLOWED_INDEX_PATH_RE.search(p)
        ]
        if kind_clean not in INDEX_KINDS:
            # Re-classify topic without index override so recommendation points to real home.
            payload_domain, _ = _classify_domain(combined_text, "study", explicit_domain if explicit_domain != "index_map" else None)
            if payload_domain == "ai_ml":
                rec = _recommend_moissanite_repo(combined_text)
            elif payload_domain == "silicon":
                rec = "Foundation-0/silic0n"
            elif payload_domain == "applied_physical":
                rec = "aska-physical/works"
            elif payload_domain == "pure_stem":
                rec = "Foundation-0/math0"
            return RouteDecision(
                allowed=False,
                exit_code=2,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=payload_domain,
                recommended_target=f"{rec} (+ map stub in Foundation-0/f0)",
                rule_id="F0_INDEX_ONLY_BLOCKED",
                reason=(
                    f"Foundation-0/f0 is mapping/index ONLY; kind={kind_clean!r} "
                    f"(domain={payload_domain}) is blocked. Route payload to {rec} "
                    f"and add a lightweight index/map stub to Foundation-0/f0."
                ),
                matched_signals=signals,
                disallowed_paths=bad_paths,
            )
        if bad_paths:
            payload_domain, _ = _classify_domain(combined_text, "study", None)
            if payload_domain == "ai_ml":
                rec = _recommend_moissanite_repo(combined_text)
            elif payload_domain == "silicon":
                rec = "Foundation-0/silic0n"
            elif payload_domain == "applied_physical":
                rec = "aska-physical/works"
            else:
                rec = "Foundation-0/math0"
            return RouteDecision(
                allowed=False,
                exit_code=2,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=payload_domain,
                recommended_target=f"{rec} (+ map stub in Foundation-0/f0)",
                rule_id="F0_PAYLOAD_PATH_BLOCKED",
                reason=(
                    f"Foundation-0/f0 index-only rule blocks study/code payload paths: "
                    f"{bad_paths}. Route payload to {rec}."
                ),
                matched_signals=signals,
                disallowed_paths=bad_paths,
            )
        return RouteDecision(
            allowed=True,
            exit_code=0,
            repo=repo_clean,
            org=org,
            repo_name=repo_name,
            kind=kind_clean,
            classified_domain="index_map",
            recommended_target="Foundation-0/f0",
            rule_id="F0_INDEX_PASS",
            reason="Allowed: Foundation-0/f0 mapping/index/stub update with zero payload dumps.",
            matched_signals=signals,
            disallowed_paths=[],
        )

    # Rule 2: Foundation-0/silic0n = silicon / hardware / compute substrate tech ONLY.
    if org == "Foundation-0" and repo_name == "silic0n":
        if domain == "silicon" or (domain == "index_map" and kind_clean in INDEX_KINDS):
            return RouteDecision(
                allowed=True,
                exit_code=0,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=domain,
                recommended_target="Foundation-0/silic0n",
                rule_id="SILIC0N_PASS",
                reason="Allowed: silicon/hardware/compute-substrate artifact in Foundation-0/silic0n.",
                matched_signals=signals,
                disallowed_paths=[],
            )
        return RouteDecision(
            allowed=False,
            exit_code=2,
            repo=repo_clean,
            org=org,
            repo_name=repo_name,
            kind=kind_clean,
            classified_domain=domain,
            recommended_target=rec,
            rule_id="SILIC0N_MISMATCH",
            reason=(
                f"Foundation-0/silic0n is restricted to silicon/hardware/compute tech; "
                f"classified domain={domain!r} should route to {rec}."
            ),
            matched_signals=signals,
            disallowed_paths=[],
        )

    # Rule 3: Moissanite-Labs/* = AI lab (ALL AI/ML-specific studies/code).
    if org == "Moissanite-Labs":
        if domain == "ai_ml" or kind_clean in INDEX_KINDS:
            return RouteDecision(
                allowed=True,
                exit_code=0,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=domain,
                recommended_target=repo_clean,
                rule_id="MOISSANITE_AI_PASS",
                reason=f"Allowed: AI/ML artifact in Moissanite-Labs ({repo_clean}).",
                matched_signals=signals,
                disallowed_paths=[],
            )
        return RouteDecision(
            allowed=False,
            exit_code=2,
            repo=repo_clean,
            org=org,
            repo_name=repo_name,
            kind=kind_clean,
            classified_domain=domain,
            recommended_target=rec,
            rule_id="MOISSANITE_NON_AI_BLOCKED",
            reason=(
                f"Moissanite-Labs/* is the AI lab; non-AI domain={domain!r} "
                f"must route to {rec}."
            ),
            matched_signals=signals,
            disallowed_paths=[],
        )

    # Rule 4: aska-physical/* = applied materials / devices / grid / manufacturing.
    if org == "aska-physical":
        if domain == "applied_physical" or kind_clean in INDEX_KINDS:
            return RouteDecision(
                allowed=True,
                exit_code=0,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=domain,
                recommended_target=repo_clean,
                rule_id="ASKA_PHYSICAL_PASS",
                reason=f"Allowed: applied materials/devices/grid/manufacturing artifact in {repo_clean}.",
                matched_signals=signals,
                disallowed_paths=[],
            )
        return RouteDecision(
            allowed=False,
            exit_code=2,
            repo=repo_clean,
            org=org,
            repo_name=repo_name,
            kind=kind_clean,
            classified_domain=domain,
            recommended_target=rec,
            rule_id="ASKA_PHYSICAL_MISMATCH",
            reason=(
                f"aska-physical/* is restricted to applied materials/devices/grid/manufacturing; "
                f"domain={domain!r} must route to {rec}."
            ),
            matched_signals=signals,
            disallowed_paths=[],
        )

    # Rule 5: Foundation-0/* (other than f0 & silic0n) = STEM frontier science org.
    if org == "Foundation-0":
        if repo_name == "aletheia-corpus":
            return RouteDecision(
                allowed=True,
                exit_code=0,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=domain,
                recommended_target="Foundation-0/aletheia-corpus",
                rule_id="FOUNDATION0_CORPUS_PASS",
                reason="Allowed: Foundation-0/aletheia-corpus compiled expedition mirror.",
                matched_signals=signals,
                disallowed_paths=[],
            )
        if domain == "ai_ml":
            return RouteDecision(
                allowed=False,
                exit_code=2,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=domain,
                recommended_target=rec,
                rule_id="FOUNDATION0_AI_BLOCKED",
                reason=(
                    f"Foundation-0/* is STEM frontier science; AI/ML artifact "
                    f"must route to {rec}."
                ),
                matched_signals=signals,
                disallowed_paths=[],
            )
        if domain == "silicon":
            return RouteDecision(
                allowed=False,
                exit_code=2,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=domain,
                recommended_target="Foundation-0/silic0n",
                rule_id="FOUNDATION0_SILICON_REDIRECT",
                reason=(
                    f"Silicon/hardware compute-tech artifact in Foundation-0/{repo_name} "
                    f"should route to Foundation-0/silic0n."
                ),
                matched_signals=signals,
                disallowed_paths=[],
            )
        if domain == "applied_physical":
            return RouteDecision(
                allowed=False,
                exit_code=2,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=domain,
                recommended_target=rec,
                rule_id="FOUNDATION0_PHYSICAL_REDIRECT",
                reason=(
                    f"Applied grid/device/materials artifact in Foundation-0/{repo_name} "
                    f"should route to {rec}."
                ),
                matched_signals=signals,
                disallowed_paths=[],
            )
        if domain in {"pure_stem", "index_map"} and (repo_name in KNOWN_FOUNDATION0_REPOS or kind_clean in {"tooling", "archive"}):
            return RouteDecision(
                allowed=True,
                exit_code=0,
                repo=repo_clean,
                org=org,
                repo_name=repo_name,
                kind=kind_clean,
                classified_domain=domain,
                recommended_target=repo_clean,
                rule_id="FOUNDATION0_STEM_PASS",
                reason=f"Allowed: STEM frontier science artifact in {repo_clean}.",
                matched_signals=signals,
                disallowed_paths=[],
            )
        return RouteDecision(
            allowed=False,
            exit_code=2,
            repo=repo_clean,
            org=org,
            repo_name=repo_name,
            kind=kind_clean,
            classified_domain=domain,
            recommended_target=rec,
            rule_id="FOUNDATION0_UNCLASSIFIED_BLOCKED",
            reason=(
                f"Fail-closed: unclassified domain={domain!r} for {repo_clean}; "
                f"pass clearer --topic or explicit --domain."
            ),
            matched_signals=signals,
            disallowed_paths=[],
        )

    # Unknown org -> fail closed
    return RouteDecision(
        allowed=False,
        exit_code=2,
        repo=repo_clean,
        org=org,
        repo_name=repo_name,
        kind=kind_clean,
        classified_domain=domain,
        recommended_target=rec,
        rule_id="UNKNOWN_ORG_BLOCKED",
        reason=f"Fail-closed: unknown organization {org!r} in {repo_clean!r}.",
        matched_signals=signals,
        disallowed_paths=[],
    )


def run_self_test() -> int:
    cases: list[tuple[str, dict[str, object], bool, int, str]] = [
        # (name, kwargs, expected_allowed, expected_rc, expected_rule_id)
        (
            "f0_map_stub_allowed",
            {"repo": "Foundation-0/f0", "kind": "stub", "topic": "cross-link index stub for Moissanite-Labs/siliquant#196", "paths": ["entries/m2ml02.md", "INDEX.md"]},
            True,
            0,
            "F0_INDEX_PASS",
        ),
        (
            "f0_registry_json_allowed",
            {"repo": "Foundation-0/f0", "kind": "index", "topic": "update global catalog index", "paths": ["catalog.json", "SHA256SUMS"]},
            True,
            0,
            "F0_INDEX_PASS",
        ),
        (
            "f0_block_ai_study_m2ml02",
            {"repo": "Foundation-0/f0", "kind": "study", "topic": "Wilkinson quantization caustics FP4 INT2 logit cliffs", "paths": ["studies/wilkinson-quant/verify.py"]},
            False,
            2,
            "F0_INDEX_ONLY_BLOCKED",
        ),
        (
            "f0_block_ai_study_m2ml14_moe",
            {"repo": "Foundation-0/f0", "kind": "study", "topic": "MoE router quantization caustics per-row vs FWHT", "paths": ["studies/moe-router/verify.py"]},
            False,
            2,
            "F0_INDEX_ONLY_BLOCKED",
        ),
        (
            "f0_block_ai_study_m2ml15_muon",
            {"repo": "Foundation-0/f0", "kind": "study", "topic": "Quantized training Muon Newton-Schulz stability", "paths": ["studies/quant-training-ns/verify.py"]},
            False,
            2,
            "F0_INDEX_ONLY_BLOCKED",
        ),
        (
            "f0_block_ai_study_m2ml16_spec_decode",
            {"repo": "Foundation-0/f0", "kind": "study", "topic": "Speculative decoding quantization verification cliff", "paths": ["studies/spec-decode/verify.py"]},
            False,
            2,
            "F0_INDEX_ONLY_BLOCKED",
        ),
        (
            "f0_block_silicon_study_f0_95_hw",
            {"repo": "Foundation-0/f0", "kind": "study", "topic": "IEEE-754 binary64 floating-point storage cliff and FMA rounding", "paths": ["studies/wilkinson-cliffs/verify.py"]},
            False,
            2,
            "F0_INDEX_ONLY_BLOCKED",
        ),
        (
            "f0_block_smuggled_code_as_index",
            {"repo": "Foundation-0/f0", "kind": "index", "topic": "index update with verifier", "paths": ["INDEX.md", "studies/kv-quant/verify.py"]},
            False,
            2,
            "F0_PAYLOAD_PATH_BLOCKED",
        ),
        (
            "silic0n_ieee754_hw_allowed",
            {"repo": "Foundation-0/silic0n", "kind": "study", "topic": "IEEE-754 binary16 binary64 FMA rounding and SRAM carry chain", "paths": ["studies/ieee754-cliffs/verify.py"]},
            True,
            0,
            "SILIC0N_PASS",
        ),
        (
            "silic0n_block_llm_moe",
            {"repo": "Foundation-0/silic0n", "kind": "study", "topic": "MoE router quantization and paged-KV serving policy", "paths": ["studies/moe/verify.py"]},
            False,
            2,
            "SILIC0N_MISMATCH",
        ),
        (
            "moissanite_siliquant_kv_allowed",
            {"repo": "Moissanite-Labs/siliquant", "kind": "code", "topic": "Asymmetric KV quantization allocator and speculative decoding guards", "paths": ["siliquant/asym_kv_allocator.py"]},
            True,
            0,
            "MOISSANITE_AI_PASS",
        ),
        (
            "moissanite_transverse_adapter_allowed",
            {"repo": "Moissanite-Labs/transverse-interp", "kind": "library", "topic": "Weight edit adapter commutator TIES DARE Schur guards", "paths": ["adapter_commutator/guards.py"]},
            True,
            0,
            "MOISSANITE_AI_PASS",
        ),
        (
            "moissanite_block_pure_math",
            {"repo": "Moissanite-Labs/siliquant", "kind": "study", "topic": "Zarankiewicz Farkas duals and Fermat quotient lifts in pure math", "paths": ["studies/zarankiewicz/verify.py"]},
            False,
            2,
            "MOISSANITE_NON_AI_BLOCKED",
        ),
        (
            "moissanite_block_power_grid",
            {"repo": "Moissanite-Labs/transverse-interp", "kind": "study", "topic": "IEEE 118-bus OPF IPM KKT power grid stability", "paths": ["studies/ieee118/verify.py"]},
            False,
            2,
            "MOISSANITE_NON_AI_BLOCKED",
        ),
        (
            "foundation0_math0_pure_math_allowed",
            {"repo": "Foundation-0/math0", "kind": "study", "topic": "Smith normal form parity bank and Zarankiewicz Farkas duals", "paths": ["studies/snf-parity/verify.py"]},
            True,
            0,
            "FOUNDATION0_STEM_PASS",
        ),
        (
            "foundation0_bayt_heritage_allowed",
            {"repo": "Foundation-0/bayt-al-hikma", "kind": "study", "topic": "al-Tusi cubic discriminant al-Haytham mirror al-Biruni Nandana horizon dip", "paths": ["studies/tusi-haytham-biruni/verify.py"]},
            True,
            0,
            "FOUNDATION0_STEM_PASS",
        ),
        (
            "foundation0_math0_block_ai_ml",
            {"repo": "Foundation-0/math0", "kind": "study", "topic": "LLM LoRA adapter quantization commutator and KV-cache serving", "paths": ["studies/lora-kv/verify.py"]},
            False,
            2,
            "FOUNDATION0_AI_BLOCKED",
        ),
        (
            "foundation0_math0_redirect_silicon",
            {"repo": "Foundation-0/math0", "kind": "study", "topic": "ASIC RTL Verilog SRAM carry chain and IEEE-754 FMA unit", "paths": ["studies/sram-rtl/verify.py"]},
            False,
            2,
            "FOUNDATION0_SILICON_REDIRECT",
        ),
        (
            "foundation0_math0_redirect_physical",
            {"repo": "Foundation-0/math0", "kind": "study", "topic": "IEEE 118-bus power grid IPM KKT solver stability", "paths": ["studies/ieee118/verify.py"]},
            False,
            2,
            "FOUNDATION0_PHYSICAL_REDIRECT",
        ),
        (
            "aska_physical_works_ncs_allowed",
            {"repo": "aska-physical/works", "kind": "study", "topic": "Networked control system NCS packet drop Jordan cliffs IEEE 14 30 57 Kron swing", "paths": ["studies/ncs-jordan/verify.py"]},
            True,
            0,
            "ASKA_PHYSICAL_PASS",
        ),
        (
            "aska_physical_works_photonics_allowed",
            {"repo": "aska-physical/works", "kind": "study", "topic": "Photonic passivity EP2 EP3 Clements Reck MZI waveguide DAC infidelity", "paths": ["studies/photonic-ep/verify.py"]},
            True,
            0,
            "ASKA_PHYSICAL_PASS",
        ),
        (
            "aska_physical_works_118bus_allowed",
            {"repo": "aska-physical/works", "kind": "study", "topic": "IEEE 118-bus power grid IPM KKT conditioning", "paths": ["studies/ipm-118bus/verify.py"]},
            True,
            0,
            "ASKA_PHYSICAL_PASS",
        ),
        (
            "aska_physical_block_ai_ml",
            {"repo": "aska-physical/works", "kind": "study", "topic": "Speculative decoding LLM KV quantization and MoE router", "paths": ["studies/spec-decode/verify.py"]},
            False,
            2,
            "ASKA_PHYSICAL_MISMATCH",
        ),
        (
            "unknown_org_fail_closed",
            {"repo": "ThirdParty-Org/random-repo", "kind": "study", "topic": "pure math test", "paths": ["verify.py"]},
            False,
            2,
            "UNKNOWN_ORG_BLOCKED",
        ),
        (
            "invalid_repo_format_fail_closed",
            {"repo": "not-a-repo", "kind": "study", "topic": "pure math", "paths": []},
            False,
            2,
            "INVALID_REPO_FORMAT",
        ),
        (
            "unclassified_topic_fail_closed",
            {"repo": "Foundation-0/math0", "kind": "study", "topic": "miscellaneous notes without domain signals", "paths": ["notes.txt"]},
            False,
            2,
            "FOUNDATION0_UNCLASSIFIED_BLOCKED",
        ),
    ]

    failures: list[dict[str, object]] = []
    for name, kwargs, exp_allowed, exp_rc, exp_rule in cases:
        res = evaluate_route(
            repo=str(kwargs["repo"]),
            kind=str(kwargs["kind"]),
            topic=str(kwargs["topic"]),
            paths=tuple(kwargs["paths"]) if isinstance(kwargs["paths"], list) else (),
        )
        if res.allowed != exp_allowed or res.exit_code != exp_rc or res.rule_id != exp_rule:
            failures.append(
                {
                    "case": name,
                    "expected": {"allowed": exp_allowed, "rc": exp_rc, "rule_id": exp_rule},
                    "actual": {"allowed": res.allowed, "rc": res.exit_code, "rule_id": res.rule_id, "domain": res.classified_domain},
                }
            )

    summary = {
        "schema": SCHEMA,
        "mode": "self_test",
        "status": "PASS" if not failures else "FAIL",
        "checks_total": len(cases),
        "checks_passed": len(cases) - len(failures),
        "checks_failed": len(failures),
        "failures": failures,
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0 if not failures else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Fail-closed Org/Repo Taxonomy Router Gate (LPI-122 / SOP-26)."
    )
    parser.add_argument("--self-test", action="store_true", help="Run deterministic self-test suite.")
    parser.add_argument("--repo", default="", help="Target repository '<org>/<repo>'.")
    parser.add_argument(
        "--kind",
        default="study",
        help=f"Artifact kind ({'|'.join(sorted(ALLOWED_KINDS))}).",
    )
    parser.add_argument("--topic", default="", help="Title/description/keywords of the PR or study.")
    parser.add_argument("--paths", nargs="*", default=(), help="Touched repository-relative paths.")
    parser.add_argument(
        "--domain",
        default=None,
        help="Optional explicit domain override (index_map|ai_ml|silicon|applied_physical|pure_stem).",
    )
    parser.add_argument("--json", action="store_true", help="Emit JSON verdict.")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    ns = parser.parse_args(argv)
    if ns.self_test:
        return run_self_test()
    if not ns.repo:
        parser.error("--repo is required unless --self-test is set")
    try:
        res = evaluate_route(
            repo=ns.repo,
            kind=ns.kind,
            topic=ns.topic,
            paths=tuple(ns.paths),
            explicit_domain=ns.domain,
        )
    except ValueError as exc:
        print(json.dumps({"schema": SCHEMA, "allowed": False, "exit_code": 2, "error": str(exc)}, sort_keys=True))
        return 2

    if ns.json:
        payload = {"schema": SCHEMA, **asdict(res)}
        print(json.dumps(payload, indent=2, sort_keys=True))
    else:
        tag = "PASS" if res.allowed else "BLOCKED"
        print(
            f"[org_repo_router_gate] {tag} rc={res.exit_code} rule={res.rule_id} "
            f"repo={res.repo} kind={res.kind} domain={res.classified_domain} "
            f"target={res.recommended_target} :: {res.reason}"
        )
    return res.exit_code


if __name__ == "__main__":
    raise SystemExit(main())
