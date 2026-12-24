#!/usr/bin/env python3
"""Pack the already-captured measurements into one compact file for the panel.

Offline, deterministic, and read-only on every source. Uses only the standard library.

Three kinds of content go into the bundle:
  copied   - a value (or a column of values) taken verbatim from a source file. Every copy is
             recorded in panel_provenance.json as [bundle path, source, source path].
  encoded  - weight-cloud coordinates, repacked as bytes. Heads are stored as float32 without
             loss. Neurons are stored as one signed byte per axis on a square-root scale.
  decoded  - the text of token ids, looked up in the pinned tokenizer.
Nothing is simulated, smoothed or filled in. A value missing from a source is stored as null.
"""

import array
import base64
import hashlib
import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRATCH = HERE.parent
OUT = HERE / "app" / "data" / "panel_bundle.json"
PROVENANCE = HERE / "panel_provenance.json"
REV = "f8027fd0eaeea54caa13c31d31b9fdc459c38b49"
HUB = Path.home() / ".cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M/snapshots"
SOURCES = {
    "geometry": SCRATCH / "lpi299_live_flow_viz/weight_cloud_geometry.json",
    "replay": SCRATCH / "lpi299_live_flow_viz/sample_capture_3prompts.json",
    "schema": SCRATCH / "lpi299_live_flow_viz/TELEMETRY_SCHEMA_V1.json",
    "wire": SCRATCH / "lpi299_live_flow_viz/measurements.json",
    "showcase": SCRATCH / "lpi300_opus56_interp/showcase_gui_stream.json",
    "joint_smol": SCRATCH / "lpi300_opus56_interp/joint_smollm2-360m.json",
    "joint_qwen": SCRATCH / "lpi300_opus56_interp/joint_qwen2.5-0.5b.json",
    "multi": SCRATCH / "lpi300_opus56_interp/multi_model_findings.json",
    "stream": SCRATCH / "lpi301_neon_interp_gaps/neon_deep_gui_stream.json",
    "deep": SCRATCH / "lpi301_neon_interp_gaps/deep_gap_findings.json",
    "tokenizer": HUB / REV / "tokenizer.json",
}


def resolve(node, path):
    """Walk a slash path. `*` maps over a list; a key missing below `*` becomes null."""
    parts = path.split("/") if path else []
    for n, part in enumerate(parts):
        if part == "*":
            rest = "/".join(parts[n + 1 :])
            return [resolve_or_null(x, rest) for x in node]
        node = node[int(part)] if isinstance(node, list) else node[part]
    return node


def resolve_or_null(node, path):
    try:
        return resolve(node, path)
    except KeyError:
        return None


class Bundle:
    def __init__(self, src):
        self.src, self.root, self.prov = src, {}, []

    def put(self, dest, source, path):
        parts = dest.split("/")
        node = self.root
        for p in parts[:-1]:
            node = node.setdefault(p, {})
        if parts[-1] in node:
            raise ValueError(f"duplicate bundle path {dest}")
        node[parts[-1]] = resolve(self.src[source], path)
        self.prov.append([dest, source, path])

    def columns(self, dest, source, path, keys):
        for k in keys:
            self.put(f"{dest}/{k}", source, f"{path}/{k}")


def f32(values):
    a = array.array("f", values)
    if sys.byteorder != "little":
        a.byteswap()
    if any(x != y for x, y in zip(a, values)):
        raise ValueError("coordinates are not exactly float32")
    return base64.b64encode(a.tobytes()).decode()


def flat(rows):
    return [x for r in rows for x in r]


def root_bytes(points):
    """One signed byte per axis: q = sign(x) * round(127 * sqrt(|x| / max|x|))."""
    xs = flat(points)
    top = max(abs(x) for x in xs)
    q = array.array("b", [int(math.copysign(round(127 * math.sqrt(abs(x) / top)), x)) for x in xs])
    return top, q


def byte_decoder():
    keep = [*range(33, 127), *range(161, 173), *range(174, 256)]
    table, extra = {chr(b): b for b in keep}, 0
    for b in range(256):
        if b not in keep:
            table[chr(256 + extra)] = b
            extra += 1
    return table


def token_text(tok):
    names = {i: t for t, i in tok["model"]["vocab"].items()}
    names.update({a["id"]: a["content"] for a in tok.get("added_tokens", [])})
    table = byte_decoder()

    def text(i):
        raw = names[i]
        if any(c not in table for c in raw):
            return raw
        return bytes(table[c] for c in raw).decode("utf-8", "replace")

    return text


CORE = ["smollm2-360m", "qwen2.5-0.5b", "qwen3-0.6b-bd3lm", "me5-small"]
BIG = {"qwen2.5-1.5b": "strike6_live_15b_base", "qwen2.5-1.5b-instruct": "strike6_live_15b_inst"}
CORE_KEY = "strike1_3_4_core_models"
ORDER = ["bracket", "parallel_error", "mlp_vs_random_multi", "mlp_vs_radial_matched", "mlp_vs_swapped",
         "mlp_vs_cross_prompt_donor", "lin_mlp_in_gain_with_ln", "fit_da_erank", "fit_da_top8_energy"]
CONE = ["content_lateral", "random_lateral", "content_offdiag_sum", "random_offdiag_sum", "content_diag_res",
        "random_diag_res", "content_v_share", "content_qk_share", "content_vqk_cos", "random_vqk_cos",
        "content_arrow", "random_arrow", "global_nopos_content_lateral"]
ROPE = ["alpha0_content_lateral", "alpha0_content_arrow", "alpha025_content_lateral", "alpha025_content_arrow",
        "alpha4_content_lateral", "alpha4_content_arrow", "posperm_content_arrow", "pos_jvp_arrow"]
PLAQ = ["layer_pair", "content_tot_mean", "random_tot_mean", "scram_tot_mean", "content_relay_3body",
        "random_relay_3body", "content_to_random_tot_ratio"]
BIG_LAYER = ["bracket", "parallel_error", "mlp_vs_random_multi", "mlp_vs_radial_matched",
             "mlp_vs_cross_prompt_donor", "content_lateral", "random_lateral", "content_v_share",
             "content_qk_share", "content_vqk_cos", "alpha0_content_lateral", "sink_mass", "plaq_content_tot",
             "plaq_random_tot", "plaq_relay_3body", "attn_survival", "mlp_survival", "mlp_survival_swapped"]
REPLAY = ["residual", "attention", "mlp", "turn", "top", "prob", "entropy", "margin", "headNorm",
          "dla", "edgeWeight", "source", "gain", "activity", "neurons", "firing", "nextWeight", "nextHead", "deltaNorm", "deltaMargin", "altTop"]
ARM_SETS = ["low_all", "high_all", "low_safe", "low_xkl_safe", "late_safe"]
ARM_KEYS = ["layers", "mean_depth", "mean_kl", "mean_top1"]
CONTROLS = ["depth_matched_safe_vs_low_xkl", "depth_matched_safe_vs_low_safe", "random_all_vs_low_all"]


def add_flow(b):
    for k in ("model", "prompt", "T", "L", "tokens", "ledger_cos", "write_energy", "ribbons_xyz",
              "ledger_survival_own", "ledger_survival_swapped", "ribbons_top3_variance_explained"):
        b.put(f"flow/{k}", "stream", k)
    b.columns("flow/layers", "stream", "frames/*",
              ["bracket", "mlp_vs_random", "mlp_vs_swapped", "flux", "flux_random_null",
               "plaquette_curvature", "plaquette_random_null"])
    b.columns("flow/static_cloud", "stream", "static_weight_cloud/*",
              ["rho_frob_with_ln", "grassmann_k8_enrichment"])


def add_replay(b, text):
    for i, name in enumerate(["france", "algebra", "horse"]):
        d, s = f"replay/{name}", f"frames/{i}"
        for k in ("prompt", "tokens", "position", "ablation"):
            b.put(f"{d}/{k}", "replay", f"{s}/{k}")
        b.columns(f"{d}/layers", "replay", f"{s}/layers/*", [*REPLAY, "label", "alternative"])
        r = b.root["replay"][name]
        lay = r["layers"]
        ids = set(r["tokens"]) | set(flat(x[0] for x in lay["top"])) | {x[0] for x in lay["altTop"]}
        r["text"] = {str(j): text(j) for j in sorted(ids)}
        for l in range(len(lay["top"])):
            for j, seen in ((lay["top"][l][0][0], lay["label"][l]), (lay["altTop"][l][0], lay["alternative"][l])):
                if text(j) != seen:
                    raise ValueError(f"token text mismatch at {name} layer {l}: {text(j)!r} vs {seen!r}")


def add_geometry(b, geo):
    tops, q, heads = [], array.array("b"), []
    for layer in geo["layers"]:
        top, row = root_bytes(layer["neurons"])
        tops.append(top)
        q.extend(row)
        heads.extend(flat(layer["heads"]))
    b.put("cloud/model", "geometry", "model")
    b.root["cloud"].update(
        layers=len(geo["layers"]), neurons_per_layer=len(geo["layers"][0]["neurons"]),
        heads_per_layer=len(geo["layers"][0]["heads"]),
        neuron_max=tops, neuron_b64=base64.b64encode(q.tobytes()).decode(), heads_f32=f32(heads))


def add_wire(b, wire):
    """Bytes per token, summed over the three benchmark prompts, for each detail level."""
    tokens = sum(r["tokens"] for r in wire["results"])
    b.root["wire"] = [
        {"zoom": z, "tokens": tokens,
         **{c: sum(r["zoom"][str(z)]["sizes"][c][0] for r in wire["results"]) for c in ("int8", "fp16", "json")}}
        for z in range(4)]


def add_models(b, deep):
    for m in CORE:
        s = f"{CORE_KEY}/{m}"
        for k in ("kind", "L", "H", "d", "revision"):
            b.put(f"models/{m}/{k}", "deep", f"{s}/{k}")
        b.columns(f"models/{m}/order", "deep", f"{s}/strike1_live_exchange_layers/*", ORDER)
        b.columns(f"models/{m}/cone", "deep", f"{s}/strike3_rope_layers/*", CONE + ([] if m == "me5-small" else ROPE))
        b.columns(f"models/{m}/plaq", "deep", f"{s}/strike4_plaquette_layers/*", PLAQ)
        b.put(f"models/{m}/order_summary", "deep", f"{s}/strike1_summary")
        b.put(f"models/{m}/cone_summary", "deep", f"{s}/strike3_rope_summary")
        for k in ("median_content_tot", "median_random_tot", "median_content_to_random_ratio",
                  "median_content_to_scram_ratio", "median_relay_3body_share", "median_random_relay_3body_share",
                  "peak_curvature_layer_pair", "peak_curvature_value"):
            b.put(f"models/{m}/plaq_summary/{k}", "deep", f"{s}/strike4_plaquette_summary/{k}")
        b.put(f"models/{m}/spectrum", "deep", f"{s}/strike1_unembedding")
        b.put(f"models/{m}/surgery", "deep", f"{s}/strike2a_surgical_summary")
    b.put("models/me5-small/postnorm", "deep", f"{CORE_KEY}/me5-small/strike1_postnorm_decouple")
    b.put("models/me5-small/raw_ledger/survival", "multi", "models/me5-small/prompts/*/ledger/survival")
    b.put("models/me5-small/raw_ledger/survival_swapped", "multi",
          "models/me5-small/prompts/*/ledger/survival_swapped")
    b.put("models/me5-small/raw_ledger/condition", "multi", "models/me5-small/prompts/*/condition")
    for m, s in BIG.items():
        for k in ("kind", "L", "H", "d", "revision"):
            b.put(f"models/{m}/{k}", "deep", f"{s}/{k}")
        for suite in ("prose", "instruct"):
            b.columns(f"models/{m}/suites/{suite}/layers", "deep", f"{s}/suites/{suite}/layers/*", BIG_LAYER)
            b.put(f"models/{m}/suites/{suite}/spectrum", "deep", f"{s}/suites/{suite}/unembedding")


def add_studies(b, deep):
    for m in ("smollm2-360m", "qwen2.5-0.5b"):
        s, d = f"strike2_b1_parallel_ablation/{m}", f"parallel/{m}"
        for k in ("n_fit", "n_test", "fit_parallel_error", "fit_single_layer_kl_bos_prot"):
            b.put(f"{d}/{k}", "deep", f"{s}/{k}")
        for n, arm in deep["strike2_b1_parallel_ablation"][m]["arms"].items():
            for prot in arm:
                for x in ARM_SETS:
                    for k in ARM_KEYS:
                        b.put(f"{d}/arms/{n}/{prot}/{x}/{k}", "deep", f"{s}/arms/{n}/{prot}/{x}/{k}")
                for x in CONTROLS:
                    c = f"arms/{n}/{prot}/{x}"
                    for k in ("n_sets", "median_kl", "min_kl", "max_kl", "ref_beats_kl_count"):
                        b.put(f"{d}/{c}/{k}", "deep", f"{s}/{c}/{k}")
                    b.put(f"{d}/{c}/set_kl", "deep", f"{s}/{c}/sets/*/mean_kl")
        for name, arms in deep["strike2_b1_parallel_ablation"][m]["factorial_endpoints"].items():
            for prot in arms:
                for k in (*ARM_KEYS, "per_prompt_kl"):
                    b.put(f"{d}/endpoints/{name}/{prot}/{k}", "deep", f"{s}/factorial_endpoints/{name}/{prot}/{k}")
    b.put("parallel_first_pass/smollm2-360m", "joint_smol", "parallel")
    b.put("parallel_first_pass/qwen2.5-0.5b", "joint_qwen", "parallel")

    s = "strike5_diffusion_denoising_and_cut"
    for p in ("p00", "p25", "p50", "p75"):
        for k in ("p_mask", "median_arrow_content", "median_arrow_random", "median_lateral_content",
                  "median_parallel_error", "layer1_arrow", "layer16_arrow", "median_masked_target_bwd_share",
                  "median_unmasked_target_bwd_share"):
            b.put(f"diffusion/mask/{p}/{k}", "deep", f"{s}/mask_sweep/{p}/{k}")
        b.columns(f"diffusion/mask/{p}/layers", "deep", f"{s}/mask_sweep/{p}/layers/*",
                  ["arrow_content", "arrow_random", "lateral_content", "lateral_random", "fwd_content", "bwd_content"])
    for i in range(5):
        b.put(f"diffusion/unmask/{i}", "deep", f"{s}/iterative_denoise_trajectory/step_{i}")
    for k in ("n_fit", "n_test", "bw_rank_order_p00", "bw_rank_order_p50"):
        b.put(f"diffusion/{k}", "deep", f"{s}/{k}")
    b.put("diffusion/cut", "deep", f"{s}/cut_ablation")

    s = "strike6_weight_delta_15b"
    b.put("tuning/embed", "deep", f"{s}/embed_tokens_delta")
    b.put("tuning/components", "deep", f"{s}/component_summary")
    b.put("tuning/layer_total_rel_frob", "deep", f"{s}/layers/*/layer_total_rel_frob")
    b.put("tuning/static_rho_shift", "deep", f"{s}/layers/*/static_cloud_shift/rho_with_ln")
    b.put("tuning/live", "deep", "strike6_15b_base_vs_inst_overlay")


def build():
    raw = {k: p.read_bytes() for k, p in SOURCES.items()}
    src = {k: json.loads(v) for k, v in raw.items()}
    if src["geometry"]["revision"] != REV or src["stream"]["revision"] != REV or src["replay"]["revision"] != REV:
        raise ValueError("model revision mismatch between captures")
    for k in ("ledger_cos", "write_energy", "ribbons_xyz", "tokens"):
        if src["stream"][k] != src["showcase"][k]:
            raise ValueError(f"the two instrument streams disagree on {k}")
    b = Bundle(src)
    add_flow(b)
    add_replay(b, token_text(src["tokenizer"]))
    add_geometry(b, src["geometry"])
    add_wire(b, src["wire"])
    add_models(b, src["deep"])
    add_studies(b, src["deep"])
    root = {"schema": "panel.bundle.v1",
            "sources": {k: {"file": f"{p.parent.name}/{p.name}", "bytes": len(raw[k]),
                            "sha256": hashlib.sha256(raw[k]).hexdigest()} for k, p in SOURCES.items()},
            **b.root}
    return encode(root), encode(b.prov)


def encode(obj):
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode()


if __name__ == "__main__":
    OUT.parent.mkdir(parents=True, exist_ok=True)
    for path, data in zip((OUT, PROVENANCE), build()):
        path.write_bytes(data)
        print(f"wrote {path.relative_to(HERE)}  {len(data):,} bytes  sha256 {hashlib.sha256(data).hexdigest()}")
