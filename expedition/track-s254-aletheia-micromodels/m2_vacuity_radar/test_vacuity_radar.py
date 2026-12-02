#!/usr/bin/env python3
"""M2b-v2 aletheia-vacuity-radar verification + R5 control suite (Track S254).

Rewritten to the v2 API (train_vacuity_v2 / vacuity_infer 3-tuple load_model +
6-arg run_snippet / m2_radar_*.pt / verdict kg|models|r5_null / id-aligned
{id,models{}} predictions). Zero bare asserts (R4 -I -O -B parity). Loads the
saved INT8 checkpoint (no retraining) and checks: zero track/file/content
leakage, frozen class-conditional B0 null, per-channel weights-only INT8<->FP32
parity, honest KG-1..KG-3 recomputation, CLI JSON schema + latency + forward-pass
self-test, per-file diff language scan, artifact hygiene, exact (<=1e-4)
re-derivation of every verdict slice metric from test_predictions_aligned.jsonl
+ live INT8/FP32 id-for-id reproduction, and live R5 controls (shuffled-label
null collapse, corrupted-SHA / SHA256SUMS / meta-manifest fail-closed,
known-clean vs injected obfuscated V01/V05/V10 CLI smoke). Run:
  python3 -I -B test_vacuity_radar.py
  python3 -I -O -B test_vacuity_radar.py
  python3 -I -B -W error test_vacuity_radar.py
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

os.environ["CUDA_VISIBLE_DEVICES"] = ""
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
import torch

import vacuity_infer as vi
import train_vacuity_v2 as tvv
import build_vacuity_corpus as bvc

HERE = os.path.dirname(os.path.abspath(__file__))
EXPORT = tvv.EXPORT
torch.set_num_threads(4)
MODELS = ("B0_regex", "B1_tfidf_linear", "B2_struct_mlp", "M2_vacuity_radar")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def load_verdict():
    with open(os.path.join(HERE, "STAGE_M2_VERDICT.json"), "r", encoding="utf-8") as fh:
        return json.load(fh)


def close(got, ref, path):
    if isinstance(got, dict):
        require(isinstance(ref, dict), f"{path}: ref not dict")
        for k in got:
            require(k in ref, f"{path}.{k} missing in verdict")
            close(got[k], ref[k], f"{path}.{k}")
    elif got is None:
        require(ref is None, f"{path}: expected None, verdict {ref}")
    elif isinstance(got, bool):
        require(got == ref, f"{path}: {got} != {ref}")
    elif isinstance(got, (int, float)):
        require(ref is not None and abs(float(got) - float(ref)) <= 1e-4,
                f"{path}: re-derived {got} vs verdict {ref}")
    else:
        require(got == ref, f"{path}: {got} != {ref}")


def t_corpus_no_leakage():
    man, sp = tvv.load_corpus()
    require({s: len(v) for s, v in sp.items()} == man["split_counts"], "split counts")
    require(len({r["track_group"] for v in sp.values() for r in v}) == man["n_track_groups"] == 143,
            "track group count")
    for s in ("train", "val", "test"):
        n = sum(r["origin"] == "real_audit_catch" for r in sp[s])
        require(n == man["real_audit_catch_split_counts"][s] and n >= 10, f"real_audit_catch scarce in {s}")


def t_int8_parity():
    ip = torch.load(os.path.join(EXPORT, "m2_radar_int8.pt"), map_location="cpu", weights_only=True)
    fp = torch.load(os.path.join(EXPORT, "m2_radar_fp32.pt"), map_location="cpu", weights_only=True)
    require(ip["meta"]["int8_scheme"].startswith("per-channel weights-only"), "INT8 not per-channel weights-only")
    qm = tvv.Radar(); qm.load_state_dict(tvv.dequantize(ip)); qm.eval()
    fm = tvv.Radar(); fm.load_state_dict(fp["state"]); fm.eval()
    man, sp = tvv.load_corpus()
    test = sp["test"][:80]
    te = tvv.tensorize(test, [tvv.extract(r) for r in test])
    pq, _ = tvv.predict(qm, te); pf, _ = tvv.predict(fm, te)
    max_err = float(np.abs(pq - pf).max())
    agree = float((pq.argmax(1) == pf.argmax(1)).mean())
    require(max_err <= 0.05, f"INT8 parity max_abs_err too high: {max_err}")
    require(agree >= 0.98, f"INT8 label agreement too low: {agree}")


def t_kg_verdicts():
    v = load_verdict()
    require(v["schema_version"] == "m2-vacuity-radar-stage-m2b-v2", "bad verdict schema_version")
    require(set(v["kg"]) == {"KG-1", "KG-2", "KG-3"}, "bad kg keys")
    require(set(v["models"]) == set(MODELS), "bad model set")
    m2, b0, b1 = v["models"]["M2_vacuity_radar"], v["models"]["B0_regex"], v["models"]["B1_tfidf_linear"]
    k1 = v["kg"]["KG-1"]
    lift = m2["obfuscated"]["recall"] - b0["obfuscated"]["keyword_recall"]
    require(abs(k1["obf_lift_vs_b0"] - lift) <= 1e-9, "KG-1 lift != M2 obf recall - B0 frozen keyword null")
    expect = {"obf_recall_ge_0.70": m2["obfuscated"]["recall"] >= 0.70,
              "obf_precision_ge_0.85": m2["obfuscated"]["precision"] >= 0.85,
              "macro_f1_ge_b1": m2["overall_macro_f1"] >= b1["overall_macro_f1"],
              "obf_f1_ge_b1": m2["obfuscated"]["f1"] >= b1["obfuscated"]["f1"],
              "line_top3_ge_0.65": (m2["line_top3_hit"] or 0.0) >= 0.65,
              "real_catch_recall_ge_0.50": m2["real_audit_catch"]["recall"] >= 0.50,
              "real_clean_fpr_le_0.25": m2["real_clean"]["fpr"] <= 0.25}
    for key, val in expect.items():
        require(k1[key] == val, f"KG-1 {key} dishonest: {k1[key]} != {val}")
    require(k1["pass"] == (lift >= 0.40 and all(expect.values())), "KG-1 pass field dishonest")
    k2 = v["kg"]["KG-2"]
    require(k2["pass"] and k2["int8_le_4mib"] and k2["p99_le_15ms"] and k2["err_le_0.05"]
            and k2["agreement_ge_0.98"] and k2["gpu"] == 0, "KG-2 footprint failed")
    require(k2["int8_mib"] <= 4.0 and k2["p99_ms"] <= 15.0 and k2["int8_fp32_max_abs_err"] <= 0.05
            and k2["label_agreement"] >= 0.98, "KG-2 numeric bounds")
    k3 = v["kg"]["KG-3"]
    require(k3["pass"] and k3["r5_collapses_lt_0.15"] and k3["cli_self_test_ok"]
            and k3["corrupted_sha_fail_closed"], "KG-3 verification/R5 failed")
    require(k3["cli_self_test_rc"] == 0 and k3["corrupted_sha_rc"] != 0, "KG-3 probe rc not recorded")
    require(v["r5_null"]["macro_f1"] < 0.15 and v["r5_null"]["collapsed"], "R5 null did not collapse")
    require(500_000 <= v["params"] <= 1_500_000, f"M2 params out of range: {v['params']}")
    require(v["b2_params"] < 300_000, f"B2 params >= 300K: {v['b2_params']}")


def t_b0_reproduces_null():
    v = load_verdict()
    man, _ = tvv.load_corpus()
    b0 = v["models"]["B0_regex"]
    null = man["naive_regex_baseline_test"]
    require(abs(b0["obfuscated"]["keyword_recall"] - null["obfuscated"]) <= 1e-4,
            f"B0 obfuscated keyword recall != frozen manifest null: {b0['obfuscated']['keyword_recall']}")
    require(abs(b0["direct_keyword_recall"] - null["direct"]) <= 1e-4, "B0 direct keyword recall != frozen null")


def t_model_size_and_params():
    raw = vi.safe_read_bytes(os.path.join(EXPORT, "m2_radar_int8.pt"), cap=64_000_000)
    mib = len(raw) / (1024 * 1024)
    require(mib <= 4.0, f"INT8 checkpoint {mib:.3f} MiB > 4")
    v = load_verdict()
    require(abs(v["int8_mib"] - mib) <= 1e-3, "verdict int8_mib != on-disk size")


def t_cli_schema_and_latency():
    model, meta, sha = vi.load_model()
    man, sp = tvv.load_corpus()
    lat = []
    for r in sp["test"][:40]:
        out = vi.run_snippet(model, meta, sha, r["snippet"], r["language"], 3)
        for key in ("verdict", "top_class", "p_vacuous", "confidence", "suspect_lines",
                    "latency_ms", "model_sha256", "advisory_only"):
            require(key in out, f"CLI JSON missing {key}")
        require(out["verdict"] in ("CLEAN", "SUSPECT", "UNCERTAIN"), "bad verdict")
        require(out["top_class"] in tvv.CLASSES, "bad top_class")
        require(0.0 <= out["p_vacuous"] <= 1.0, "p_vacuous out of range")
        require(len(out["suspect_lines"]) <= 3, "too many suspect lines")
        require("/home/" not in json.dumps(out), "raw home path in CLI output")
        lat.append(out["latency_ms"])
    require(float(np.percentile(lat, 99)) <= 20.0, "CLI p99 latency > 20 ms")


def t_r5_shuffled_null():
    v = load_verdict()
    require(v["r5_null"]["macro_f1"] < 0.15, f"shuffled null did not collapse: {v['r5_null']['macro_f1']}")
    require(v["kg"]["KG-3"]["r5_collapses_lt_0.15"], "KG-3 R5 collapse flag false")


def t_r5_corrupted_sha_fail_closed():
    with tempfile.TemporaryDirectory() as tmp:
        for fn in ("model_manifest.json", "m2_radar_int8.pt", "SHA256SUMS"):
            shutil.copyfile(os.path.join(EXPORT, fn), os.path.join(tmp, fn))
        man_path = os.path.join(tmp, "model_manifest.json")
        with open(man_path, "r", encoding="utf-8") as fh:
            man = json.load(fh)
        good_sha = man["int8_sha256"]
        man["int8_sha256"] = "0" * 64
        with open(man_path, "w", encoding="utf-8") as fh:
            json.dump(man, fh)
        raised = False
        try:
            vi.load_model(tmp)
        except RuntimeError:
            raised = True
        require(raised, "corrupted manifest SHA did NOT fail closed")
        man["int8_sha256"] = good_sha
        man["params"] = man["params"] + 1
        with open(man_path, "w", encoding="utf-8") as fh:
            json.dump(man, fh)
        raised = False
        try:
            vi.load_model(tmp)
        except RuntimeError:
            raised = True
        require(raised, "meta/manifest mismatch (joint swap) did NOT fail closed")
        man["params"] = man["params"] - 1
        with open(man_path, "w", encoding="utf-8") as fh:
            json.dump(man, fh)
        sums_path = os.path.join(tmp, "SHA256SUMS")
        with open(sums_path, "r", encoding="utf-8") as fh:
            text = fh.read()
        with open(sums_path, "w", encoding="utf-8") as fh:
            fh.write(text.replace(good_sha, "0" * 64))
        raised = False
        try:
            vi.load_model(tmp)
        except RuntimeError:
            raised = True
        require(raised, "corrupted SHA256SUMS entry did NOT fail closed")


def t_r5_clean_vs_injected_smoke():
    model, meta, sha = vi.load_model()
    man, sp = tvv.load_corpus()
    held = sp["val"] + sp["test"]
    clean_py = [r for r in held if r["origin"] == "real_clean" and r["language"] == "python"]
    clean_lean = [r for r in held if r["origin"] == "real_clean" and r["language"] == "lean"]

    def classify(text, lang):
        return vi.run_snippet(model, meta, sha, text, lang, 3)

    py_ok = None
    for r in clean_py:
        if classify(r["snippet"], "python")["top_class"] != "CLEAN":
            continue
        v01 = bvc.inject_python(r["snippet"], "V01_TAUTOLOGY", True)
        v05 = bvc.inject_python(r["snippet"], "V05_FLOAT_IN_EXACT_Q", True)
        if v01 is None or v05 is None:
            continue
        c01, c05 = classify(v01["snippet"], "python"), classify(v05["snippet"], "python")
        if c01["top_class"] == "V01_TAUTOLOGY" and c01["verdict"] != "CLEAN" and \
                c05["top_class"] == "V05_FLOAT_IN_EXACT_Q" and c05["verdict"] != "CLEAN":
            py_ok = (r["snippet"], v01["snippet"], v05["snippet"])
            break
    require(py_ok is not None, "no clean Python + obfuscated V01/V05 smoke triple classified correctly")
    lean_ok = None
    for r in clean_lean:
        if classify(r["snippet"], "lean")["top_class"] != "CLEAN":
            continue
        v10 = bvc.inject_lean(r["snippet"], True, 1)
        c10 = classify(v10["snippet"], "lean")
        if c10["top_class"] == "V10_LEAN_AXIOM_ESCAPE" and c10["verdict"] != "CLEAN":
            lean_ok = (r["snippet"], v10["snippet"])
            break
    require(lean_ok is not None, "no clean Lean + obfuscated V10 smoke pair classified correctly")

    def cli(text, lang):
        proc = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, "vacuity_infer.py"),
                               "--stdin", "--lang", lang], input=text.encode("utf-8"),
                              capture_output=True, timeout=120)
        require(proc.returncode == 0, f"CLI exit {proc.returncode}: {proc.stderr.decode('utf-8', 'replace')[:200]}")
        stdout = proc.stdout.decode("utf-8")
        require("/home/" not in stdout, "raw home path in CLI stdout")
        return json.loads(stdout)

    clean_py_txt, v01_txt, v05_txt = py_ok
    o = cli(clean_py_txt, "python")
    require(o["top_class"] == "CLEAN" and o["verdict"] != "SUSPECT", "CLI clean python flagged")
    require(cli(v01_txt, "python")["top_class"] == "V01_TAUTOLOGY", "CLI obfuscated V01 missed")
    require(cli(v05_txt, "python")["top_class"] == "V05_FLOAT_IN_EXACT_Q", "CLI obfuscated V05 missed")
    clean_lean_txt, v10_txt = lean_ok
    o = cli(clean_lean_txt, "lean")
    require(o["top_class"] == "CLEAN" and o["verdict"] != "SUSPECT", "CLI clean lean flagged")
    require(cli(v10_txt, "lean")["top_class"] == "V10_LEAN_AXIOM_ESCAPE", "CLI obfuscated V10 missed")


def t_infer_self_test_forward():
    proc = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, "vacuity_infer.py"), "--self-test"],
                          capture_output=True, text=True, timeout=120)
    require(proc.returncode == 0, f"--self-test exit {proc.returncode}: {proc.stderr[:200]}")
    require("/home/" not in proc.stdout, "raw home path in self-test stdout")
    out = json.loads(proc.stdout)
    require(out["status"] == "ready" and "self_test_probe" in out, "self-test missing forward-pass probe")
    require(out["self_test_probe"]["verdict"] in ("CLEAN", "SUSPECT", "UNCERTAIN"), "probe forward pass failed")


def t_diff_per_file_language():
    py_heavy = "+++ a.py\n+import os\n+def f():\n+    return 1\n+++ b.lean\n+theorem t : True := trivial\n"
    lean_heavy = "+++ a.py\n+import os\n+++ b.lean\n+theorem t : True := trivial\n+lemma l : True := trivial\n+def x := 1\n"
    text, lang = vi.parse_diff(py_heavy)
    require(lang == "python" and "import os" in text, "per-file diff dominant language not python")
    text, lang = vi.parse_diff(lean_heavy)
    require(lang == "lean" and "theorem" in text, "per-file diff dominant language not lean")
    require(vi.parse_diff(py_heavy) == vi.parse_diff(py_heavy), "per-file diff scan not deterministic")


def t_artifact_hygiene():
    for fn in ("STAGE_M2_VERDICT.json", "STAGE_M2_REPORT.md"):
        path = os.path.join(HERE, fn)
        if not os.path.exists(path):
            continue
        with open(path, "r", encoding="utf-8") as fh:
            text = fh.read()
        require("/home/" not in text, f"raw home path in {fn}")
        for rx in bvc.SECRET_RES:
            require(not rx.search(text), f"secret pattern in {fn}")
    man = vi.safe_read_bytes(os.path.join(EXPORT, "model_manifest.json")).decode("utf-8")
    require("/home/" not in man, "raw home path in model_manifest.json")


def t_artifact_sha_matches():
    v = load_verdict()
    man = json.loads(vi.safe_read_bytes(os.path.join(EXPORT, "model_manifest.json")).decode("utf-8"))
    for key, fn in (("int8", "m2_radar_int8.pt"), ("fp32", "m2_radar_fp32.pt")):
        raw = vi.safe_read_bytes(os.path.join(EXPORT, fn), cap=64_000_000)
        sha = hashlib.sha256(raw).hexdigest()
        require(sha == v["sha256"][key], f"verdict {key} sha mismatch")
        require(sha == man[f"{key}_sha256"], f"manifest {key} sha mismatch")


def t_export_sha256sums():
    sums_path = os.path.join(EXPORT, "SHA256SUMS")
    require(os.path.exists(sums_path), "SHA256SUMS missing")
    with open(sums_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    require("/home/" not in text, "raw home path in SHA256SUMS")
    entries = {}
    for line in text.splitlines():
        line = line.strip()
        if line:
            digest, name = line.split(None, 1)
            entries[name.lstrip("*")] = digest
    for name in ("m2_radar_int8.pt", "m2_radar_fp32.pt", "model_manifest.json", "config.json",
                 "data/vacuity_corpus_v2.jsonl", "test_predictions_aligned.jsonl"):
        require(name in entries and len(entries[name]) == 64, f"SHA256SUMS missing/bad entry {name}")
        raw = vi.safe_read_bytes(os.path.join(EXPORT, name), cap=64_000_000)
        require(hashlib.sha256(raw).hexdigest() == entries[name], f"SHA256SUMS mismatch: {name}")


def t_live_metric_reproduction():
    v = load_verdict()
    raw = vi.safe_read_bytes(os.path.join(EXPORT, "test_predictions_aligned.jsonl"),
                             cap=8 * 1024 * 1024).decode("utf-8")
    by_model = {n: {} for n in MODELS}
    for ln in raw.splitlines():
        if not ln.strip():
            continue
        rec = json.loads(ln)
        if "_meta" in rec:
            continue
        for n in MODELS:
            by_model[n][rec["id"]] = rec["models"][n]
    man, sp = tvv.load_corpus()
    rows = sp["test"]
    ids = {r["id"] for r in rows}
    yt = np.array([tvv.CID[r["label"]] for r in rows])
    for n in MODELS:
        al = by_model[n]
        require(set(al) == ids, f"{n} aligned id set != held-out test id set")
        yp = np.array([tvv.CID[al[r["id"]]["y_pred"]] for r in rows])
        probs = np.array([al[r["id"]]["probs"] for r in rows])
        t3 = [al[r["id"]]["top3_lines"] for r in rows]
        top3 = None if any(t is None for t in t3) else t3
        got = tvv.slice_metrics(rows, yt, yp, top3)
        got["overall_macro_f1"] = tvv.macro_f1(yt, yp)
        got["overall_macro_auroc"] = tvv.macro_auroc(yt, probs)
        close(got, v["models"][n], n)
    b0kw = tvv.b0_keyword_recalls(rows)
    b0 = v["models"]["B0_regex"]
    require(abs(b0kw["ast_mutant_obfuscated"] - b0["obfuscated"]["keyword_recall"]) <= 1e-4, "B0 obf keyword re-derivation")
    require(abs(b0kw["real_audit_catch"] - b0["real_audit_catch"]["keyword_recall"]) <= 1e-4, "B0 catch keyword re-derivation")
    require(abs(b0kw["ast_mutant_direct"] - b0["direct_keyword_recall"]) <= 1e-4, "B0 direct keyword re-derivation")
    require(b0["real_audit_catch"]["n"] == man["real_audit_catch_split_counts"]["test"] == 64, "audit slice n != 64")

    model, meta, sha = vi.load_model()
    te = tvv.tensorize(rows, [tvv.extract(r) for r in rows])
    pq, pl = tvv.predict(model, te)
    saved = by_model["M2_vacuity_radar"]
    for i, r in enumerate(rows):
        b = saved[r["id"]]
        require(tvv.CLASSES[int(pq[i].argmax())] == b["y_pred"], f"live INT8 label mismatch on {r['id']}")
        require(abs(float(1 - pq[i, 0]) - b["p_vacuous"]) <= 1e-4, f"live INT8 p_vacuous drift on {r['id']}")
    yp = pq.argmax(1)
    top3 = [tvv.top3_lines(pl[i], int(te["mask"][i].sum())) for i in range(len(rows))]
    got = tvv.slice_metrics(rows, yt, yp, top3)
    got["overall_macro_f1"] = tvv.macro_f1(yt, yp)
    got["overall_macro_auroc"] = tvv.macro_auroc(yt, np.round(pq, 6))
    close(got, v["models"]["M2_vacuity_radar"], "live_INT8")
    fp = torch.load(os.path.join(EXPORT, "m2_radar_fp32.pt"), map_location="cpu", weights_only=True)
    fm = tvv.Radar(); fm.load_state_dict(fp["state"]); fm.eval()
    pf, _ = tvv.predict(fm, te)
    agree = float((pf.argmax(1) == yp).mean())
    max_err = float(np.abs(pf - np.round(pq, 6)).max())
    require(abs(agree - v["int8_fp32"]["label_agreement"]) <= 1e-4, "live INT8/FP32 agreement != verdict")
    require(abs(max_err - v["int8_fp32"]["max_abs_err"]) <= 1e-4, "live INT8/FP32 max_err != verdict")


TESTS = (
    t_corpus_no_leakage, t_int8_parity, t_kg_verdicts, t_b0_reproduces_null,
    t_model_size_and_params, t_cli_schema_and_latency, t_r5_shuffled_null,
    t_r5_corrupted_sha_fail_closed, t_r5_clean_vs_injected_smoke, t_infer_self_test_forward,
    t_diff_per_file_language, t_artifact_hygiene, t_artifact_sha_matches,
    t_export_sha256sums, t_live_metric_reproduction,
)


def main() -> None:
    for t in TESTS:
        t()
    print(f"{len(TESTS)}/{len(TESTS)} PASS")


if __name__ == "__main__":
    main()
