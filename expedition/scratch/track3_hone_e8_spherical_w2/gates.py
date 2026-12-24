"""Decision from captured receipts only; never re-fit or substitute an arm."""
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path


HERE = Path(__file__).resolve().parent


def load(name):
    return json.loads((HERE/(name+".json")).read_text())


def run():
    sh, tr, co, sa = map(load, ("shaping", "traffic", "core", "core_san"))
    lc = Path("/sys/devices/system/cpu/cpu0/cache/index3/size").read_text().strip()
    if not lc.endswith("K"):
        raise ValueError("unknown LLC size format")
    limit = int(lc[:-1])*1024
    rat = lambda law, arm, a: F(sh["laws"][law][arm]["ratio_"+a])
    rows = {}
    for b in (12, 16):
        for prefix in ("pure", "e8p"):
            k = prefix+str(b)
            lut = sh["books"][k]["decoder_LUT_bytes"]
            core = co[str(b)]["payload_bytes"]+co[str(b)]["scales_bytes"]
            rows[k] = dict(gaussian_cut_above_half=rat("gaussian", k, "ternary") < F(1, 2),
                gaussian_cut_above_991_1920=rat("gaussian", k, "ternary") < F(929, 1920),
                decoder_LUT_le_8KiB=lut <= 8192, hot_core_bytes=core+lut,
                hot_core_fits_local_L3=core+lut < limit,
                beats_both_scalars_three_laws=all(rat(l, k, a) < 1 for l in ("gaussian", "outlier", "outlier_h16")
                                                  for a in ("ternary", "int2")),
                cuts_vs_ternary={l: str(1-rat(l, k, "ternary")) for l in sh["laws"]})
    traffic = {t: {a: (r[a]["bytes_query"]*3 <= min(r["h2o"]["bytes_query"], r["window"]["bytes_query"])
                       and r[a]["hits"][0]-r["h2o"]["hits"][0] >= 19 and r[a]["changed_vs_dense"] == [0, 0])
                   for a in ("fp16", "online12")} for t, r in tr["results"].items() if int(t) >= 8192}
    checked = []
    for line in (HERE/"stage1.sha256").read_text().splitlines():
        digest, path = line.split(maxsplit=1)
        p = HERE.parent.parent/path
        if hashlib.sha256(p.read_bytes()).hexdigest() != digest:
            raise ValueError("modified Stage 1 file: "+path)
        checked.append(p.name)
    for b in ("12", "16"):
        for k in ("core_plus_lut_bytes", "projection_count", "tokens", "weights_sha256",
                  "transcode_relative_sse", "codewords_verified"):
            if co[b][k] != sa[b][k]:
                raise ValueError("sanitizer/native semantic disagreement")
    worker, v = load("worker_check"), load("verification")
    runs = [load(k) for k in ("dry_h200", "dry_rtx")]
    ready = all(r["worker_sha256"] == worker["worker_sha256"] and r["status"] == "VERIFIED_NOT_SUBMITTED"
                and not r["submission_enabled"] and F(r["guarded_usd"]) < 4 for r in runs)
    if v["result"] != "PASS" or len(v["modes"]) != 3 or not ready:
        raise ValueError("incomplete verification")
    return dict(codecs=rows, local_LLC_bytes=limit, unchanged_stage1_files=len(checked),
                E8P16_strict_shaping_pass=rows["e8p16"]["gaussian_cut_above_991_1920"] and
                rows["e8p16"]["decoder_LUT_le_8KiB"], long_query_gate=traffic,
                E8P16_original_combined_promotion=all([rows["e8p16"]["gaussian_cut_above_991_1920"],
                    rows["e8p16"]["beats_both_scalars_three_laws"], rows["e8p16"]["hot_core_fits_local_L3"],
                    tr["online_unload_max"] <= 1e-6, all(x["online12"] for x in traffic.values())]),
                dry_run_ready=ready, jobs_submitted=0)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
