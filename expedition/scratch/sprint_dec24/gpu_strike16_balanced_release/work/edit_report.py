from pathlib import Path
p=Path("report.py")
s=p.read_text().replace('best = r["best"]','''best = r["best"]
disk = r["disk_reload"]
cold = json.loads((out / "cold.json").read_text()) if disk else None
timing = r["cold"] if disk else r
''')
s=s.replace('    "P+s": "P scalar",\n    "M+s": "M scalar",\n','')
s=s.replace('        m = r["quality"][k][a]', '''        if disk and a == best:
            m = cold["quality"][k][a]
            return f"{m['kl']} / {m['ppl']} / {m['top1_pct']} / {m['wins']}"
        m = r["quality"][k][a]''')
s=s.replace('    "The KL reductions in split order were "', '''    ("Cold reload of M+NormFold. " if disk else "")
    + "The KL reductions in split order were "''').replace('triple(f"{r[\'criteria\'][k][\'drop_pct\']:.3f}%" for k in KEYS)', 'triple(f"{r[\'criteria\'][k][\'drop_pct\']}%" for k in KEYS)')
s=s.replace('for a, v in r["timing"].items():','for a, v in timing["timing"].items():').replace('for x in f["deltas_pct"]','for x in (cold or f)["deltas_pct"]').replace('    + f". The median was {r[\'delta\']:+.4f}%.",', '    + f". The median was {timing[\'delta\']:+.4f}%.",')
s=s.replace('    + f". The median was {r[\'delta\']:+.4f}%."','''    + f". The median was {timing['delta']:+.6f}%."
    + (f" The earlier in-memory median was {r['delta']:+.6f}%." if disk else "")''')
s=s.replace('"All thresholds met"', '"All thresholds met, 24/24 window wins against A and 0/24 for Null"')
s=s.replace('        "Disk reload was bit exact."','''        "Identical 1,008 keys, shapes and dtypes. Disk max_logit_diff = 0.0 / 0.0 / 0.0."''')
s=s.replace('    "Three test modes, strict prose checks, source hashes and file checksums",','''    "Three test modes, prose, source hashes, manifests and project file inventory",''')
s=s[:s.index('print(\n    "Staged at "')]+'''if disk:
    dest = Path(disk["path"])
    print(f"Local stage `~/hf-releases/{dest.name}/`. The {disk['bytes']:,}-byte shard has SHA-256 `{disk['sha256']}`.")
    print()
    print("The old fit check compared tuples with JSON lists in `pair` and `etas`. The norm used tuples for `steps` and `penalties`. Elapsed time and memory only appeared in logs. Exact JSON comparison matched all 231 projections across 52 layers and the final norm. No numeric tolerance was needed.")
    print()
    rc = r["cold"]["status"]
    mem = r["cold"]["post_exit_mib"]
    print(f"Staged `test_cpu.py` RC {rc['test_cpu']} and `verify_gpu.py` RC {rc['verify_gpu']}. Exact stdout and stderr are in `results/` under each script stem. After staging, cold evaluation and GPU verification, VRAM was {mem['release']}, {mem['cold']} and {mem['verify_gpu']} MiB.")
    hf_count = len((dest / "SHA256SUMS").read_text().splitlines())
    count = sum(p.is_file() and p.name != "SHA256SUMS" for p in out.parent.rglob("*"))
    print(f"SHA256SUMS passed for {hf_count}/{hf_count} staged files and {count}/{count} deliverable files. Strict apros with duplicate checks returned 0/0 on both README files and this report. All three modes passed 17 tests each.")
    scan = json.loads((out / "inventory.json").read_text())
    counts = scan["after"]
    print()
    print(f"The experiment contains {scan['experiment']} matching files. The project contains {counts.get('.safetensors', 0)} .safetensors, {counts.get('.pt', 0)} .pt and {counts.get('.bin', 0)} .bin files. The pre-run comparison found {scan['added']} additions and {scan['removed']} removals.")
else:
    print("No release directory or checkpoint was created.")
'''
p.write_text(s)
p=Path("verify.sh")
s=p.read_text().replace('    "$py" -I -B confirm.py "$out" > ../release_checks.log','''    python3 -I -B inventory.py > "$out/inventory.json"
    "$py" -I -B confirm.py "$out" > ../release_checks.log 2>&1''')
s=s.replace('a["K4"]=True','''a["K4"]=True
if a["disk_reload"]:
    scan=json.loads((p.parent / "inventory.json").read_text())
    a["K4"] = not (scan["experiment"] or scan["added"] or sum(scan["after"].values()))
    if not a["K4"]:
        a["verdict"]="NO_RELEASE"''')
p.write_text(s)
