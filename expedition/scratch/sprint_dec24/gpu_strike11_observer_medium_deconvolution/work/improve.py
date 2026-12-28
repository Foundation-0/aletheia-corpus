from pathlib import Path
p=Path('../deliverable/src/verify_cpu.py')
t=p.read_text().replace('    gates["hardware"] = True','''    gates["hardware"] = (meta["success"] and trace["live_bytes"] == 0 and
                         trace["peak_mib"] <= 5939 and trace["post_mib"] < 50 and
                         trace["post_util"] == 0)''')
t=t.replace('    peak = max(','''    check(all(0 <= int(v["utilization"]) <= 100 and 0 < float(v["temp"]) < 150
              and 0 <= float(v["memory_mib"]) <= 8192 for v in samples), "board samples")
    peak = max(''')
t=t.replace('        check(row["target_hz"]', '''        check(row["source"] == ("pynvml-stage" if row is meta else "pynvml"), "sensor")
        check(max(float(s["temp"]) for s in samples[lo:hi]) == row["gpu_temp_c"], "temperature")
        check(row["target_hz"]''')
t=t.replace('        check(all(len(v["ids"]) == 64 for v in rows), "emissions")','''        corpus = json.loads((ROOT/"inputs.json").read_text())["projection"]["corpus"]
        check(all(v[4] == corpus[v[0]] for v in data["inputs"]), "corpus digest")
        check(all(len(v["ids"]) == 64 for v in rows), "emissions")''')
t=t.replace('        check(len(set(data["splits"]))', '''        check(all(0 <= y < 32 for y in data["labels"]), "labels")
        check(len(set(data["splits"]))''')
t=t.replace('    hits = [','''    check(all(0 <= idx < 32 for idx in pred), "predicted class")
    hits = [''')
p.write_text(t)
p=Path('package.py')
t=p.read_text().replace('write(r/\'inputs.json\',',"""base['corpus']['train']='e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7'
write(r/'inputs.json',""")
p.write_text(t)
