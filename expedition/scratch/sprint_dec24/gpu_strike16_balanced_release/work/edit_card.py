from pathlib import Path
p=Path("card.py")
s=p.read_text().replace('def render(fit, audit, digest):','def render(fit, audit, digest):')
s=s.replace('    q = fit["quality"]','''    q = fit["quality"]
    changes = " / ".join(f'{fit["criteria"][k]["drop_pct"]:.3f}%' for k in KEYS)
    matches = []
    for name, k in zip(TITLES[1:], KEYS[1:], strict=True):
        for arm, label in (("A", "Original (A)"), (best, "Deconv")):
            g = fit["greedy"][arm][k]
            matches.append(f"| {name} | {label} | {g['exact']}/8 | {g['matched']}/128 |")
    greedy = "\\n".join(matches)''')
s=s.replace('v = audit["timing"][a]','v = audit["cold"]["timing"][a]')
s=s.replace('Changing the scales already stored in', '''This is a packed text generator for CUDA users. Adjusting the group scales and final normalisation in''').replace('on all 24 test windows.', 'on 24/24 test windows.')
s=s.replace('## Getting started','''<p align="center"><a href="verification_receipt.json">Measurements</a> | <a href="NVML_TELEMETRY.json">Board samples</a> | <a href="SHA256SUMS">Checksums</a></p>

## Getting started''')
s=s.replace('A fit on 48', '''| Checkpoint property | Value |
|---|---|
| Calibration | 16,384 tokens, 75% prose and 25% code |
| Tensor layout | 1,008 original keys, shapes and data types |
| Additional weight bytes | 0 |
| Additional operations per token | 0 |

A fit on 48''')
s=s.replace('Forward KL compares the full BF16 distribution to the packed model.', '''Forward KL measures how far the packed model's next-token probabilities diverge from the BF16 teacher's. After a fresh load from disk, this gap fell by {changes} against the original (A), in table order. A control that shuffled the scale changes within each projection won 0/24 windows in the original evaluation.

Top-1 agreement counts positions where both models chose the same token.''')
a=s.index('On eight prompts')
b=s.index('### Energy',a)
s=s[:a]+'''## Greedy continuations

Each model received the first 32 tokens of each window and generated 16 more. Each step took the most probable token. The counts compare each model with the BF16 teacher.

| Split | Model | Exact continuations | Matching positions |
|---|---|---:|---:|
{greedy}

One early difference changes the remaining context. These samples measure how closely the models agree. They cannot establish reasoning accuracy on either dataset.

'''+s[b:]
s=s.replace('Four paired trials alternated model order.', 'Four paired trials alternated model order after the disk reload.').replace('changed by {audit["delta"]:+.6f}%.','changed by {audit["cold"]["delta"]:+.6f}% (original calibration run {audit["delta"]:+.6f}%).')
s=s.replace('The energy columns pool', '\n\nThe energy columns pool')
s=s.replace('Energy readings are not guaranteed', '''The receipt records these columns as `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j` and `energy_wh_run`.

Energy readings are not guaranteed''')
s=s.replace('The local runtime reloaded', '''<details>
<summary>Check the runtime and checkpoint</summary>

```bash
python3 -I -B test_cpu.py
python3 -I -B verify_gpu.py
```

The GPU check compares the two decoders on two prompts. The separate test across all three datasets used the full vocabulary. The local runtime reloaded''')
s=s.replace('The weights retain', '''The [decoder](v4_turbo/decode.py) checks the new checkpoint digest before loading. The [CUDA kernels](v4_turbo/) are unchanged.

</details>

The weights retain''')
s=s.replace('Track S\\d|LPI-|SOP-|EXP-|GPU_STRIKE', 'Track S|LPI-|SOP-|EXP-|KG-|CS-|AUDIT-|STRIKE|shahid')
s=s.replace('out / "fit.csv.gz"', 'out / "cold.csv.gz"')
s=s.replace('timing=audit["timing"],','''timing=audit["cold"]["timing"],
        calibration_run_timing=audit["timing"],
        calibration_run_median_pct=audit["delta"],
        staged_tests=audit["cold"]["status"],
        post_exit_mib=audit["cold"]["post_exit_mib"],
        greedy=fit["greedy"],
        criteria=fit["criteria"],
        cold_logit_sha256=fit["logit_sha256"],''')
s=s.replace('median_pct=audit["delta"],\n        board','median_pct=audit["cold"]["delta"],\n        board')
s=s.replace('    def digests():','''    def digests():''')
s=s.replace('            if p.is_file()\n', '            if p.is_file() and p.name != "SHA256SUMS"\n')
s=s.replace('    write("verification_receipt.json", info)','''    info["file_sha256"].pop("verification_receipt.json", None)
    write("verification_receipt.json", info)''')
s += '''

def measured(out):
    cold = json.loads((out / "cold.json").read_text())
    fit = json.loads((out / "fit.json").read_text())
    return dict(cold, best=fit["best"], layout_check=fit["layout_check"])


if __name__ == "__main__":
    import sys

    out = Path(sys.argv[1])
    audit = json.loads((out / "audit.json").read_text())
    record = audit["disk_reload"]
    dest = Path.home() / "hf-releases" / NAME
    check(record["path"] == str(dest) and not dest.is_symlink(), "stage")
    check(sha(dest / "model.safetensors") == record["sha256"], "checkpoint hash")
    finish(dest, measured(out), audit, record, out)
'''
p.write_text(s.replace('Hz. Trapezoidal','Hz. Trapezoidal').replace('interval. \n','interval.\n'))
p=Path("confirm.py")
s=p.read_text().replace('from card import check_card, NAME, render, sha','from card import check_card, NAME, render, sha, measured').replace('fit = json.loads((out / "fit.json").read_text())','fit = measured(out)')
s=s.replace('    if name not in ("model.safetensors", "README.md", "NVML_TELEMETRY.json"):', '''    if name == "v4_turbo/decode.py":
        original = dest.with_name(NAME.removesuffix("-Deconv")) / name
        check(sha(original) == base["packed/" + name], "parent decoder")
        pin = base["packed/model.safetensors"].encode()
        source = original.read_bytes()
        check(source.count(pin) == 1 and (dest / name).read_bytes() ==
              source.replace(pin, record["sha256"].encode()), "decoder pin")
    elif name not in ("model.safetensors", "README.md", "NVML_TELEMETRY.json"):''')
s=s.replace('for mode in ("-I -B",', '''check(receipt["cold_logit_sha256"] == fit["logit_sha256"]
      and receipt["timing"] == audit["cold"]["timing"]
      and receipt["criteria"] == fit["criteria"]
      and receipt["greedy"] == fit["greedy"], "cold receipt")
for mode in ("-I -B",''')
p.write_text(s)
