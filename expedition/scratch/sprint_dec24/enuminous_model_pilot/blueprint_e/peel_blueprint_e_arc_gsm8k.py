#!/usr/bin/env python3
"""SOP-25/27 why-peel diagnostic for LPI-420 Blueprint E Stage-2.

Read-only, CPU-only, deterministic (R4 3/3): replicates the locked scorers
from modeling_e.py (NUMBER / LABEL regexes, arc_fields label mapping) against
the raw saved completions in evidence_e.json, reconstructs gold answers from
the pinned parquet sources via the partitions witness, classifies every
format-outside ARC response and every GSM8K response, and analyzes the
stage-2 telemetry for the decode-throughput gate.

Usage:
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 \
    [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B peel_blueprint_e_arc_gsm8k.py

Writes peel_blueprint_e_arc_gsm8k.json next to this script. Never writes to
the release directory. No network, no GPU, no HF uploads.
"""

import csv
import gzip
import json
import re
import statistics
from decimal import Decimal
from pathlib import Path

import pyarrow.parquet as parquet

HERE = Path(__file__).resolve().parent
CFG = json.loads((HERE / "stage1_e.json").read_bytes())
ROOT = Path(CFG["output"])  # [REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l (read-only)

# Locked scorer regexes, copied verbatim from modeling_e.py lines 22-23.
NUMBER = re.compile(r"(?m)^####[ \t]*([-+]?(?:\d[\d,]*(?:\.\d+)?|\.\d+))[ \t]*$")
LABEL = re.compile(r"[ \t\n]*([A-E])(?:[.)])?[ \t\n]*", re.ASCII)
# Diagnostic-only regexes (not part of the locked scorer).
STANDALONE_LETTER = re.compile(r"(?<![A-Za-z])([A-E])(?![A-Za-z])")
ANY_NUMBER = re.compile(r"[-+]?(?:\d[\d,]*(?:\.\d+)?|\.\d+)")


def iter_source(source):
    path = source["path"]
    if path.endswith(".json.gz"):
        with gzip.open(path, "rt", encoding="utf8") as stream:
            for line in stream:
                yield json.loads(line)
    else:
        file = parquet.ParquetFile(path)
        for batch in file.iter_batches(use_threads=False):
            yield from batch.to_pylist()


def arc_fields(record):
    """Verbatim from build_partitions_e.py / modeling_e.py."""
    items = zip(record["choices"]["label"], record["choices"]["text"], strict=True)
    choices = [(str(label), value) for label, value in items]
    labels = "ABCDE"[: len(choices)]
    keys = [label for label, _ in choices]
    assert len(set(keys)) == len(keys) and record["answerKey"] in keys
    return choices, labels, keys


def load_partition(name):
    witness = json.load(gzip.open(HERE / "partitions_e.json.gz", "rt"))
    picks = witness["partitions"][name]
    sources = CFG["data"]["sources"]
    wanted = {}
    for pick in picks:
        wanted.setdefault(pick["source"], set()).add(pick["index"])
    chosen = {}
    for key, indices in wanted.items():
        for index, row in enumerate(iter_source(sources[key])):
            if index in indices:
                chosen[key, index] = row
                if index == max(indices):
                    break
    return [chosen[pick["source"], pick["index"]] for pick in picks]


def dec(value):
    return Decimal(value.replace(",", ""))


def classify_arc(text, gold_letter, gold_text):
    """Replicate greedy_answer(sci) then peel format-outside responses."""
    match = LABEL.fullmatch(text)
    if match is not None:
        return ("correct" if match[1] == gold_letter else "valid_format_wrong", None)
    letters = STANDALONE_LETTER.findall(text)
    gold_in_letters = gold_letter in letters
    wrong_letters = sorted(set(letters) - {gold_letter})
    norm = lambda s: re.sub(r"\s+", " ", s.strip().lower())
    gold_text_present = norm(gold_text) in norm(text)
    if gold_in_letters:
        cat = "outside_gold_letter_in_prose"
    elif gold_text_present:
        cat = "outside_gold_answer_text_quoted"
    elif letters:
        cat = "outside_only_wrong_letters"
    else:
        cat = "outside_no_letter_degenerate"
    detail = dict(letters=letters, wrong_letters=wrong_letters,
                  gold_text_present=gold_text_present,
                  ends_with_letter=bool(re.search(r"[A-E][.)]?\s*$", text)))
    return cat, detail


def classify_gsm(text, gold):
    """Replicate greedy_answer(math) then peel format vs reasoning."""
    matches = NUMBER.findall(text)
    scorer_correct = len(matches) == 1 and dec(matches[0]) == dec(gold)
    has_hash = "####" in text
    all_numbers = ANY_NUMBER.findall(text)
    gold_anywhere = any(dec(n) == dec(gold) for n in all_numbers)
    last_number_gold = bool(all_numbers) and dec(all_numbers[-1]) == dec(gold)
    if scorer_correct:
        cat = "correct"
    elif gold_anywhere and last_number_gold:
        cat = "reasoning_right_format_wrong"  # gold is the final number but #### line missing/malformed
    elif gold_anywhere:
        cat = "gold_number_present_not_final"
    elif has_hash:
        cat = "hash_present_wrong_number"
    else:
        cat = "no_hash_wrong_reasoning"
    return cat, dict(scorer_correct=scorer_correct, n_hash_matches=len(matches),
                     has_hash=has_hash, gold_anywhere=gold_anywhere,
                     last_number_gold=last_number_gold, n_numbers=len(all_numbers))


def length_stats(texts):
    chars = [len(t) for t in texts]
    words = [len(t.split()) for t in texts]
    lines = [t.count("\n") + 1 for t in texts]
    def s(v):
        return dict(mean=round(statistics.mean(v), 2), median=statistics.median(v),
                    p90=sorted(v)[int(0.9 * (len(v) - 1))], max=max(v))
    return dict(chars=s(chars), words=s(words), lines=s(lines))


def telemetry():
    """Thermal/power ramp over the stage-2 run from the smi and nvml CSVs."""
    prefix = ROOT / "stage2_20261229T124316Z"
    smi = [{k.strip(): v.strip() for k, v in r.items()}
           for r in csv.DictReader(open(str(prefix) + "_smi.csv"))]
    temps = [int(r["temperature.gpu"]) for r in smi]
    powers = [float(r["power.draw [W]"]) for r in smi]
    utils = [int(r["utilization.gpu [%]"]) for r in smi]
    n = len(smi)
    third = n // 3
    windows = {}
    for name, sl in (("first_third", slice(0, third)),
                     ("middle_third", slice(third, 2 * third)),
                     ("last_third", slice(2 * third, n))):
        windows[name] = dict(
            temp_max=max(temps[sl]), temp_mean=round(statistics.mean(temps[sl]), 2),
            power_mean_w=round(statistics.mean(powers[sl]), 2),
            util_mean_pct=round(statistics.mean(utils[sl]), 2))
    nvml = list(csv.DictReader(open(str(prefix) + "_nvml.csv")))
    nvml_powers = [int(r["power_mw"]) / 1000.0 for r in nvml]
    return dict(smi_samples=n, temp_start=temps[0], temp_max=max(temps),
                temp_end=temps[-1], windows=windows,
                nvml_samples=len(nvml),
                nvml_power_mean_w=round(statistics.mean(nvml_powers), 3),
                nvml_power_max_w=max(nvml_powers))


def main():
    evidence = json.loads((ROOT / "evidence_e.json").read_bytes())
    arms = evidence["primary_arms"]
    sci_rows = load_partition("test_sci")
    math_rows = load_partition("test_math")
    assert len(sci_rows) == 150 and len(math_rows) == 150

    sci_gold = []
    for row in sci_rows:
        choices, labels, keys = arc_fields(row)
        idx = keys.index(row["answerKey"])
        sci_gold.append((labels[idx], choices[idx][1]))
    math_gold = []
    for row in math_rows:
        target = NUMBER.findall(row["answer"])
        assert len(target) == 1
        math_gold.append(target[0])

    report = dict(arms={}, telemetry=telemetry())
    for arm in arms:
        gen = evidence["transcripts"][arm]["generation"]
        arc_cats, arc_details = {}, []
        for text, (gold_letter, gold_text) in zip(gen["sci"], sci_gold, strict=True):
            cat, detail = classify_arc(text, gold_letter, gold_text)
            arc_cats[cat] = arc_cats.get(cat, 0) + 1
            if detail is not None:
                arc_details.append(detail)
        gsm_cats = {}
        for text, gold in zip(gen["math"], math_gold, strict=True):
            cat, _ = classify_gsm(text, gold)
            gsm_cats[cat] = gsm_cats.get(cat, 0) + 1
        outside = [t for t, (g, _) in zip(gen["sci"], sci_gold, strict=True)
                   if LABEL.fullmatch(t) is None]
        valid = [t for t in gen["sci"] if LABEL.fullmatch(t) is not None]
        report["arms"][arm] = dict(
            arc_categories=arc_cats,
            arc_outside_detail=dict(
                n=len(arc_details),
                ends_with_letter=sum(1 for d in arc_details if d["ends_with_letter"]),
                gold_text_present=sum(1 for d in arc_details if d["gold_text_present"])),
            gsm_categories=gsm_cats,
            lengths=dict(sci_all=length_stats(gen["sci"]),
                         sci_outside_format=length_stats(outside) if outside else None,
                         sci_valid_format=length_stats(valid) if valid else None,
                         math_all=length_stats(gen["math"]),
                         code_all=length_stats(gen["code"])))

    out = HERE / "peel_blueprint_e_arc_gsm8k.json"
    out.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")

    # Console summary.
    arc_order = ["correct", "valid_format_wrong", "outside_gold_letter_in_prose",
                 "outside_gold_answer_text_quoted", "outside_only_wrong_letters",
                 "outside_no_letter_degenerate"]
    gsm_order = ["correct", "reasoning_right_format_wrong", "gold_number_present_not_final",
                 "hash_present_wrong_number", "no_hash_wrong_reasoning"]
    print("ARC categories (of 150):")
    header = ["arm"] + arc_order
    print("| " + " | ".join(header) + " |")
    for arm in arms:
        cats = report["arms"][arm]["arc_categories"]
        print("| " + " | ".join([arm] + [str(cats.get(k, 0)) for k in arc_order]) + " |")
    print("\nGSM8K categories (of 150):")
    print("| " + " | ".join(["arm"] + gsm_order) + " |")
    for arm in arms:
        cats = report["arms"][arm]["gsm_categories"]
        print("| " + " | ".join([arm] + [str(cats.get(k, 0)) for k in gsm_order]) + " |")
    print("\nTelemetry:", json.dumps(report["telemetry"], indent=1))
    print("\nWrote", out)


if __name__ == "__main__":
    main()
