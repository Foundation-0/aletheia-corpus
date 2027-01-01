#!/usr/bin/env python3
"""Lexical overlap versus semantic inference versus false merges.

Reads the Bayt43 fixture and lexicon. Pure stdlib. No bare asserts.
Scores raw, rasm, stem, and root coarsening, then conceptual graphs,
invariant-only C, and residual-retaining C+quote/pun.

Root coarsening is not scored by raw edge overlap. The report carries the
2x2 (lexical high/low x semantic preserved/broken), the false-merge rate on
minimal pairs, and the null-normalized lift.
"""

from __future__ import annotations

import importlib.util
import json
import os
from fractions import Fraction


CONTENT_KINDS = {"verb", "noun", "homograph", "probe", "numeral", "quote"}
TOKEN_LEVELS = ["raw", "rasm", "stem", "root"]
REP_LEVELS = TOKEN_LEVELS + [
    "concept_graph",
    "invariant_only",
    "residual_retaining",
    "lossy_pool",
    "reversible_state",
]
LEXICAL_HIGH = Fraction(2, 5)
SMOOTH = Fraction(1, 100)
NULL_PER_LANG = 400


def die(msg):
    raise SystemExit("REQUIRE: " + msg)


def require(cond, msg):
    if not cond:
        die(msg)


def load_builder():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "build_shared_benchmark.py")
    spec = importlib.util.spec_from_file_location("bayt43_builder", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def micro(value):
    if value is None:
        return None
    scaled = value * 1000000
    return int(scaled + Fraction(1, 2))


def mean_fraction(values):
    if not values:
        return None
    total = Fraction(0)
    for value in values:
        total += value
    return total / len(values)


def jaccard(left, right):
    a = set(left)
    b = set(right)
    if not a and not b:
        return Fraction(1)
    union = len(a | b)
    if union == 0:
        return Fraction(1)
    return Fraction(len(a & b), union)


def pack_rate(num, den):
    if den == 0:
        return {"den": 0, "num": 0, "rate_1e6": None}
    return {"den": den, "num": num, "rate_1e6": micro(Fraction(num, den))}


def pack_mean(values):
    if not values:
        return {"mean_1e6": None, "n": 0}
    return {"mean_1e6": micro(mean_fraction(values)), "n": len(values)}


def lossy_key(c_obj, c_key):
    if c_obj["signed_legs"]:
        return "sum:" + str(sum(c_obj["signed_legs"]))
    if c_obj["cycle_edges"]:
        return "nedge:" + str(len(c_obj["cycle_edges"]))
    return "C:" + c_key


def reversible_key(c_obj, c_key, canon):
    if c_obj["signed_legs"]:
        return "legs:" + ",".join(str(value) for value in c_obj["signed_legs"])
    if c_obj["cycle_edges"]:
        return "edges:" + canon(c_obj["cycle_edges"])
    return "C:" + c_key


def content_of(entries, level, rasm_of):
    forms = []
    for entry in entries:
        if entry["kind"] not in CONTENT_KINDS:
            continue
        if level == "raw":
            forms.append(entry["surface"])
        elif level == "rasm":
            forms.append(rasm_of(entry["lang"], entry["surface"]))
        elif level == "stem":
            forms.append(entry["stem"])
        else:
            forms.append(entry["root"])
    return forms


def probe_of(entries, level, rasm_of):
    forms = []
    for entry in entries:
        if entry["kind"] != "probe":
            continue
        if level == "raw":
            forms.append(entry["surface"])
        elif level == "rasm":
            forms.append(rasm_of(entry["lang"], entry["surface"]))
        elif level == "stem":
            forms.append(entry["stem"])
        else:
            forms.append(entry["root"])
    return forms


def analyze_row(row, lex, rasm_of, canon):
    lang = row["lang"]
    residue = row["diagnostic_gold_R"]
    tokens = row["surface_text"].split(" ")
    offset = residue["core_token_offset"]
    length = residue["core_token_len"]
    require(offset + length <= len(tokens), "core span " + row["item_id"])
    core = tokens[offset:offset + length]
    entries = []
    for surface in core:
        meta = lex.get((lang, surface))
        require(meta is not None, "missing lexicon {0}:{1}".format(lang, surface))
        entries.append(meta)
    c_obj = row["diagnostic_gold_C"]
    c_key = canon(c_obj)
    root_forms = tuple(sorted(entry["root"] for entry in entries if not entry["closed"]))
    keys = {
        "raw": tuple(entry["surface"] for entry in entries),
        "rasm": tuple(rasm_of(lang, entry["surface"]) for entry in entries),
        "stem": tuple(entry["stem"] for entry in entries),
        "root": root_forms,
        "concept_graph": c_key,
        "invariant_only": c_key,
        "residual_retaining": c_key + "|" + residue["quoted_string"] + "|" + residue["pun_surface"],
        "lossy_pool": lossy_key(c_obj, c_key),
        "reversible_state": reversible_key(c_obj, c_key, canon),
    }
    content = {level: content_of(entries, level, rasm_of) for level in TOKEN_LEVELS}
    probe = {level: probe_of(entries, level, rasm_of) for level in TOKEN_LEVELS}
    return {
        "align": row["align_group_id"],
        "bucket": row["seq_len_bucket"],
        "c_key": c_key,
        "content": content,
        "entries": entries,
        "family": row["template_family"],
        "gold": row["gold_answer_concept"],
        "item_id": row["item_id"],
        "keys": keys,
        "lang": lang,
        "pair": row["minimal_pair_id"],
        "para": row["paraphrase_group_id"],
        "perturb": row["pair_perturbation_type"],
        "probe": probe,
        "quoted": residue["quoted_string"],
        "pun": residue["pun_surface"],
        "reg": row["register"],
        "residual": row["requires_residual"],
        "side": row["pair_side"],
        "split": row["split"],
        "task": row["task_family"],
        "uncertain": row["ambiguity_flag"] == "UNCERTAIN",
        "world": row["world_id"],
    }


def load_lexicon(path):
    with open(path, "r", encoding="utf-8") as handle:
        document = json.load(handle)
    table = {}
    for entry in document["entries"]:
        table[(entry["lang"], entry["surface"])] = entry
    return table


def load_items(path):
    rows = []
    with open(path, "r", encoding="utf-8") as handle:
        for line in handle:
            line = line.strip()
            if line:
                rows.append(json.loads(line))
    return rows


def group_by(rows, key):
    groups = {}
    for row in rows:
        groups.setdefault(row[key], []).append(row)
    return groups


def couples(group, gold_diff):
    out = []
    for i in range(len(group)):
        for j in range(i + 1, len(group)):
            left = group[i]
            right = group[j]
            differs = left["gold"] != right["gold"]
            if differs == gold_diff:
                out.append((left, right))
    return out


def false_merge_counts(groups, level):
    merges = 0
    total = 0
    for group in groups:
        for left, right in couples(group, True):
            total += 1
            if left["keys"][level] == right["keys"][level]:
                merges += 1
    return merges, total


def matrix_for(pairs, level):
    cells = {
        "high_lex_sem_broken": 0,
        "high_lex_sem_ok": 0,
        "low_lex_sem_broken": 0,
        "low_lex_sem_ok": 0,
    }
    for left, right in pairs:
        lexical = jaccard(left["content"]["raw"], right["content"]["raw"])
        high = lexical >= LEXICAL_HIGH
        same_key = left["keys"][level] == right["keys"][level]
        same_c = left["c_key"] == right["c_key"]
        sem_ok = same_key == same_c
        if high and sem_ok:
            cells["high_lex_sem_ok"] += 1
        elif high:
            cells["high_lex_sem_broken"] += 1
        elif sem_ok:
            cells["low_lex_sem_ok"] += 1
        else:
            cells["low_lex_sem_broken"] += 1
    return cells


def decoder_fail(row, builder, mode):
    """True when this encoding does not recover gold_answer_concept.

    Invariant-only calls answer_from_c. Residual items must miss, because the
    quoted string and the pun surface are not in C. Residual-retaining mode
    reads those two R fields and must match gold.
    """
    if mode == "invariant_only":
        got = builder.answer_from_c(json.loads(row["c_key"]))
        return got != row["gold"]
    if row["residual"]:
        got = row["quoted"] or row["pun"]
        return got != row["gold"]
    got = builder.answer_from_c(json.loads(row["c_key"]))
    return got != row["gold"]


def lcg_indices(count, seed):
    value = seed & 0x7FFFFFFF
    out = []
    for _ in range(count):
        value = (1103515245 * value + 12345) & 0x7FFFFFFF
        out.append(value)
    return out


def null_pairs(rows):
    by_lang = {}
    for row in rows:
        if row["bucket"] != 0:
            continue
        by_lang.setdefault(row["lang"], []).append(row)
    picked = []
    for lang_i, lang in enumerate(sorted(by_lang)):
        pool = by_lang[lang]
        if len(pool) < 2:
            continue
        stream = lcg_indices(NULL_PER_LANG * 8, 1000 + lang_i)
        cursor = 0
        got = 0
        guard = 0
        while got < NULL_PER_LANG and guard < NULL_PER_LANG * 20:
            guard += 1
            left = pool[stream[cursor % len(stream)] % len(pool)]
            cursor += 1
            right = pool[stream[cursor % len(stream)] % len(pool)]
            cursor += 1
            if left["world"] == right["world"] or left["family"] == right["family"]:
                continue
            if left["item_id"] >= right["item_id"]:
                continue
            picked.append((left, right))
            got += 1
        require(got == NULL_PER_LANG, "null sample short for " + lang)
    return picked


def overlap_block(pairs, kind):
    block = {}
    for level in TOKEN_LEVELS:
        scores = []
        for left, right in pairs:
            scores.append(jaccard(left[kind][level], right[kind][level]))
        block[level] = pack_mean(scores)
    return block


def lift_block(true_block, null_block):
    lifts = {}
    for level in TOKEN_LEVELS:
        if true_block[level]["mean_1e6"] is None or null_block[level]["mean_1e6"] is None:
            lifts[level] = None
            continue
        true_m = Fraction(true_block[level]["mean_1e6"], 1000000)
        null_m = Fraction(null_block[level]["mean_1e6"], 1000000)
        lifts[level] = micro((true_m + SMOOTH) / (null_m + SMOOTH))
    return lifts


def nondecreasing(block):
    values = [block[level]["mean_1e6"] for level in TOKEN_LEVELS]
    if any(value is None for value in values):
        return False
    return values[0] <= values[1] <= values[2] <= values[3]


def rate_of(merges, total):
    packed = pack_rate(merges, total)
    return packed["rate_1e6"]


def main():
    builder = load_builder()
    here = os.path.dirname(os.path.abspath(__file__))
    fix = os.path.join(here, "fixtures")
    items = load_items(os.path.join(fix, "bayt43_items.jsonl"))
    lex = load_lexicon(os.path.join(fix, "bayt43_lexicon.json"))
    rows = [analyze_row(row, lex, builder.rasm_of, builder.canon) for row in items]
    natural = [row for row in rows if row["bucket"] == 0]
    scaled = [row for row in rows if row["bucket"] != 0]

    para_groups = group_by(natural, "para")
    para_pairs = []
    for group in para_groups.values():
        require(len(group) == 2, "paraphrase group size")
        para_pairs.append((group[0], group[1]))
    minimal_groups = []
    for group in group_by(natural, "pair").values():
        if len({row["gold"] for row in group}) > 1:
            minimal_groups.append(group)
    minimal_pairs = []
    for group in minimal_groups:
        minimal_pairs.extend(couples(group, True))
    cross_pairs = []
    for group in group_by(natural, "align").values():
        for i in range(len(group)):
            for j in range(i + 1, len(group)):
                if group[i]["lang"] != group[j]["lang"]:
                    cross_pairs.append((group[i], group[j]))
    nulls = null_pairs(natural)

    true_overlap = overlap_block(para_pairs, "content")
    probe_overlap = overlap_block(para_pairs, "probe")
    null_overlap = overlap_block(nulls, "content")
    by_lang = {}
    for lang in sorted({row["lang"] for row in natural}):
        subset = [pair for pair in para_pairs if pair[0]["lang"] == lang]
        by_lang[lang] = overlap_block(subset, "content")
    lifts = lift_block(true_overlap, null_overlap)

    merge_summary = {}
    infer_loss = {}
    lexical_loss = {}
    for level in REP_LEVELS:
        merges, total = false_merge_counts(minimal_groups, level)
        merge_summary[level] = pack_rate(merges, total)
        infer_loss[level] = merge_summary[level]["rate_1e6"]
        if level in TOKEN_LEVELS:
            mean_j = true_overlap[level]["mean_1e6"]
            lexical_loss[level] = None if mean_j is None else 1000000 - mean_j
        else:
            lexical_loss[level] = None

    by_perturb = {}
    perturb_groups = {}
    for group in minimal_groups:
        perturb_groups.setdefault(group[0]["perturb"], []).append(group)
    for perturb, groups in sorted(perturb_groups.items()):
        by_perturb[perturb] = {}
        for level in ("raw", "root", "invariant_only", "residual_retaining", "concept_graph"):
            merges, total = false_merge_counts(groups, level)
            by_perturb[perturb][level] = pack_rate(merges, total)

    strata_pairs = {
        "cross_lang": cross_pairs,
        "minimal_pair": minimal_pairs,
        "paraphrase": para_pairs,
    }
    matrix = {}
    for name, pairs in strata_pairs.items():
        matrix[name] = {}
        for level in ("raw", "rasm", "stem", "root", "concept_graph", "invariant_only", "residual_retaining"):
            matrix[name][level] = matrix_for(pairs, level)

    inv_fail = 0
    res_fail = 0
    fail_inv = 0
    fail_res = 0
    fail_n = 0
    for row in natural:
        if decoder_fail(row, builder, "invariant_only"):
            inv_fail += 1
        if decoder_fail(row, builder, "residual"):
            res_fail += 1
        if row["perturb"] in {"quotation", "wordplay"}:
            fail_n += 1
            if decoder_fail(row, builder, "invariant_only"):
                fail_inv += 1
            if decoder_fail(row, builder, "residual"):
                fail_res += 1
    require(fail_n > 0, "no failure controls")
    require(fail_inv == fail_n, "invariant-only answered a quotation or pun")
    require(fail_res == 0, "residual encoding missed a quotation or pun")
    # Gold that is a function of C must not collide in the concept graph.
    # Quotation and wordplay golds live in R, so those collisions are expected
    # and are reported under failure controls instead of this gate.
    c_groups = [group for group in minimal_groups if not group[0]["residual"]]
    c_merges, c_total = false_merge_counts(c_groups, "concept_graph")
    require(c_merges == 0, "concept graph false merge on C-distinguished pairs")
    require(all(row["gold"] == "UNCERTAIN" for row in natural if row["uncertain"]), "uncertain flattened")

    scaled_groups = []
    for group in group_by(scaled, "pair").values():
        if len({row["gold"] for row in group}) > 1:
            scaled_groups.append(group)
    scaled_merge = {}
    for level in ("raw", "root", "invariant_only"):
        merges, total = false_merge_counts(scaled_groups, level)
        scaled_merge[level] = pack_rate(merges, total)

    def perturb_rate(name, level):
        packed = by_perturb.get(name, {}).get(level)
        if not packed:
            return None
        return packed["rate_1e6"]

    same_gold_agree = {"invariant_only": [0, 0], "raw": [0, 0]}
    for group in group_by([row for row in natural if row["perturb"] == "binding_order"], "pair").values():
        for left, right in couples(group, False):
            for level in ("invariant_only", "raw"):
                same_gold_agree[level][1] += 1
                if left["keys"][level] == right["keys"][level]:
                    same_gold_agree[level][0] += 1

    synth_groups = [group for group in minimal_groups if group[0]["perturb"] in {"signed_transport", "cycle_lock"}]
    synth = {}
    for level in ("lossy_pool", "reversible_state", "concept_graph"):
        merges, total = false_merge_counts(synth_groups, level)
        synth[level] = pack_rate(merges, total)

    h1 = nondecreasing(true_overlap) and nondecreasing(probe_overlap)
    h2 = lifts["raw"] is not None and lifts["root"] is not None and lifts["raw"] > lifts["root"]
    h3 = (
        (perturb_rate("negation", "root") or 0) > (perturb_rate("negation", "raw") or 0)
        and (perturb_rate("role_swap", "root") or 0) > (perturb_rate("role_swap", "raw") or 0)
        and (perturb_rate("evidentiality", "root") or 0) > (perturb_rate("evidentiality", "raw") or 0)
        and (perturb_rate("binding_order", "root") or 0) > (perturb_rate("binding_order", "raw") or 0)
    )
    h4 = fail_inv == fail_n and fail_res == 0
    h5 = c_merges == 0
    pronoun_rows = [row for row in natural if row["perturb"] == "ambiguous_pronoun"]
    contested_rows = [row for row in natural if row["perturb"] == "contested_reading"]
    amb_rows = [row for row in pronoun_rows if row["side"] == "amb"]
    exp_rows = [row for row in pronoun_rows if row["side"] == "exp"]
    h6 = (
        len(amb_rows) > 0
        and len(contested_rows) > 0
        and all(row["gold"] == "UNCERTAIN" for row in amb_rows)
        and all(row["gold"] == "UNCERTAIN" for row in contested_rows)
        and all(row["gold"] != "UNCERTAIN" for row in exp_rows)
        and all(row["gold"] == "UNCERTAIN" for row in natural if row["uncertain"])
    )
    require(h4 and h5 and h6, "benchmark validity H4/H5/H6 failed")

    cross_raw = overlap_block(cross_pairs, "content")
    report = {
        "cross_lang_content_jaccard_1e6": {level: cross_raw[level]["mean_1e6"] for level in TOKEN_LEVELS},
        "decoder": {
            "failure_control_invariant_loss_1e6": micro(Fraction(fail_inv, fail_n)),
            "failure_control_n": fail_n,
            "failure_control_residual_loss_1e6": micro(Fraction(fail_res, fail_n)),
            "invariant_only": pack_rate(inv_fail, len(natural)),
            "residual_retaining": pack_rate(res_fail, len(natural)),
        },
        "definitions": {
            "false_merge": "Share of different-gold minimal-pair couples whose representation key is identical.",
            "lexical_axis": "Raw content-token Jaccard. High means at least 0.40. Content kinds are verb, noun, homograph, probe, numeral, quote.",
            "lexical_overlap_loss": "1000000 minus mean paraphrase content Jaccard at that level, in millionths.",
            "lift": "(mean true paraphrase Jaccard + 0.01) / (mean cross-family null Jaccard + 0.01).",
            "semantic_axis": "A level preserves meaning when its key agrees if and only if canonical C agrees.",
            "semantic_inference_loss": "False-merge rate of that level on natural-length minimal pairs. Invariant and residual decoder loss are reported separately.",
        },
        "concept_graph_on_c_distinguished": pack_rate(c_merges, c_total),
        "false_merge": merge_summary,
        "false_merge_by_perturbation": by_perturb,
        "false_merge_length_scaled": scaled_merge,
        "hypotheses": {
            "H1_overlap_nondecreasing_raw_rasm_stem_root": h1,
            "H2_lift_raw_gt_root": h2,
            "H3_root_false_merge_exceeds_raw_on_negation_role_evidential_binding": h3,
            "H4_invariant_fails_quote_and_pun_residual_recovers": h4,
            "H5_concept_graph_false_merge_is_zero": h5,
            "H6_ambiguity_and_contested_stay_uncertain": h6,
        },
        "item_count": len(rows),
        "length_scaled_item_count": len(scaled),
        "lexical_overlap_loss_1e6": lexical_loss,
        "matrix_2x2": matrix,
        "natural_item_count": len(natural),
        "paraphrase_overlap": {
            "adjunct_probe_only": probe_overlap,
            "all_content": true_overlap,
            "by_lang_all_content": by_lang,
            "lift_1e6": lifts,
            "null_cross_family": null_overlap,
        },
        "schema_version": "bayt43.loss.v1",
        "semantic_inference_loss_1e6": infer_loss,
        "smoothing": "0.01 added to true and null means before the lift ratio",
        "synth_state": synth,
        "threshold_raw_jaccard": "0.40",
        "veto_observations": {
            "binding_same_gold_invariant_agreement": pack_rate(same_gold_agree["invariant_only"][0], same_gold_agree["invariant_only"][1]),
            "binding_same_gold_raw_ordered_agreement": pack_rate(same_gold_agree["raw"][0], same_gold_agree["raw"][1]),
            "causative_form_root_false_merge_1e6": perturb_rate("causative_form", "root"),
            "embedded_possessive_negation_root_false_merge_1e6": perturb_rate("embedded_possessive_negation", "root"),
            "evidentiality_root_false_merge_1e6": perturb_rate("evidentiality", "root"),
            "negation_root_false_merge_1e6": perturb_rate("negation", "root"),
            "noun_class_root_false_merge_1e6": perturb_rate("noun_class", "root"),
            "possessive_negation_root_false_merge_1e6": perturb_rate("possessive_negation", "root"),
            "quotation_invariant_false_merge_1e6": perturb_rate("quotation", "invariant_only"),
            "quotation_residual_false_merge_1e6": perturb_rate("quotation", "residual_retaining"),
            "scope_root_false_merge_1e6": perturb_rate("scope", "root"),
            "wordplay_invariant_false_merge_1e6": perturb_rate("wordplay", "invariant_only"),
            "wordplay_root_false_merge_1e6": perturb_rate("wordplay", "root"),
        },
    }
    payload = json.dumps(report, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    require("\u2014" not in payload, "em dash in loss report")
    require("/home/" not in payload, "host path in loss report")
    text = payload + "\n"
    out_path = os.path.join(fix, "bayt43_loss_report.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as handle:
        handle.write(text)
    digest = __import__("hashlib").sha256(text.encode("utf-8")).hexdigest()
    print("loss_items {0}".format(len(rows)))
    print("sha256 loss {0}".format(digest))
    print("H1 {0} H2 {1} H3 {2} H4 {3} H5 {4} H6 {5}".format(h1, h2, h3, h4, h5, h6))
    print("lift raw {0} root {1}".format(lifts["raw"], lifts["root"]))
    print("overlap {0}".format(" ".join(str(true_overlap[level]["mean_1e6"]) for level in TOKEN_LEVELS)))
    print("quote_inv {0} quote_res {1}".format(
        perturb_rate("quotation", "invariant_only"),
        perturb_rate("quotation", "residual_retaining"),
    ))
    print("neg_root {0} role_root {1} evid_root {2} class_root {3}".format(
        perturb_rate("negation", "root"),
        perturb_rate("role_swap", "root"),
        perturb_rate("evidentiality", "root"),
        perturb_rate("noun_class", "root"),
    ))


if __name__ == "__main__":
    main()
