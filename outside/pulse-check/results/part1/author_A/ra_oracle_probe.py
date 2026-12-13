"""Author A: twelve attack probes written from the S19a report text (section 7.3), run against the
S19a oracle public guards in the copy. No bare assert. Usage: <corpus_copy_root>"""
import collections.abc
import json
import os
import sys

ROOT = sys.argv[1]
sys.path.insert(0, os.path.join(ROOT, "torus-knot-analysis/track-s19a-torus-activity-tomography"))
import torus_activity_oracle as o  # noqa: E402


def run(fn):
    try:
        fn()
        return "ACCEPTED"
    except o.TorusActivityError as e:
        return "BLOCKED_TYPED:" + e.code
    except BaseException as e:
        return "RAW_" + type(e).__name__


class IntSub(int):
    pass


class ListSub(list):
    pass


class DictSub(dict):
    pass


class StrSub(str):
    pass


class LyingSeq(collections.abc.Sequence):
    def __len__(self):
        return 3

    def __getitem__(self, i):
        raise IndexError(i)


class LyingMap(collections.abc.Mapping):
    def __len__(self):
        return 2

    def __iter__(self):
        return iter(())

    def __getitem__(self, k):
        raise KeyError(k)


cyc = []
cyc.append(cyc)
deep = []
cur = deep
for _ in range(1500):
    n = []
    cur.append(n)
    cur = n
res = {}
res["V01_non_ascii_digest"] = run(lambda: o.constant_time_hex64_equal("é" * 64, "a" * 64))
res["V02_lone_surrogate_digest"] = run(lambda: o.constant_time_hex64_equal(chr(0xD800) * 64, "a" * 64))
res["V03_inmemory_10pow5000"] = run(lambda: o.canonical_json_bytes({"x": 10 ** 5000}))
res["V04_json_5000_digit_token"] = run(lambda: o.parse_strict_json('{"x": ' + "9" * 5000 + "}"))
res["V05a_python_list_1500_deep"] = run(lambda: o.validate_json_value(deep))
res["V05b_cyclic_list"] = run(lambda: o.validate_json_value(cyc))
res["V06_json_100_deep"] = run(lambda: o.parse_strict_json("[" * 100 + "]" * 100))
res["V07_bool_as_int"] = run(lambda: o.require_int(True, "x"))
res["V08_int_subclass"] = run(lambda: o.validate_json_value({"x": IntSub(1)}))
res["V09a_list_subclass"] = run(lambda: o.validate_json_value({"x": ListSub([1])}))
res["V09b_lying_sequence"] = run(lambda: o.require_seq(LyingSeq(), "x"))
res["V10a_dict_subclass"] = run(lambda: o.validate_json_value(DictSub(a=1)))
res["V10b_lying_mapping"] = run(lambda: o.require_mapping(LyingMap(), "x"))
res["V11_duplicate_keys"] = run(lambda: o.parse_strict_json('{"a": 1, "a": 2}'))
res["V12a_float"] = run(lambda: o.parse_strict_json('{"a": 1.5}'))
res["V12b_nan"] = run(lambda: o.parse_strict_json('{"a": NaN}'))
res["V12c_infinity"] = run(lambda: o.parse_strict_json('{"a": Infinity}'))
res["V12d_neg_infinity"] = run(lambda: o.parse_strict_json('{"a": -Infinity}'))
res["EXTRA_str_subclass_input"] = run(lambda: o.parse_strict_json(StrSub('{"a": 1}')))
res["EXTRA_lone_surrogate_text"] = run(lambda: o.parse_strict_json('{"a": "' + chr(0xD800) + '"}'))
res["EXTRA_json_escaped_surrogate"] = run(lambda: o.parse_strict_json('{"a": "\\ud800"}'))
res["POSITIVE_valid_doc"] = run(lambda: o.parse_strict_json('{"a": [1, 2, {"b": "c"}], "d": null, "e": true}'))
res["POSITIVE_valid_digest"] = run(lambda: o.constant_time_hex64_equal("a" * 64, "a" * 64))
vec = [k for k in res if k.startswith("V")]
res["_summary"] = {"vector_probes": len(vec), "blocked_typed": sum(1 for k in vec if res[k].startswith("BLOCKED_TYPED")),
                   "raw_or_accepted": [k for k in vec if not res[k].startswith("BLOCKED_TYPED")]}
sys.stdout.write(json.dumps(res, sort_keys=True, indent=1) + "\n")
