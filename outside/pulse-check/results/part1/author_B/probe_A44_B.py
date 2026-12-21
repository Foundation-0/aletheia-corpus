"""Author B: row A44. Fresh probes: twelve attack vectors against the S19a oracle's own guards.
Run: python3 -I -B probe_A44_B.py <corpus_copy_dir>"""
import importlib.util
import json
import os
import sys

ROOT = sys.argv[1]
p = os.path.join(ROOT, "torus-knot-analysis", "track-s19a-torus-activity-tomography", "torus_activity_oracle.py")
spec = importlib.util.spec_from_file_location("oracle_s19a", p)
m = importlib.util.module_from_spec(spec)
sys.modules["oracle_s19a"] = m
spec.loader.exec_module(m)
E = m.TorusActivityError
def outcome(f):
    try:
        f()
        return "ACCEPTED"
    except E as e:
        return "TYPED:" + e.code
    except BaseException as e:
        return "RAW:" + type(e).__name__
class IntSub(int):
    pass
class ListSub(list):
    pass
class DictSub(dict):
    pass
class StrSub(str):
    pass
class LyingSeq(list):
    def __len__(self):
        return 0
    def __iter__(self):
        return iter([1, 2, 3])
class LyingMap(dict):
    def items(self):
        return [("a", 1)]
    def __iter__(self):
        return iter(["a"])
deep = []
cur = deep
for _ in range(1500):
    nxt = []
    cur.append(nxt)
    cur = nxt
cyc = []
cyc.append(cyc)
V = {}
V["V01_nonascii_digest"] = [outcome(lambda: m.constant_time_hex64_equal("é" * 64, "a" * 64))]
V["V02_lone_surrogate_digest"] = [outcome(lambda: m.constant_time_hex64_equal(chr(0xD800) * 64, "a" * 64))]
V["V03_inmemory_10pow5000"] = [outcome(lambda: m.require_int(10 ** 5000)), outcome(lambda: m.validate_json_value({"a": 10 ** 5000})), outcome(lambda: m.canonical_json_bytes({"a": 10 ** 5000}))]
V["V04_json_5000_digit_token"] = [outcome(lambda: m.parse_strict_json('{"a":' + "1" * 5000 + "}"))]
V["V05_deep_1500_and_cycle"] = [outcome(lambda: m.validate_json_value(deep)), outcome(lambda: m.validate_json_value(cyc))]
V["V06_json_100_deep_text"] = [outcome(lambda: m.parse_strict_json('{"a":' * 100 + "1" + "}" * 100)), outcome(lambda: m.parse_strict_json("[" * 100 + "]" * 100))]
V["V07_bool_as_int_and_int_as_bool"] = [outcome(lambda: m.require_int(True)), outcome(lambda: m.require_bool(1))]
V["V08_int_subclass"] = [outcome(lambda: m.require_int(IntSub(5))), outcome(lambda: m.validate_json_value([IntSub(5)]))]
V["V09_list_subclass_lying_seq"] = [outcome(lambda: m.require_seq(ListSub([1]))), outcome(lambda: m.require_seq(LyingSeq([1]))), outcome(lambda: m.validate_json_value(LyingSeq([1])))]
V["V10_dict_subclass_lying_mapping"] = [outcome(lambda: m.require_mapping(DictSub(a=1))), outcome(lambda: m.require_mapping(LyingMap(a=1))), outcome(lambda: m.validate_json_value(LyingMap(a=1))), outcome(lambda: m.validate_json_value({1: "x", "a": 2}))]
V["V11_duplicate_keys"] = [outcome(lambda: m.parse_strict_json('{"a":1,"a":2}')), outcome(lambda: m.parse_strict_json('{"x":{"a":1,"a":2}}'))]
V["V12_float_nan_infinity"] = [outcome(lambda: m.parse_strict_json('{"a":1.5}')), outcome(lambda: m.parse_strict_json('{"a":NaN}')), outcome(lambda: m.parse_strict_json('{"a":Infinity}')), outcome(lambda: m.parse_strict_json('{"a":-Infinity}')), outcome(lambda: m.validate_json_value({"a": 1.5}))]
extra = {}
extra["X1_str_subclass"] = outcome(lambda: m.parse_strict_json(StrSub('{"a":1}')))
extra["X2_surrogate_text"] = outcome(lambda: m.parse_strict_json('{"a":"' + chr(0xD800) + '"}'))
extra["X3_3MB_text"] = outcome(lambda: m.parse_strict_json('{"a":"' + "x" * 3_000_000 + '"}'))
extra["X4_620_digits_ok"] = outcome(lambda: m.parse_strict_json('{"a":' + "1" * 620 + "}"))
extra["X5_621_digits"] = outcome(lambda: m.parse_strict_json('{"a":' + "1" * 621 + "}"))
extra["X6_depth_64_vs_65_text"] = [outcome(lambda: m.parse_strict_json("[" * 64 + "]" * 64, max_depth=64)), outcome(lambda: m.parse_strict_json("[" * 66 + "]" * 66, max_depth=64))]
controls = {"C0_valid_bool_and_int_in_json_accepted": outcome(lambda: m.validate_json_value({"a": True, "b": 1})),
            "C1_valid_digest_equal": m.constant_time_hex64_equal("a" * 64, "a" * 64),
            "C2_valid_json": m.parse_strict_json('{"a":1}') == {"a": 1},
            "C3_require_int_ok": m.require_int(5) == 5}
blocked = {}
for k, v in V.items():
    blocked[k] = all(x.startswith("TYPED:") for x in v)
out = {"vectors": V, "blocked_all_probes_typed": blocked, "vectors_blocked": sum(1 for x in blocked.values() if x),
       "vectors_total": len(V), "extra": extra, "controls": controls}
print(json.dumps(out, sort_keys=True, indent=1))
