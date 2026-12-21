"""Author B: row A43. Fresh probes for the six live gaps in the unmodified strict_io.py (copy in our work folder).
Run: python3 -I -B probe_A43_B.py <corpus_copy_dir> <scratch_dir_inside_work>"""
import hmac
import importlib.util
import json
import os
import re
import sys

ROOT, SCR = sys.argv[1], sys.argv[2]
path = os.path.join(ROOT, "expedition", "publish", "aletheia-v2", "aletheia", "strict_io.py")
spec = importlib.util.spec_from_file_location("strict_io_unmodified", path)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
src = open(path, encoding="utf-8").read().split("\n")
out = {"file_lines": len(src)}
def line_of(pat):
    return [i + 1 for i, l in enumerate(src) if re.search(pat, l)]
out["anchor_lines"] = {"isinstance_raw_text_str": line_of(r"isinstance\(raw_text, str\)"),
                       "parse_int_hook_present": line_of(r"parse_int"),
                       "depth_validation_present": line_of(r"max_depth|depth"),
                       "crlf_check": line_of(r'b"\\r\\n" not in raw'),
                       "isinstance_dict": line_of(r"isinstance\(obj, dict\)"),
                       "compare_digest_helper": line_of(r"constant_time|hex64"),
                       "canonical_roundtrip": line_of(r"canonical_raw|canonical_bytes")}
def tryit(f):
    try:
        r = f()
        return {"accepted": True}
    except m.AletheiaError as e:
        return {"accepted": False, "typed_error": e.code}
    except BaseException as e:
        return {"accepted": False, "raw_exception": type(e).__name__}
class S(str):
    pass
G = {}
G["G1a_str_subclass"] = tryit(lambda: m.parse_strict_json_text(S('{"a":1}')))
G["G1b_3MB_text_no_cap"] = tryit(lambda: m.parse_strict_json_text('{"a":"' + "x" * 3_000_000 + '"}'))
G["G1c_lone_surrogate_char"] = tryit(lambda: m.parse_strict_json_text('{"a":"' + chr(0xD800) + '"}'))
G["G2a_700_digit_int"] = tryit(lambda: m.parse_strict_json_text('{"a":' + "1" * 700 + "}"))
G["G2b_5000_digit_int"] = tryit(lambda: m.parse_strict_json_text('{"a":' + "1" * 5000 + "}"))
G["G3a_depth_100"] = tryit(lambda: m.parse_strict_json_text('{"a":' * 100 + "1" + "}" * 100))
G["G3b_depth_5000"] = tryit(lambda: m.parse_strict_json_text("[" * 5000 + "]" * 5000, require_object=False))
os.makedirs(SCR, exist_ok=True)
p1 = os.path.join(SCR, "barecr.json")
open(p1, "wb").write(b'{"a":1}\r')
G["G4a_bare_CR_file"] = tryit(lambda: m.load_strict_json_file(__import__("pathlib").Path(p1)))
real = os.path.join(SCR, "real.json")
open(real, "wb").write(b'{"a":1}\n')
link = os.path.join(SCR, "link.json")
if not os.path.islink(link):
    os.symlink(real, link)
G["G4b_symlink_file"] = tryit(lambda: m.load_strict_json_file(__import__("pathlib").Path(link)))
big = os.path.join(SCR, "big.json")
open(big, "wb").write(b'{"a":"' + b"x" * 3_000_000 + b'"}\n')
G["G4c_3MB_file_read_before_cap"] = tryit(lambda: m.load_strict_json_file(__import__("pathlib").Path(big)))
G["G5a_helper_absent"] = {"has_constant_time_hex64_equal": hasattr(m, "constant_time_hex64_equal"), "has_require_hex64_ascii": hasattr(m, "require_hex64_ascii")}
try:
    hmac.compare_digest("é" * 64, "a" * 64)
    G["G5b_nonascii_compare_digest"] = {"raised": False}
except BaseException as e:
    G["G5b_nonascii_compare_digest"] = {"raised": type(e).__name__}
p6 = os.path.join(SCR, "noncanon.json")
open(p6, "wb").write(b'{ "b" : 2,   "a" : 1 }\n')
G["G6_noncanonical_file_accepted"] = tryit(lambda: m.load_strict_json_file(__import__("pathlib").Path(p6)))
out["probes"] = G
gap = {
    "gap1_isinstance_str_no_cap_no_surrogate_check": G["G1a_str_subclass"]["accepted"] and G["G1b_3MB_text_no_cap"]["accepted"] and G["G1c_lone_surrogate_char"]["accepted"],
    "gap2_no_parse_int_cap": G["G2a_700_digit_int"]["accepted"],
    "gap3_no_depth_validation": G["G3a_depth_100"]["accepted"],
    "gap4_bare_CR_symlink_cap_after_read": G["G4a_bare_CR_file"]["accepted"] and G["G4b_symlink_file"]["accepted"] and G["G4c_3MB_file_read_before_cap"]["accepted"],
    "gap5_no_constant_time_digest_helper": (not G["G5a_helper_absent"]["has_constant_time_hex64_equal"]) and G["G5b_nonascii_compare_digest"].get("raised") == "TypeError",
    "gap6_no_canonical_roundtrip": G["G6_noncanonical_file_accepted"]["accepted"],
}
out["gaps_confirmed"] = gap
out["gaps_confirmed_count"] = sum(1 for v in gap.values() if v)
print(json.dumps(out, sort_keys=True, indent=1))
