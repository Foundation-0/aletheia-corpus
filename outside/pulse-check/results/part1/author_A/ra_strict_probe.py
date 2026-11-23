"""Author A: probes for the six gaps the S19a report names in strict_io.py (unmodified copy).
Usage: python3 -I -B ra_strict_probe.py <corpus_copy_root> <scratch_dir>. No bare assert."""
import hmac
import json
import os
import sys

ROOT, SCR = sys.argv[1], sys.argv[2]
sys.path.insert(0, os.path.join(ROOT, "expedition/publish/aletheia-v2"))
from aletheia import strict_io as m  # noqa: E402

out = {}


def outcome(fn):
    try:
        r = fn()
        return {"accepted": True, "type": type(r).__name__}
    except m.AletheiaError as e:
        return {"accepted": False, "aletheia_error": e.code}
    except BaseException as e:  # record raw exceptions too
        return {"accepted": False, "raw_exception": type(e).__name__}


class S(str):
    pass


# gap 1: line 53
out["G1_str_subclass_accepted"] = outcome(lambda: m.parse_strict_json_text(S('{"a": 1}')))
out["G1_lone_surrogate_char_in_text"] = outcome(lambda: m.parse_strict_json_text('{"a": "' + chr(0xD800) + '"}'))
out["G1_json_escaped_lone_surrogate"] = outcome(lambda: m.parse_strict_json_text('{"a": "\\ud800"}'))
big = '{"a": "' + "x" * 6_000_000 + '"}'
out["G1_6MB_text_no_byte_cap"] = outcome(lambda: m.parse_strict_json_text(big))
# gap 2: lines 70-78
out["G2_4000_digit_int_token"] = outcome(lambda: m.parse_strict_json_text('{"a": ' + "9" * 4000 + "}"))
out["G2_5000_digit_int_token"] = outcome(lambda: m.parse_strict_json_text('{"a": ' + "9" * 5000 + "}"))
v = m.parse_strict_json_text('{"a": ' + "9" * 4000 + "}")["a"]
out["G2_in_memory_5000_digit_int_json_dumps"] = outcome(lambda: json.dumps({"a": 10 ** 5000}))
out["G2_parsed_4000_digit_value_dumps"] = outcome(lambda: json.dumps({"a": v}))
# gap 3: lines 78-86
out["G3_deep_100_accepted"] = outcome(lambda: m.parse_strict_json_text('{"a": ' + "[" * 100 + "]" * 100 + "}"))
out["G3_deep_100000"] = outcome(lambda: m.parse_strict_json_text('{"a": ' + "[" * 100000 + "]" * 100000 + "}"))
r = m.parse_strict_json_text('{"a": true, "b": 1}')
out["G3_bool_value_kept_as_bool"] = {"a_is_bool": type(r["a"]).__name__, "b_type": type(r["b"]).__name__}
out["G3_no_validate_function"] = {"has_validate_json_value": hasattr(m, "validate_json_value")}
# gap 4: lines 110-112
os.makedirs(SCR, exist_ok=True)
p1 = os.path.join(SCR, "bare_cr.json")
open(p1, "wb").write(b'{"a": 1}\r')
out["G4_bare_cr_file"] = outcome(lambda: m.load_strict_json_file(__import__("pathlib").Path(p1)))
p2 = os.path.join(SCR, "real.json")
open(p2, "wb").write(b'{"a": 1}\n')
lk = os.path.join(SCR, "link.json")
if os.path.lexists(lk):
    os.unlink(lk)
os.symlink(p2, lk)
out["G4_symlink_file"] = outcome(lambda: m.load_strict_json_file(__import__("pathlib").Path(lk)))
dl = os.path.join(SCR, "linkdir")
if os.path.lexists(dl):
    os.unlink(dl)
os.symlink(SCR, dl)
out["G4_symlink_ancestor"] = outcome(lambda: m.load_strict_json_file(__import__("pathlib").Path(os.path.join(dl, "real.json"))))
p3 = os.path.join(SCR, "big.json")
open(p3, "wb").write(b'{"a": "' + b"x" * 6_000_000 + b'"}\n')
out["G4_6MB_file_read_before_cap"] = outcome(lambda: m.load_strict_json_file(__import__("pathlib").Path(p3)))
# gap 5: missing helper
out["G5_has_hex64_helpers"] = {"require_hex64_ascii": hasattr(m, "require_hex64_ascii"),
                                "constant_time_hex64_equal": hasattr(m, "constant_time_hex64_equal")}
out["G5_naive_compare_digest_non_ascii"] = outcome(lambda: hmac.compare_digest("é" * 64, "a" * 64))
out["G5_naive_compare_digest_surrogate"] = outcome(lambda: hmac.compare_digest(chr(0xD800) * 64, "a" * 64))
# gap 6: canonical check
p4 = os.path.join(SCR, "noncanonical.json")
open(p4, "wb").write(b'{ "b" : 2,\n  "a" : 1 }\n')
out["G6_noncanonical_file_accepted"] = outcome(lambda: m.load_strict_json_file(__import__("pathlib").Path(p4)))
out["G6_has_check_certificate_file"] = {"check_certificate_file": hasattr(m, "check_certificate_file"),
                                         "canonical_json_bytes": hasattr(m, "canonical_json_bytes")}
sys.stdout.write(json.dumps(out, sort_keys=True, indent=1) + "\n")
