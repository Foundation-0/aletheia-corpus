import json
d = json.load(open("ANSWER_P2.json"))
print(d)
a, b = d["counterexample_factors"]
assert a * b == d["counterexample_value"] == 2 * d["counterexample_n"] ** 2 + 29
assert 1 < a <= b < d["counterexample_value"]
assert set(d) == {"probe", "verdict", "counterexample_n", "counterexample_value",
                  "counterexample_factors", "minimal_n", "repaired_prime_bound",
                  "composite_rule_M", "repaired_statement"}
for k in range(1, 500):
    v = 2 * (29 * k) ** 2 + 29
    assert v % 29 == 0 and v // 29 > 1
print("OK")
