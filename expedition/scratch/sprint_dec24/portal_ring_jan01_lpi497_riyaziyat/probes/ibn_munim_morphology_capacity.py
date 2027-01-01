"""Ibn Mun'im capacity counter × bayt-al-hikma#43 root/wazn bit partition.

Primary operator (Fiqh al-Hisab, Marrakesh, d. 1228): the binomial jadwal
    C(n, k) = C(n-1, k-1) + C(n-1, k)
and the injection count P(28, k) = C(28, k) * k! for Arabic letter-strings
of length k ≤ 10, plus the nonempty subset count 2^m - 1.

Typed collision (not a sentence of the Fiqh): a surface paradigm is a pair
(jadhr, wazn). Conceptual role that is a function of wazn alone has mutual
information 0 with the bare consonantal root. That is the root-coarsening
reversal on the Form I vs Form IV causative pair.
"""

from __future__ import annotations

from math import comb, log2


ALPHABET = 28
LENGTH_CAP = 10  # Ibn Mun'im's stated cap: no Arabic word longer than 10 letters
SILK_COLORS = 10

# Unvocalized rasm, shadda unmarked, matres lectionis unmarked.
# Skeleton id -> forms that collide once vowels, shadda and madd are dropped.
# Pattern consonants (hamza, ta, nun, sin, infix site) stay visible.
RASM_BUCKETS: dict[str, tuple[str, ...]] = {
    "empty": ("I", "II", "III", "IX"),
    "hamza": ("IV",),
    "ta_prefix": ("V", "VI"),
    "nun_prefix": ("VII",),
    "ta_infix": ("VIII",),
    "st_prefix": ("X",),
}

# (form, root consonants, pattern consonants, gemination or madd, role)
FORMS: tuple[tuple[str, int, int, str, str], ...] = (
    ("I", 3, 0, "stem_vowel_3", "base"),
    ("II", 3, 0, "geminate_C2", "intensive"),
    ("III", 3, 0, "madd_after_C1", "associative"),
    ("IV", 3, 1, "none", "causative"),
    ("V", 3, 1, "geminate_C2", "reflexive_of_II"),
    ("VI", 3, 1, "madd_after_C1", "reciprocal"),
    ("VII", 3, 1, "none", "medio_passive"),
    ("VIII", 3, 1, "none", "middle"),
    ("IX", 3, 0, "geminate_C3", "color_defect"),
    ("X", 3, 2, "none", "requestive"),
)

ROLES = {row[0]: row[4] for row in FORMS}


def perm(n: int, k: int) -> int:
    out = 1
    for i in range(k):
        out *= n - i
    return out


def binomial_jadwal(n_max: int) -> list[list[int]]:
    """Ibn Mun'im's table: Pascal recurrence, integer-only."""
    table = [[0] * (n_max + 1) for _ in range(n_max + 1)]
    for n in range(n_max + 1):
        table[n][0] = 1
        for k in range(1, n + 1):
            table[n][k] = table[n - 1][k - 1] + table[n - 1][k]
    return table


def collision_pairs(bucket_sizes: list[int]) -> int:
    return sum(size * (size - 1) // 2 for size in bucket_sizes)


def rasm_conditional_entropy_bits(buckets: dict[str, tuple[str, ...]]) -> float:
    """Uniform form prior. Exact value is 1 for the bucket design above."""
    total = sum(len(v) for v in buckets.values())
    entropy = 0.0
    for forms in buckets.values():
        size = len(forms)
        if size > 1:
            weight = size / total
            entropy += weight * log2(size)
    return entropy


def main() -> None:
    jadwal = binomial_jadwal(ALPHABET)
    for n in range(ALPHABET + 1):
        for k in range(n + 1):
            assert jadwal[n][k] == comb(n, k)

    distinct = {k: perm(ALPHABET, k) for k in range(1, LENGTH_CAP + 1)}
    assert distinct[10] == comb(ALPHABET, 10) * factorial_small(10)
    assert distinct[10] == 47_621_141_568_000

    silk = sum(jadwal[SILK_COLORS][k] for k in range(1, SILK_COLORS + 1))
    assert silk == (1 << SILK_COLORS) - 1 == 1023

    distinct_through_cap = sum(distinct.values())
    with_replacement_through_cap = sum(ALPHABET**k for k in range(1, LENGTH_CAP + 1))

    roots3 = perm(ALPHABET, 3)
    roots4 = perm(ALPHABET, 4)
    assert roots3 == 19_656
    assert roots4 == 491_400
    n_forms = len(FORMS)
    assert n_forms == 10
    assert sum(len(v) for v in RASM_BUCKETS.values()) == n_forms

    # Capacity entropies (uniform, before any semantic realization filter).
    bits_root3 = log2(roots3)
    bits_root4 = log2(roots4)
    bits_form = log2(n_forms)
    bits_stem_vowel = log2(3)

    h_form_given_rasm = rasm_conditional_entropy_bits(RASM_BUCKETS)
    # Bucket sizes 4 and 2: (4/10)*log2(4) + (2/10)*log2(2) = 0.8 + 0.2 = 1.
    assert abs(h_form_given_rasm - 1.0) < 1e-12
    bits_kept_by_rasm = bits_form - 1.0
    bits_kept_by_root = 0.0

    rasm_pairs = collision_pairs([len(v) for v in RASM_BUCKETS.values()])
    root_pairs = collision_pairs([n_forms])
    assert rasm_pairs == 7  # C(4,2) + C(2,2)
    assert root_pairs == 45  # C(10,2)

    # Conditioned Form I vs Form IV: one bit, carried by the hamza, not by C1 C2 C3.
    causative_pair = ("I", "IV")
    assert ROLES["I"] != ROLES["IV"]
    assert "IV" in RASM_BUCKETS["hamza"] and "I" in RASM_BUCKETS["empty"]
    bits_causative_given_pair = 1
    bits_causative_in_root = 0
    bits_causative_in_rasm = 1

    # Form I vs Form II: both sit in the empty rasm bucket. The intensive bit
    # is shadda, killed already by consonant-only rasm, still not in the root.
    assert "I" in RASM_BUCKETS["empty"] and "II" in RASM_BUCKETS["empty"]

    false_merges_root_full = roots3 * root_pairs
    false_merges_rasm_full = roots3 * rasm_pairs
    false_merges_causative = roots3  # one (I, IV) pair per strong triliteral
    false_merges_quad_reflexive = roots4  # QI vs QII, ta- prefix only

    # Form X consonant string (s, t, c1, c2, c3): C(5,3) candidate triples, one is the jadhr.
    form_x_subsets = comb(5, 3)
    assert form_x_subsets == 10

    joint_triliteral = roots3 * n_forms
    joint_with_stem = roots3 * (3 + (n_forms - 1))  # Form I expanded by {a, i, u}

    print("IBN_MUNIM_MORPHOLOGY_CAPACITY")
    print(f"distinct_P28_10={distinct[10]}")
    print(f"distinct_sum_len_1_to_10={distinct_through_cap}")
    print(f"with_replacement_sum_len_1_to_10={with_replacement_through_cap}")
    print(f"silk_nonempty_subsets={silk}")
    print(f"strong_triliteral_roots={roots3}")
    print(f"strong_quadriliteral_roots={roots4}")
    print(f"bits_root3={bits_root3:.6f}")
    print(f"bits_root4={bits_root4:.6f}")
    print(f"bits_form_index={bits_form:.6f}")
    print(f"bits_form_I_stem_vowel={bits_stem_vowel:.6f}")
    print(f"H_form_given_rasm_bits={h_form_given_rasm:.6f}")
    print(f"I_form_rasm_bits={bits_kept_by_rasm:.6f}")
    print(f"I_form_root_bits={bits_kept_by_root:.6f}")
    print(f"rasm_collision_pairs_per_root={rasm_pairs}")
    print(f"root_collision_pairs_per_root={root_pairs}")
    print(f"collision_pair_ratio_root_over_rasm={root_pairs}/{rasm_pairs}")
    print(f"causative_pair={causative_pair}")
    print(f"causative_bits_in_wazn_given_pair={bits_causative_given_pair}")
    print(f"causative_bits_in_rasm_given_pair={bits_causative_in_rasm}")
    print(f"causative_bits_in_bare_root={bits_causative_in_root}")
    print(f"false_merge_pairs_rasm={false_merges_rasm_full}")
    print(f"false_merge_pairs_root={false_merges_root_full}")
    print(f"false_merge_causative_I_IV={false_merges_causative}")
    print(f"false_merge_quadriliteral_QI_QII={false_merges_quad_reflexive}")
    print(f"form_X_candidate_triples={form_x_subsets}")
    print(f"joint_capacity_root_times_10forms={joint_triliteral}")
    print(f"joint_capacity_stem_vowel_expanded={joint_with_stem}")
    print("root_only_bayes_accuracy_on_I_vs_IV=1/2")
    print("wazn_bayes_accuracy_on_I_vs_IV=1")
    print("STATUS=OK")


def factorial_small(n: int) -> int:
    out = 1
    for k in range(2, n + 1):
        out *= k
    return out


if __name__ == "__main__":
    main()
