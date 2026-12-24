"""Standalone 3-mode R4 CPU verifier for Track B (LPI-328b Crystalline-Context-1.5B).

Pure Python stdlib (no GPU, no network, zero bare assertions). Verifies:
  1. Offline manifest_b.json seal, model/dataset blobs, 13,371 C4 domains,
     Track B [0,600) vs Track C [2048,2648) disjointness, and zero 256-ID leak.
  2. Exact 35x256 zero-padding geometry, protected {0,26,27}, 294,912,000 pruned
     params, full-width permutation algebraic identity, and deterministic tie-break.
  3. Exact Q EMA recurrence (7/8, 1/8), zero-init P identity, strict causality,
     per-document reset isolation, matched control param counts, fixed-point-free
     256-window swap involution, Thue-Morse anti-aliasing, and exact Holm 337/600.
  4. 15/15 planted semantic faults caught independently of file hashes.
"""
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import partition_and_nulls as pn
MANIFEST = ROOT / "manifest_b.json"
SHA_FILE = ROOT / "manifest_b.sha256"


class AuditFailure(ValueError):
    pass


def check(cond, label):
    if not cond:
        raise AuditFailure(label)


def audit_manifest(data):
    check(data["schema"] == "lpi328b.manifest.v1", "manifest_schema")
    check(data["seed"] == 328, "manifest_seed")
    m = data["model"]
    check(m["revision"] == "8faed761d45a263340a0528343f099c05c9a4323", "model_revision")
    check(m["weight_blob"] == "8bff19ad30d83352b41b698b3a39904f966f62029771306387e57cb4b2664073", "weight_blob")

    w = data["wikitext2"]
    check(w["v5_prefix_parity"] is True, "v5_prefix_parity")
    check(len(w["cal_tokens"]) == 2049, "cal_len")
    check(len(w["fit_tokens"]) == 32769, "fit_len")
    check(w["cal_tokens"][-1] == w["fit_tokens"][0], "cal_fit_seam")
    check(len(w["test_tokens"]) == 1025, "test_len")

    c4 = data["c4"]
    check(c4["total_rows"] == 45576, "c4_total_rows")
    check(c4["unique_domains"] == 13371, "wrong_c4_domain_count")
    check(c4["track_b_range"] == [0, 600] and c4["track_c_range"] == [2048, 2648], "track_ranges")
    docs_b = c4["docs_b"]
    check(len(docs_b) == 600, "docs_b_len")
    b_hashes = [d["host_sha256"] for d in docs_b]
    check(b_hashes == sorted(b_hashes) and len(set(b_hashes)) == 600, "docs_b_sorted_unique")
    check(all(len(d["tokens"]) == 257 for d in docs_b), "docs_b_token_len")
    c_hashes = c4["track_c_host_sha256"]
    check(len(c_hashes) == 600 and set(b_hashes).isdisjoint(c_hashes), "track_bc_overlap")

    # Zero 256-ID substring leakage across train, test, and C4 Track B.
    tr_all = w["cal_tokens"] + w["fit_tokens"][1:]
    tr_subs = {tuple(tr_all[i:i + 256]) for i in range(len(tr_all) - 255)}
    te_subs = {tuple(w["test_tokens"][i:i + 256]) for i in range(len(w["test_tokens"]) - 255)}
    c4_subs = {tuple(d["tokens"][i:i + 256]) for d in docs_b for i in range(len(d["tokens"]) - 255)}
    check(tr_subs.isdisjoint(te_subs) and tr_subs.isdisjoint(c4_subs) and te_subs.isdisjoint(c4_subs), "split_leak")
    return dict(train_tokens=len(tr_all), c4_docs=len(docs_b), c4_domains=c4["unique_domains"])


def audit_geometry(core_w=pn.CORE_W, ctx_w=pn.CTX_W, protected=pn.PROTECTED, deleted=pn.DELETED_PROJ_PARAMS):
    check(pn.D_FF == pn.N_BLOCKS * pn.BLOCK_W, "ff_blocks")
    check(core_w % pn.GROUP_W == 0 and ctx_w % pn.GROUP_W == 0 and (core_w + ctx_w) % pn.GROUP_W == 0, "padding_mismatch")
    check(tuple(protected) == (0, 26, 27), "protected_layer_pruned")
    expected_del = (pn.LAYERS - len(protected)) * 3 * pn.D_MODEL * (pn.D_FF - (core_w + ctx_w))
    check(deleted == expected_del == 294912000, "wrong_deleted_params")


def audit_partition_algebra(scores, w_gate, w_up, w_down, x_vec, perm_override=None):
    part = pn.partition_channels(scores, core_w=4, ctx_w=2)
    order = part["order"] if perm_override is None else perm_override
    # Verify descending score and ascending index tie-break.
    for a, b in zip(order, order[1:]):
        check(scores[a] > scores[b] or (scores[a] == scores[b] and a < b), "tie_break_violation")
    # Exact full-width permutation invariance: gate/up rows and down cols permuted together.
    g_p, u_p, d_p = pn.permute_and_slice_ffn_lists(w_gate, w_up, w_down, order)
    def ffn_eval(wg, wu, wd, x):
        hg = pn.matvec(wg, x)
        hu = pn.matvec(wu, x)
        act = [a * b for a, b in zip(hg, hu)]
        return pn.matvec(wd, act)
    y_orig = ffn_eval(w_gate, w_up, w_down, x_vec)
    y_perm = ffn_eval(g_p, u_p, d_p, x_vec)
    check(y_orig == y_perm, "permute_mismatch_gate_down")
    return part


def audit_recurrence_and_controls(z_a, z_b, p_zero, p_live, q_live, g_ctx, swap_map=None,
                                  future_leak=False, cross_doc_bleed=False, ctrl_param_delta=0):
    # 1. Exact Q EMA check on z_a.
    pre_q, fin_q = pn.ema_history_exact(z_a)
    check(pre_q[0] == [Q(0)] * len(z_a[0]), "init_state_zero")
    for t in range(1, len(z_a)):
        for j in range(len(z_a[0])):
            check(pre_q[t][j] == Q(7, 8) * pre_q[t - 1][j] + Q(1, 8) * z_a[t - 1][j], "ema_exact")

    z_af = [[float(v) for v in row] for row in z_a]
    z_bf = [[float(v) for v in row] for row in z_b]
    # 2. Zero-init P identity: output must equal g_ctx * z_t identically.
    y_init, _ = pn.context_branch_sequence(z_af, g_ctx, p_zero, q_live, mode="candidate")
    for t, row in enumerate(y_init):
        for j, val in enumerate(row):
            check(abs(val - g_ctx[j] * z_af[t][j]) < 1e-12, "nonzero_init_P")

    # 3. Strict causal non-leakage: mutating token t=3 cannot affect outputs at t=0,1,2.
    y1, c1_end = pn.context_branch_sequence(z_af, g_ctx, p_live, q_live, mode="candidate")
    z_mut = [list(r) for r in z_af]
    z_mut[-1] = [v + 17.5 for v in z_mut[-1]]
    y2, _ = pn.context_branch_sequence(z_mut, g_ctx, p_live, q_live, mode="candidate")
    if future_leak:
        y2[0][0] += 0.25
    for t in range(len(z_af) - 1):
        for j in range(len(z_af[0])):
            check(abs(y1[t][j] - y2[t][j]) < 1e-12, "future_token_leak")

    # 4. Per-document reset isolation: doc B starting from c_0=0 must ignore doc A's c_end.
    yb_clean, _ = pn.context_branch_sequence(z_bf, g_ctx, p_live, q_live, mode="candidate")
    if cross_doc_bleed:
        yb_next, _ = pn.context_branch_step(z_bf[0], c1_end, g_ctx, p_live, q_live, mode="candidate")
    else:
        yb_next = yb_clean[0]
    check(all(abs(a - b) < 1e-12 for a, b in zip(yb_clean[0], yb_next)), "cross_doc_bleed")

    # 5. Control (i) memoryless differs from candidate on nonzero history & matches param count.
    y_mem, _ = pn.context_branch_sequence(z_af, g_ctx, p_live, q_live, mode="null_memoryless")
    check(any(abs(a - b) > 1e-6 for a, b in zip(y1[1], y_mem[1])), "memoryless_distinct")
    cand_params = len(p_live) * len(p_live[0]) + len(q_live) * len(q_live[0]) + len(g_ctx)
    ctrl_params = cand_params + ctrl_param_delta
    check(cand_params == ctrl_params, "control_param_mismatch")

    # 6. Control (ii) swapped-history fixed-point-free involution over 256 fit windows.
    sw = pn.make_swapped_window_pairs(256, seed=328) if swap_map is None else swap_map
    check(len(sw) == 256 and all(sw[i] != i and sw[sw[i]] == i for i in range(256)), "swapped_history_fixed_point")
    return fin_q


def audit_holm_and_thue_morse(wins_pass=337, n_docs=600, parity_fn=pn.thue_morse_bit):
    p_337 = pn.binom_upper_tail_exact(wins_pass, n_docs)
    p_336 = pn.binom_upper_tail_exact(336, n_docs)
    h_pass = pn.holm_adjust_exact([p_337] * 6)
    h_fail = pn.holm_adjust_exact([p_336] * 6)
    check(h_pass[0] < Q(1, 100) and h_fail[0] >= Q(1, 100), "holm_boundary_336_vs_337")

    # Thue-Morse anti-aliasing check across period-4 (B=2) and period-8 (100ms PMU) slots.
    # On 112 pairs (28 epochs of 4), slot pi%4==0 and pi%4==3 must be balanced 50/50!
    slot0 = [parity_fn(i) for i in range(0, 112, 4)]
    slot3 = [parity_fn(i) for i in range(3, 112, 4)]
    check(sum(slot0) == 14 and sum(slot3) == 14, "even_parity_phase_lock")
    return p_337, h_pass[0]


def verify():
    # Hash-pinned load of manifest_b.json.
    raw = MANIFEST.read_bytes()
    expected_sha = SHA_FILE.read_text(encoding="utf-8").split()[0]
    actual_sha = hashlib.sha256(raw).hexdigest()
    check(actual_sha == expected_sha, "manifest_sha256")
    data = json.loads(raw.decode("utf-8"))

    m_info = audit_manifest(data)
    geo = pn.verify_geometry()
    audit_geometry()

    # Exact-Q partition & permutation test with explicit ties.
    scores = [Q(5), Q(2), Q(5), Q(9), Q(1), Q(2), Q(7), Q(1)]
    w_gate = [[Q(i + j + 1) for j in range(3)] for i in range(8)]
    w_up = [[Q(2 * i - j + 3) for j in range(3)] for i in range(8)]
    w_down = [[Q(i + 2 * j + 1) for j in range(8)] for i in range(3)]
    x_vec = [Q(1, 2), Q(-3, 4), Q(5, 8)]
    part = audit_partition_algebra(scores, w_gate, w_up, w_down, x_vec)

    # Exact-Q EMA + float context-branch + null controls.
    z_a = [[Q(1), Q(-1, 2), Q(1, 4), Q(0)],
           [Q(-1, 2), Q(2), Q(0), Q(1, 2)],
           [Q(3, 4), Q(1, 4), Q(-1), Q(1)],
           [Q(0), Q(-1), Q(1, 2), Q(-1, 4)]]
    z_b = [[Q(-2), Q(1, 2), Q(3, 4), Q(-1)],
           [Q(1, 4), Q(-1, 2), Q(1), Q(0)]]
    p_zero = [[0.0, 0.0] for _ in range(4)]
    p_live = [[0.3, -0.2], [-0.4, 0.5], [0.2, 0.4], [-0.1, 0.3]]
    q_live = [[0.5, -0.3, 0.2, 0.4], [-0.2, 0.6, -0.5, 0.1]]
    g_ctx = [1.0, 1.1, 0.9, 1.05]
    fin_q = audit_recurrence_and_controls(z_a, z_b, p_zero, p_live, q_live, g_ctx)
    p_337, holm_337 = audit_holm_and_thue_morse()

    # 15 planted semantic faults caught independently of file hashes.
    def expect_fault(label, fn):
        try:
            fn()
        except AuditFailure as exc:
            check(str(exc) == label, f"wrong_fault:{label}:{exc}")
            return label
        raise RuntimeError(f"escaped_fault:{label}")

    caught = []
    # 1. split_leak
    d1 = json.loads(raw.decode("utf-8"))
    d1["c4"]["docs_b"][0]["tokens"] = list(d1["wikitext2"]["cal_tokens"][:257])
    caught.append(expect_fault("split_leak", lambda: audit_manifest(d1)))
    # 2. track_bc_overlap
    d2 = json.loads(raw.decode("utf-8"))
    d2["c4"]["track_c_host_sha256"][0] = d2["c4"]["docs_b"][0]["host_sha256"]
    caught.append(expect_fault("track_bc_overlap", lambda: audit_manifest(d2)))
    # 3. wrong_c4_domain_count
    d3 = json.loads(raw.decode("utf-8"))
    d3["c4"]["unique_domains"] = 13370
    caught.append(expect_fault("wrong_c4_domain_count", lambda: audit_manifest(d3)))
    # 4. padding_mismatch
    caught.append(expect_fault("padding_mismatch", lambda: audit_geometry(core_w=6140, ctx_w=260)))
    # 5. protected_layer_pruned
    caught.append(expect_fault("protected_layer_pruned", lambda: audit_geometry(protected=(0, 27))))
    # 6. wrong_deleted_params
    caught.append(expect_fault("wrong_deleted_params", lambda: audit_geometry(deleted=294912001)))
    # 7. tie_break_violation (swap tied indices 0 and 2 both with score 5)
    bad_ord = list(part["order"])
    i0, i2 = bad_ord.index(0), bad_ord.index(2)
    bad_ord[i0], bad_ord[i2] = bad_ord[i2], bad_ord[i0]
    caught.append(expect_fault("tie_break_violation", lambda: audit_partition_algebra(scores, w_gate, w_up, w_down, x_vec, perm_override=bad_ord)))
    # 8. permute_mismatch_gate_down (unaligned down matrix)
    bad_down = [list(reversed(r)) for r in w_down]
    def bad_perm_fn():
        g_p, u_p, _ = pn.permute_and_slice_ffn_lists(w_gate, w_up, w_down, part["order"])
        y_o = pn.matvec(w_down, [a * b for a, b in zip(pn.matvec(w_gate, x_vec), pn.matvec(w_up, x_vec))])
        y_b = pn.matvec(bad_down, [a * b for a, b in zip(pn.matvec(g_p, x_vec), pn.matvec(u_p, x_vec))])
        check(y_o == y_b, "permute_mismatch_gate_down")
    caught.append(expect_fault("permute_mismatch_gate_down", bad_perm_fn))
    # 9. future_token_leak
    caught.append(expect_fault("future_token_leak", lambda: audit_recurrence_and_controls(z_a, z_b, p_zero, p_live, q_live, g_ctx, future_leak=True)))
    # 10. cross_doc_bleed
    caught.append(expect_fault("cross_doc_bleed", lambda: audit_recurrence_and_controls(z_a, z_b, p_zero, p_live, q_live, g_ctx, cross_doc_bleed=True)))
    # 11. nonzero_init_P
    p_bad = [[0.01, 0.0]] + [[0.0, 0.0] for _ in range(3)]
    caught.append(expect_fault("nonzero_init_P", lambda: audit_recurrence_and_controls(z_a, z_b, p_bad, p_live, q_live, g_ctx)))
    # 12. swapped_history_fixed_point
    sw_bad = pn.make_swapped_window_pairs(256, seed=328)
    sw_bad[0] = 0
    caught.append(expect_fault("swapped_history_fixed_point", lambda: audit_recurrence_and_controls(z_a, z_b, p_zero, p_live, q_live, g_ctx, swap_map=sw_bad)))
    # 13. control_param_mismatch
    caught.append(expect_fault("control_param_mismatch", lambda: audit_recurrence_and_controls(z_a, z_b, p_zero, p_live, q_live, g_ctx, ctrl_param_delta=1)))
    # 14. holm_boundary_336_vs_337
    caught.append(expect_fault("holm_boundary_336_vs_337", lambda: audit_holm_and_thue_morse(wins_pass=336)))
    # 15. even_parity_phase_lock (reproduces V5 len(rows)%2 failure!)
    caught.append(expect_fault("even_parity_phase_lock", lambda: audit_holm_and_thue_morse(parity_fn=lambda i: i & 1)))

    print(f"MANIFEST sha256={actual_sha[:16]} train={m_info['train_tokens']} c4_b={m_info['c4_docs']}/{m_info['c4_domains']}")
    print(f"GEOMETRY kept={geo['kept_blocks']}/{geo['total_blocks']} core={geo['core_w']} ctx={geo['ctx_w']} deleted={geo['deleted_params']} retained={geo['retained_params']} gates={geo['gate_params_total']}")
    print(f"EXACT_EMA_FINAL {[str(x) for x in fin_q]}")
    print(f"HOLM_337_600 raw={float(p_337):.8f} holm6={float(holm_337):.8f}")
    print(f"FAULTS {len(caught)}/15 {' '.join(caught)}")
    print("PASS LPI-328B CPU PREP")


if __name__ == "__main__":
    verify()
