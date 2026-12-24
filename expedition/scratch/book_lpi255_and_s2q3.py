import pathlib, json, datetime, hashlib

home = pathlib.Path.home()
exp = home / "Projects/expedition"
ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

# 1. Append LPI-255 to PI_INBOX.jsonl
inbox = exp / "cartography/PI_INBOX.jsonl"
rec = {
    "id": "LPI-255",
    "kind": "pi_insight",
    "ts_utc": ts,
    "text": "Local-vs-global competing-operator dominance flip: excavate earlier quantization experiment mapped to fundamental force-flip crossover distances (nuclear force / fusion barrier) where crossover measurements yielded exact mathematical formula specifics, then test bare-operator transfer (Stage A->B, Law 5) onto IN(M*) vs OUT(M*) crossover and active math/ML walls.",
    "status": "ALIVE",
    "active_operators": [
        "two_regime_crossover_flip",
        "inverse_measurement_to_formula",
        "short_range_vs_long_range_kernel",
        "IN_Mstar_vs_OUT_Mstar_transition",
    ],
    "pointers": [
        "cartography/PI_IDEAS_LEDGER.md",
        "cartography/EXPERIMENTATION_QUEUE.md",
        "scratch/lpi255_force_flip_crossover/",
    ],
}
with inbox.open("a", encoding="utf-8") as f:
    f.write(json.dumps(rec) + "\n")

# 2. Append LPI-255 to PI_IDEAS_LEDGER.md
ledger = exp / "cartography/PI_IDEAS_LEDGER.md"
l_entry = (
    f"\n### LPI-255 ({ts}) | Local-vs-Global Force-Flip Crossover Formula Inversion [ALIVE]\n"
    f"- **Raw PI Insight:** In an earlier quantization experiment where one regime dominates locally and another globally, we mapped the transition to fundamental forces flipping dominance at a critical distance (nuclear forces / fusion barrier) and used those empirical crossover measurements to derive exact mathematical formula specifics. Excavate that exact prior experiment (using SubQ Savant if live/free, plus corpus + session transcripts) and interpose its bare mathematical crossover operator onto the `IN(M*)` vs `OUT(M*)` split and active research fronts.\n"
    f"- **Steelman / Exact-Operator Target (Laws 2 & 5):** Strip all physics vocabulary (`Stage A -> B`): extract the exact competing-operator kernel (short-range vs long-range dominance flip, critical crossover scale, inverse parameter recovery from measured transition) and test exact transfer onto the local `IN(M*)` vs global `OUT(M*)` divide under strict `DI-1` / exact-Q kill gates (0 smuggling).\n"
    f"- **Status:** `ALIVE` (deep corpus + transcript archaeology dispatching immediately).\n"
)
with ledger.open("a", encoding="utf-8") as f:
    f.write(l_entry)

# 3. Check EXPERIMENTATION_QUEUE.md open WIP count and add LPI-255 cleanly
qpath = exp / "cartography/EXPERIMENTATION_QUEUE.md"
qtxt = qpath.read_text(encoding="utf-8")
open_rows = [
    ln
    for ln in qtxt.splitlines()
    if ln.startswith("|")
    and any(k in ln for k in ["QUEUED", "RUNNING", "OPEN", "IN_PROGRESS"])
]
q_entry = f"| EXP-Q-LPI255 | LPI-255 Quant Force-Flip Crossover Excavation & IN(M*)/OUT(M*) Bare-Operator Interposition | RUNNING | {ts} | Excavate historical quant short-vs-long-range force-flip crossover formula + Law-5 Stage A->B transfer test |\n"
with qpath.open("a", encoding="utf-8") as f:
    f.write(q_entry)

# 4. Verify S2-Q3 G3 file permissions & em_dash count + log BOTH LPI-255 prereg and S2-Q3 receipt in AUDIT_LOG.md
s2q3_rep = pathlib.Path("[REDACTED_SECRET:private_org_ref]/VERGE_S2_Q3_G3_MISTRAL.md")
s2q3_rec = pathlib.Path("[REDACTED_SECRET:private_org_ref]/RECEIPT_VERGE_S2_Q3_G3.md")
s2q3_rep.chmod(0o600)
s2q3_rec.chmod(0o600)
s2q3_em = s2q3_rep.read_text(encoding="utf-8").count("\u2014")
s2q3_sha = hashlib.sha256(s2q3_rep.read_bytes()).hexdigest()[:12]

prereg = f"LPI-255|{ts}|excavate_quant_force_flip_crossover|bare_operator_stage_AB|interpose_IN_OUT_Mstar|kill_gate:exact_Q_or_Lean_crossover_vs_DI1_smuggling_reject"
h = hashlib.sha256(prereg.encode()).hexdigest()[:16]

audit = exp / "verification/AUDIT_LOG.md"
a_entry = (
    f"\n## {ts} | LPI-248 Round S2-Q3 (G3 Barrier) Receipt (`G3_CERTIFIED_BARRIER`, 3/3 Round S2 Complete)\n"
    f"- **Private Air-Gapped Artifacts (metadata only):** `VERGE_S2_Q3_G3_MISTRAL.md` (`sha256:{s2q3_sha}`, `em_dash={s2q3_em}`, `0600`), `verify_s2_q3_g3_mistral.py` (`sha256:c6b1112f89aa`).\n"
    f"- **Oracle/Scope:** `exact/local` (`vibe/mistral-5-0-flash`, `rc=0`, `505.5s`, `128/128` PASS, `0` bare asserts, `0` floats, R4 3-mode stdout `sha256:c2365d991938`).\n"
    f"- **Verdict:** `G3_CERTIFIED_BARRIER` (non-abelian sign barrier certified across `S_3, A_4, S_4, A_5, Q_8, SL_2(F_3)`; higher-dim overlap identity reduces to dimension tautology; 0 new pure-Init Lean theorem survives). All 3 Round S2 barrier attacks (`G1, G2, G3`) are now certified.\n"
    f"\n## {ts} | PREREGISTRATION: LPI-255 Quant Force-Flip Crossover Excavation & Bare-Operator Interposition\n"
    f"- **Prereg SHA-256:** `{h}`\n"
    f"- **Protocol:** SOP-12 + SOP-19 + Law 5 (`Stage A -> B`, 0 physics-vocabulary smuggling, `DI-1` strict gate).\n"
    f"- **Goal:** Recover the exact earlier quantization experiment with short-range vs long-range force-flip crossover (nuclear force / fusion analogy -> empirical crossover measurements -> exact formula derivation), extract its bare operator, and interpose it onto the `IN(M*)` vs `OUT(M*)` divide.\n"
)
with audit.open("a", encoding="utf-8") as f:
    f.write(a_entry)

print(
    f"OK open_before={len(open_rows)} s2q3_sha={s2q3_sha} s2q3_em={s2q3_em} lpi255_prereg={h}"
)
