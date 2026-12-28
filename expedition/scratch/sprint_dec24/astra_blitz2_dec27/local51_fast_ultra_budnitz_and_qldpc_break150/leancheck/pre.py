from pathlib import Path
f=Path("Pairs.lean")
s=f.read_text()
p=s.index("def action (table")
s=s[:s.index("structure Code where")] + s[p:] + s[s.index("structure Code where"):p]
s=s.replace("0 < c.period ∧ CSS", "0 < c.period ∧ exchanges c.table = true ∧ CSS").replace("decide (0 < c.period) && partition","decide (0 < c.period) && exchanges c.table && partition")
s=s.replace("⟨⟨⟨hp, hc⟩, hx⟩, hz⟩", "⟨⟨⟨⟨hp, he⟩, hc⟩, hx⟩, hz⟩").replace("of_decide_eq_true hp, partition_css","of_decide_eq_true hp, he, partition_css")
f.write_text(s)
