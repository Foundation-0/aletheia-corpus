from pathlib import Path
src=Path('../local9_brouwer_records/deliverable')
dest=Path('deliverable')
s=(src/'lean/Records.lean').read_text().split('-- Computed tables follow.')[0]
s=s.replace('Nat.beq xs.length 7','Nat.beq xs.length 8').replace('weight (C i) = 7','weight (C i) = 8').replace('8 ≤ hamming','10 ≤ hamming').replace('hamming (C i) (C j) = 8','hamming (C i) (C j) = 10').replace('(word n (rows b.val)) = 8','(word n (rows b.val)) = 10').replace(' (C j) ≤ 7',' (C j) ≤ 9').replace('Nat.lt_succ_self 13','Nat.lt_succ_self 15').replace('Nat.not_lt_zero 7','Nat.not_lt_zero 9')
s=s.replace('#print axioms selection','''/-- A(n,d,w) is at least m if there is an injective family of m
    binary words of length n, weight w and pairwise distance at least d. -/
def LowerBound (n d w m : Nat) : Prop :=
  ∃ C : Fin m → Word n, (∀ i j, C i = C j → i = j) ∧
    (∀ i, weight (C i) = w) ∧ (∀ i j, i ≠ j → d ≤ hamming (C i) (C j))

theorem lower {n m : Nat} {C : Fin m → Word n} (h : Witness n m C) :
    LowerBound n 10 8 m := ⟨C, h.2.2.1, h.1, h.2.1⟩

#print axioms lower
#print axioms selection''')
(dest/'lean/Records.lean').write_text(s)
s=(src/'scripts/seal.py').read_text().replace('parents[1]','parent')
s=s[:s.index('PUBLIC =')]+'''PUBLIC = {57: 2905, 60: 3146}'''+s[s.index('\n',s.index('PUBLIC =')):]
s=s.replace('s.count("1") != 7','s.count("1") != 8').replace('.bit_count() == 8','.bit_count() == 10')
s=s.replace('A{n}_8_7','A{n}_10_8').replace('∧ Witness {n} {m} N{n}.code','∧ LowerBound {n} 10 8 {m}').replace('⟨by decide, N{n}.certified⟩','⟨by decide, lower N{n}.certified⟩').replace('#print axioms A{n}', '#print axioms N{n}.certified\\n#print axioms A{n}')
s=s.replace('if m <= old:', 'if m != {57: 2916, 60: 3149}[n] or m <= old:')
(dest/'seal.py').write_text(s)
