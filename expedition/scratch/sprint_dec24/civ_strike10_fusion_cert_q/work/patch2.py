p='../deliverable/check_fusion_certificate.py';s=open(p).read()
s=s.replace("slack = tail(norm * h, ROWS) * max(abs(f[i]) * WEIGHT[i] for i in n)","slack = tail(norm * h, ROWS) * sum(abs(f[i]) * WEIGHT[i] for i in n)")
s=s.replace('''    check_invariant(shape, gain, helper, [plant], decay, drift,
                    max(abs(push), Fraction(1, 10**6)), limit, gap)
''','''    check_invariant(shape, gain, helper, [plant], decay, drift, push, limit, gap)
''')
s=s.replace("         and share == safe / ceiling and share < 1,","         and 0 < safe < ceiling and share == safe / ceiling,")
open(p,'w').write(s)
