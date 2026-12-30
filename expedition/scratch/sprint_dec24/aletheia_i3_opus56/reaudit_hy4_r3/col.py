p = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/reaudit_hy4_r3/r3_probes/R3_ElabAddDeclVacuous/Adv/A.lean"
line = open(p).read().splitlines()[6]
for i, c in enumerate(line, 1):
    if 85 <= i <= 105:
        print(i, repr(c))
