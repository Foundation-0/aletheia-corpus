from pathlib import Path
import subprocess,sys
source=Path("pack/verify_spec_splice_exact.py").read_text()
for a,b in [
("err_schur_r1 == Q(3)", "err_schur_r1 == Q(4)"),
("ratios_half[4] == Q(625, 1)", "ratios_half[4] == Q(624, 1)"),
("rho_spec_credit = Q(37, 36)", "rho_spec_credit = Q(37, 36) + Q(1, 10000000)"),
("rho_spec_credit = Q(37, 36)", "rho_spec_credit = Q(37, 36) - Q(1, 10000000)"),
("bound_eps == Q(1, 2001)", "bound_eps == Q(1, 2000)"),
("if mu_tilde <= 2 * eps", "if mu_tilde <= 0 * eps - 1")]:
    if source.count(a)!=1: raise Exception(a)
    r=subprocess.run([sys.executable,'-I','-O','-B','-'],input=source.replace(a,b),text=True,capture_output=True)
    if not r.returncode or "ValueError: Verification failed" not in r.stderr: raise Exception((a,r.stderr))
    print(r.stderr.splitlines()[-1])
s=source.replace("for R_test in (4, 8, 16):","for R_test in (1, 2, 3, 4, 8, 16):",1).replace("verify_exact_max_ratio(n_sr, e_sr, rho_sr)", "verify_exact_max_ratio(n_sr, e_sr, {1: Q(9,5), 2: Q(5,3)}.get(R_test,rho_sr))")
subprocess.run([sys.executable,'-I','-O','-B','-'],input=s,text=True,stdout=subprocess.DEVNULL,check=True)
print("Verified streak values at R=1,2,3,4,8,16")
