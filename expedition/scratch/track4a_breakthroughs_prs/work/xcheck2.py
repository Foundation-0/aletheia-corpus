import sys, json
sys.path.insert(0, '.')
import verify_kromemint_n2_seam as V
from fastsnf import snf_invariants
V.smith_normal_form_diag = snf_invariants
rep = {
    "seam1_M001_2T_vs_2I": V.verify_seam1_central_pair_2t_and_2i(),
    "seam2_M043_T2_bedrock_on_2T": V.verify_seam2_universal_prime_emergence_on_2t(),
    "seam3_ZPhi_prime_splitting_031_M037_V120": V.verify_seam3_zphi_prime_splitting(),
}
print(json.dumps(rep, indent=2, sort_keys=True))
