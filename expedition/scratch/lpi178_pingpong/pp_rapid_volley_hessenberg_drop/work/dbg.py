import sys
sys.path.insert(0,".")
import test_v2_claims as T
H=[[9,1,5],[0,9,2],[0,0,1]]
print(T.lambda_lt_witness(H,4))
H2=[[1,0,0],[0,3,0],[0,0,27]]
print(T.lambda_lt_witness(H2,4))
print("det M",T.det_bareiss(T.build_M(2,2)))
print("canonical",T.hnf_canonical(T.build_M(2,2)))
