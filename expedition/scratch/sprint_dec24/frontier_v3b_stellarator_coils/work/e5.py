from e4 import *
J=[('HBa_L8','N1_d35_k3',dict(Lmax=8.,kmax=3.,dcs=.355),30),('HBa_L8','N1_d40_k35',dict(Lmax=8.,kmax=3.5,dcs=.405),30),('HB_s1_k5_d0.4','N1b_d40_k35',dict(Lmax=8.,kmax=3.5,dcs=.405),30),
   ('HPb_L8','N2b_d35',dict(Lmax=8.,kmax=3.5,dcs=.355),30),('HPa_L8','N2a_d30',dict(Lmax=8.,kmax=3.5,dcs=.305),30),('HPb_L8','N2b_d30',dict(Lmax=8.,kmax=3.5,dcs=.305),30),
   ('HP_s2_k5_d0.35','N2c_d35',dict(Lmax=8.,kmax=3.5,dcs=.355),30),('HPb_L8','N2b_d35_k5',dict(Lmax=8.5,kmax=5.,dcs=.355),30),
   ('m4_L55','B1_d35',dict(Lmax=5.5,kmax=5.,dcs=.355),30),('m4_L55','B1_d30',dict(Lmax=5.5,kmax=5.,dcs=.305),30),('m4_L6','B1_d35_k35',dict(Lmax=6.,kmax=3.5,dcs=.355),30),('m4_L55','B1_d25',dict(Lmax=5.5,kmax=5.,dcs=.255),30)]
if __name__=='__main__': run(J,6)
