#define main solver_main
#include "lattice_solver.cpp"
#undef main
int main(){ // element + contact finite-difference gradient/Hessian checks
  Es=1;sy=0.002;H=0.01;ef=0.2;kc=0.7;N=5;NE=2;X={0,0,3,1,1.4,0.9,0,0,0,0}; el.resize(2); el[0]={0,1,0,0,1,0.5,0,3,1,true}; el[0].L=hypot(3,1); el[1]=el[0]; ep.assign(30,0.0);epn=ep; for(int i=0;i<15;i++) ep[i]=0.001*((i*7)%5-2);
  V u(15,0.0); double r0[9]={0.1,-0.05,0.2,0.12,0.03,-0.3,0.02,0.03,0}; for(int i=0;i<9;i++)u[i]=r0[i];
  double f[6],k[36],fp[6],fm[6]; double W=element(0,u,f,k,false,nullptr); (void)W; double e1=0,e2=0,h=1e-6; 
  for(int i=0;i<6;i++){ V v=u; v[i]+=h; double Wp=element(0,v,fp,nullptr,false,nullptr); v[i]-=2*h; double Wm=element(0,v,fm,nullptr,false,nullptr); e1=max(e1,fabs((Wp-Wm)/(2*h)-f[i])); for(int j=0;j<6;j++) e2=max(e2,fabs((fp[j]-fm[j])/(2*h)-k[6*j+i])); }
  printf("element grad err %.2e  hess err %.2e (scale f %.2e k %.2e)\n",e1,e2,fabs(f[0]),fabs(k[0]));
  for(int cs=0;cs<3;cs++){ if(cs==1){u[6]=-1.45;u[7]=-0.8;} if(cs==2){u[6]=1.75;u[7]=0.25;} Pair P{2,0,0.6}; int id[6]={6,7,0,1,3,4}; W=contact(P,u,f,k); double fp2[6],fm2[6]; e1=e2=0; for(int i=0;i<6;i++){ V v=u; v[id[i]]+=h; double Wp=contact(P,v,fp2,nullptr); v[id[i]]-=2*h; double Wm=contact(P,v,fm2,nullptr); e1=max(e1,fabs((Wp-Wm)/(2*h)-f[i])); for(int j=0;j<6;j++) e2=max(e2,fabs((fp2[j]-fm2[j])/(2*h)-k[6*j+i])); }
  printf("contact case %d W %.3e grad err %.2e hess err %.2e\n",cs,W,e1,e2);} }
