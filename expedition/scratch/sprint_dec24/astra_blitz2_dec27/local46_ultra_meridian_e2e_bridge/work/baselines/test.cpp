#include "baselines.hpp"
#include <iostream>
#include <chrono>
int main(){
    using namespace base;
    std::mt19937 r(17);
    for(int t=0;t<4;t++)for(bool att: {false,true}){
        int v=IDs{20,18,12,112}[t], p=IDs{18792,15624,6120,80676}[t];
        auto start=std::chrono::steady_clock::now();
        Net net(t,v,p,att,39);
        std::vector<IDs> xs,ys;
        for(int i=0;i<200;i++){
            IDs x,y;
            int n=i==0?16:1+r()%16;
            for(int j=0;j<n;j++){
                x.push_back(r()%v);
                if(t==3 && x.back()<100)y.push_back(x.back()%10);
            }
            if(t==3) y.push_back(x.back()%2);
            else for(int j=0;j<(t==1?5:4);j++) y.push_back(x[j%n]%(t==0?4:t==1?5:2));
            xs.push_back(x); ys.push_back(y);
        }
        double e=0;
        for(int j=0;j<5;j++)e=std::max(e,net.check(xs[j],ys[j]));
        double f=net.train(xs,ys);
        int match=0;
        for(int i=0;i<200;i++)match+=net.predict(xs[i])==ys[i];
        double e2=net.check(xs.front(),ys.front());
        double tr=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        int sum=0;
        for(int j=0;j<400;j++){
            IDs x(2048);
            for(int& token:x)token=r()%v;
            IDs y=net.predict(x);
            sum+=y.back();
        }
        double eval=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()-tr;
        std::cout<<"task "<<t<<" att "<<att<<" params "<<net.size()<<" fd "<<e<<" loss "<<f<<" match "<<match<<" fd2 "<<e2<<" train "<<tr<<" eval "<<eval<<" sum "<<sum<<std::endl;
    }
}
