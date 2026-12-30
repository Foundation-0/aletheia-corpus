#define TIMED_LIBRARY
#include "timed.cpp"
int main(){
    string line;
    while(getline(cin,line)){
        if(line.empty()||line[0]=='n')continue;
        string orig=line;
        replace(line.begin(),line.end(),',',' ');
        istringstream is(line);
        int n,k,w,l,m,t,r,d;T a,b;
        is>>n>>k>>w>>l>>m>>t>>r;
        for(int &v:a)is>>v;
        for(int &v:b)is>>v;
        is>>d;
        if(!is)return 1;
        Family f(l,m,t,r);
        Screen screen(f,a,b);
        for(bool X:{true,false}){
            int count[64]={};
            auto const& paths=screen.projected(X,0,d);
            cout<<orig<<" "<<X<<" "<<paths.size()<<endl;
            for(auto const& word:paths){
                bool present[180]={};
                for(int i:word)present[i]=true;
                for(int h=0;h<n/2;h++){
                    int mask=0;
                    for(int j=0;j<6;j++)if(screen.terms[j]>=0&&present[screen.q(h,j,X)])mask|=1<<j;
                    for(int p=0;p<64;p++)if(wt(p)==2&&((p&mask)==p)){
                        if(!count[p]++){
                            cout<<p<<" "<<h;
                            for(int q:word)cout<<" "<<q;
                            cout<<endl;
                        }
                    }
                }
            }
        }
    }
}
