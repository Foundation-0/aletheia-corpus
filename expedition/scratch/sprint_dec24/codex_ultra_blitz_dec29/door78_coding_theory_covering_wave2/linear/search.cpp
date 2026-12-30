#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using Col=std::array<int,5>;
int A[81][81],M[81][81],N[81],I[81],q,F,b;
int power(int x,int k){int v=1;while(k--)v=M[v][x];return v;}
void field(int t){
    q=t;F=t*t;
    for(int i=0;i<F;i++)for(int j=0;j<F;j++){
        if(q==4||q==8||q==2){
            int x=i,y=j,v=0;
            while(y){if(y&1)v^=x;y>>=1;x<<=1;if(x&F)x^=F+3;}
            A[i][j]=i^j;M[i][j]=v;
        } else {
            int x=i%q,y=i/q,u=j%q,v=j/q;
            int d=q==7?3:2;
            A[i][j]=(x+u)%q+q*((y+v)%q);
            M[i][j]=(x*u+d*y*v)%q+q*((x*v+y*u)%q);
        }
        if(!A[i][j])N[i]=j;
        if(M[i][j]==1)I[i]=j;
    }
    b=q+1;
}
Col cols[200];
int m;
// First component 1. Test affine independence in dimension 4.
bool ok(int a,int e,int h,int k){
    int w[3][4],u[]={e,h,k};
    for(int i=0;i<3;i++)for(int j=0;j<4;j++)
        w[i][j]=A[cols[u[i]][j+1]][N[M[cols[u[i]][0]][cols[a][j+1]]]];
    int r=0;
    for(int j=0;j<4;j++){
        int l=r;while(l<3&&!w[l][j])l++;
        if(l==3) continue;
        if(r==2)return true;
        if(l!=r)std::swap(w[l],w[r]);
        for(int z=r+1;z<3;z++){
            int f=N[M[w[z][j]][I[w[r][j]]]];
            for(int c=j+1;c<4;c++)w[z][c]=A[w[z][c]][M[f][w[r][c]]];
        }
        r++;
    }
    return false;
}
bool valid(int n){
    // Rotate an element of the newest orbit to its first position.
    for(int i=0;i<n-2;i++)if(i!=n-m)
      for(int j=i+1;j<n-1;j++)if(j!=n-m)
        for(int k=j+1;k<n;k++)if(k!=n-m&&!ok(n-m,i,j,k))return false;
    return true;
}
int state[]={1,1,1,1,1,1,1,1,1,1,1};
bool save(int n){
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        int x=0;
        for(int a=0;a<n;a++)
            x=A[x][M[M[cols[a][i]][power(cols[a][j],q)]][power(state[a/m],q+1)]];
        if(x)return false;
    }
    printf("{\"q\":%d,\"n\":%d,\"k\":%d,\"d\":5,\"G\":[",q,n,n-10);
    for(int i=0;i<5;i++){
        printf("%s[",i?",":"");
        for(int j=0;j<n;j++)printf("%s%d",j?",":"",M[cols[j][i]][state[j/m]]);
        printf("]");
    }
    printf("]}\n");fflush(stdout);return true;
}
int root,steps;
void orbit(int id,int orbit_number){
    Col c={1,1,1,1,1};
    for(int j=2;j<5;j++){c[j]=power(root,id%m);id/=m;}
    for(int i=0;i<m;i++){
        cols[m*orbit_number+i]=c;
        for(int j=1;j<5;j++)c[j]=M[c[j]][power(root,j)];
    }
}
bool seek(int depth,int start,int goal){
    if(depth==goal){
        int x=0;for(int j=0;j<depth-1;j++)x=A[x][1];
        for(int j=1;j<F;j++)if(power(j,q+1)==N[x]){
            state[depth-1]=j;
            return save(goal*m);
        }
        return false;
    }
    for(int u=start;u<m*m*m;u++){
        if(++steps>1000000)break;
        orbit(u,depth);
        if(valid((depth+1)*m)&&seek(depth+1,u+1,goal)) return true;
    }
    return false;
}
bool seen[100];
unsigned seed=14873;
int roll(){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return 1+(seed%(F-1));}
void extend(int d){
    int n=d*m;
    for(int i=0;i<5;i++){
        int x=0;
        for(int j=0;j<d*m;j++)x^=power(M[cols[j][i]][state[j/m]],q+1);
        if(x){
            int y=1;while(power(y,q+1)!=x)y++;
            cols[n]=Col{};cols[n++][i]=y;
        }
    }
    if(seen[n]||n<20)return;
    // One fixed column + three fixed columns are automatically independent.
    // Rotate one ordinary column into its first position.
    for(int j=d*m;j<n;j++)for(int a=0;a<d*m;a+=m)
        for(int i=0;i<j;i++)if(i!=a)
            for(int h=i+1;h<j;h++)if(h!=a&&!ok(a,i,h,j))return;
    if(save(n))seen[n]=true;
}
void random_search(){
    for(int it=0;it<3600;it++){
      for(int d=1;d<=5;d++){
        bool found=false;
        for(int tr=0;tr<(d==5?60:30);tr++){
            Col c={1,roll(),roll(),roll(),roll()};
            for(int i=0;i<m;i++){
                cols[d*m+i]=c;
                for(int j=1;j<5;j++)c[j]=M[c[j]][power(root,j)];
            }
            if(!valid((d+1)*m))continue;
            int bound=1;
            if(d>=4)for(int j=0;j<d;j++)bound*=3;
            for(int z=0;z<bound;z++){
                int zz=z;
                for(int j=1;j<=d;j++){state[j]=power(2,zz%3);zz/=3;}
                extend(d+1);
            }
            std::fill(state,state+11,1);
            found=true;break;
        }
        if(!found)break;
      }
    }
}
void long_orbit(){
    m=15;root=2;
    for(int b2=2;b2<13;b2++)for(int b3=b2+1;b3<14;b3++)for(int b4=b3+1;b4<15;b4++){
        int e[]={0,1,b2,b3,b4};
        bool keep=true;
        for(int x:e)for(int y:e)if(x!=y&&(x+4*y)%15==0)keep=false;
        if(!keep)continue;
        for(int code=0;code<3375;code++){
            int temp=code;
            Col c={1,1,1,1,1};
            for(int j=2;j<5;j++){c[j]=1+temp%15;temp/=15;}
            int start=code==0?0:15;
            for(int i=start;i<start+15;i++){
                cols[i]=c;
                for(int j=1;j<5;j++)c[j]=M[c[j]][power(root,e[j])];
            }
            if(!code){
                if(!valid(m))break;
                continue;
            }
            if(valid(2*m)){
                for(int v:{1,2,4}){
                    state[1]=v;
                    extend(2);
                }
                state[1]=1;
            }
        }
        if(seen[31]&&seen[32]&&seen[33])return;
    }
}
int main(){
    for(int t:{4}){
        field(t);m=q+1;
        for(root=2;root<F;root++){
            int h=1;while(power(root,h)!=1)h++;
            if(h==m)break;
        }
        orbit(0,0);steps=0;
        seen[20]=seek(1,1,4);random_search();
        long_orbit();
    }
}
