// Directed upper bounds for the dyadic transfer operator, in units 1/U (log base 2).
#include <iostream>
#include <cstdint>
#include <vector>
#include <cassert>
#include <algorithm>
#include <cstdlib>
#include <limits>
using namespace std;
using I=__int128; using L=int64_t;
static constexpr int U=65536,N=8192,H=80,B=80,G=40;
static constexpr L Q=1000000000;
static L ceildiv(I n,I d){assert(d>0);return n/d+int(n>0&&n%d!=0);}
int main(){
  vector<int> lg(16*U+1),z(N),v(N),u(N);
  vector<L>x(N),y(N);
  int a,b;cin>>a>>b;assert(a==U&&b==N);
  for(int&j:lg){cin>>j;assert(j>=-U&&j<=0);}
  for(int i=0;i<N;i++){cin>>x[i]>>y[i];assert(abs(x[i])<=Q&&abs(y[i])<=Q);}
  assert(cin);
  L a0=H*H;
  for(int i=0;i<=H;i++){
    L d=a0+L(i)*i,g=a0-L(i)*i,h=2LL*H*i;
    L cs=g*g-h*h,sn=2*g*h,den=d*d;
    assert(I(cs)*cs+I(sn)*sn==I(den)*den);
    cout<<i<<" "<<cs<<" "<<sn<<" "<<den;
    for(int j=1;j<=B;j++){
      for(int k=0;k<N;k++){
       I p=I(cs)*x[k]+I(sn)*y[k];
       // midpoint error <=4/Q, variation <=355/(113*N) on each interval
       z[k]=ceildiv(I(U)*j*((p+4*den)*(113*N)+I(den)*355*Q),I(G)*den*Q*(113*N));
       assert(abs(z[k])<3*U);
      }
      int best=100*U;
      fill(v.begin(),v.end(),0);
      for(int it=0;it<33;it++){
        int cap=-100*U,lo=100*U;
        for(int k=0;k<N/2;k++){
          int p=z[k]+v[k],q=z[k+N/2]+v[k+N/2];
          int w=max(p,q)+lg[min(16*U,abs(p-q))];
          u[2*k]=u[2*k+1]=w;
          cap=max(cap,w-min(v[2*k],v[2*k+1]));
          lo=min(lo,w);
        }
        assert(cap>=-5*U&&lo>=-5*U&&lo<100*U);
        best=min(best,cap);
        for(int k=0;k<N;k++){v[k]=u[k]-lo;assert(v[k]>=0&&v[k]<32*U);}
      }
      cout<<" "<<best;
    }
    cout<<"\n";
  }
}
