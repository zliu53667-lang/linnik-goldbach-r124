// Enclosures of the normalized linear sieve functions and a three-mark gain.
// No floating-point operations. Compile as part of verify.py.
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
namespace lin {
using namespace std; using I=__int128; using L=int64_t;
static constexpr int M=100000, R=10*M;
static constexpr L Q=10000000000000LL;
struct Val { L fn,FN,gn,GN; }; // s F0(s), s f0(s), lower and upper
static vector<Val> V;
static L ceilp(I n,I d){ assert(n>=0&&d>0);return (n+d-1)/d;}
void init(){
 V.assign(R+1,Val{2*Q,2*Q,0,0});
 for(int i=2*M;i<R;i++){
   int j=i-M;
   auto &x=V[i],&a=V[j],&b=V[j+1];
   V[i+1]={x.fn+a.gn/(j+1), x.FN+ceilp(b.GN,j), x.gn+a.fn/(j+1), x.GN+ceilp(b.FN,j)};
   assert(V[i+1].FN<=10*Q && V[i+1].GN<=10*Q);
 }
}
// F0(s), f0(s) are the usual functions divided by exp(gamma).
// If v(u)=(1+u)/2 then A(z) = 2*[H(.5/z+.5)+H(.5/r)-H(.5/r+.5)]
// H(s)=s F0(s), r=3/50, z=min(input,25/128).
extern "C" L roughbound(L p,L d){
 if(V.empty())init();
 assert(d>0&&d<=2000&&p*50>=d*3&&p<d);
 if(p*128>d*25)p=25,d=128;
 int a=ceilp((d+p)*M,2*p);
 int b=ceilp(25*M,3),c=53*M/6;
 assert(3*M<=a&&a<=R&&b<=R&&c<=R);
 return 2*(V[a].FN+V[b].FN-V[c].fn);
}
L lower(L a,L b){
 if(a<=2*b)return 0;
 L j=a*M/b; assert(j<=R);
 return V[j].gn*M/(j+1);
}
L upper(L a,L b){
 if(a<=2*b)return 0;
 L j=ceilp(a*M,b);assert(j<=R);
 return ceilp(I(V[j].GN)*M,j-1);
}
// Cubes of side 1/K. On a cube take the single selected group y+z.
extern "C" L gain(int K){
 if(V.empty())init();
 assert(100<=K&&K<=6000);
 // All exponent caps with denominator 128*K or integer multiples.
 // v(s)=min((1+s)/2,(32-34*s)/39,57/64-3*s/2).
 // For s>=25/128 the last entry is the smallest.
 L ans=0;
 for(L z=ceilp(3*K,50);z*128<25*K;z++)
 for(L y=z+1;y*128<25*K;y++){
   L lo=y+z,hi=lo+2;
   L nv=min(32*(K+lo),57*K-96*hi);
   if(nv<=0||9*hi>2*K)continue;
   for(L x=y+1;(x+1)*128<=25*K;x++){
     if(nv<=64*(hi+2*(x+1))||nv<=32*(K+x+1))break;
     L d=lower(nv-64*(hi+x+1),64*(z+1))-upper(K-x-2*lo,2*z);
     if(d>0)ans+=L(I(d)*K/((x+1)*(y+1)*(z+1)*(z+1)));
   }
 }
 return ans;
}
}
