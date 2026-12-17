#pragma once
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <vector>
#include <fstream>
#include <cstdlib>
#include <string>
#include <cstdio>
namespace transfer {
using I=__int128; using L=int64_t;
constexpr L F=100000000LL, D=20000, C=1000000, U=65536, N=22000,A=10000000;
inline L fl(I a,I b){
 assert(b>0);
 return L(a/b-(a<0&&a%b));
}
// pressure.txt is independently checked by pressure.py
inline std::vector<L> rates(int num,int den,const char*file){
 assert(den<=200000&&0<=num&&10*num<=den);
 std::ifstream g(file); assert(g);
 std::vector<L> out(N+1,10*F);
 for(int j=0;j<=80;j++){
   L k,b,d,q;g>>k>>b>>d>>q;
   L u=80*80-j*j,v=2*80*j,m=80*80+j*j;
   assert(j==k&&b==u*u-v*v&&d==2*u*v&&q==m*m);
   L c[81]={};
   for(int a=1;a<=80;a++){g>>c[a];assert(g&&0<=c[a]&&c[a]<4*U);}
   int best=0;
   for(int i=0;i<=N;i++){
    // cos of directional loss >= 1 - (1/40)^2/2
    I h=I(3199)*i*(den-num)*q+I(3200)*D*num*b;
    I r=I(3200)*D*den*q;
    I high=I(best)*h*U-I(40)*c[best]*r;
    for(int a=best+1;a<=80;a++){
      I y=I(a)*h*U-I(40)*c[a]*r;
      if(y>=high){high=y;best=a;}
    }
    out[i]=std::min(out[i],fl(high*F,40*r*U));
   }
 }
 return out;
}
constexpr L G=1LL<<25;
inline L lgupper(L p,L q){
 // Calculate a strict upper bound for G log2(p/q).
 assert(p>0&&q>0&&p<1000LL*1000000000000&&q<1000LL*1000000000000);
 L m=0;
 while(p<q){p*=2;--m;}
 while(p>=2*q){q*=2;++m;}
 constexpr L X=1LL<<56;
 L a=(I(p)*X+q-1)/q;
 assert(X<=a&&a<=2*X);
 for(int i=0;i<25;i++){
  I y=I(a)*a;
  int b=y>=2*I(X)*X;
  m=m*2+b;
  L t=b?2*X:X;
  a=L((y+t-1)/t);
  assert(X<=a&&a<=2*X);
 }
 return m+1;
}
inline L moments(const std::vector<L>&R,int num,int den,int s,int count,L const*w,L const*u,L *b,L *e){
 // s in 1/D, u[j] is the root radius in 1/C, power w[j]/A
 assert(count<=100&&s>0&&s<=D);
 I budget=0;
 std::vector<I> cost(N);
 assert((C*(L(den)+num))%(den-num)==0 || (den-num)>0);
 L z=(C*(L(den)+num)+den-num-1)/(den-num);
 assert(z*z<2*C*C);
 for(int j=0;j<count;j++){
   assert(0<=w[j]&&w[j]<=2*A && 0<=u[j]&&u[j]<L(s)*(C/D));
   if(!w[j])continue;
   L r=u[j]*u[j],y=L(s)*(C/D),v=y*y-r;
   budget+=I(w[j])*lgupper(z*z+r,v);
   for(int i=0;i<N;i++){
     L a=L(i)*(C/D),t=a+C/D;
     L h=std::max(std::abs(a*a-r),std::abs(t*t-r));
     cost[i]+=I(w[j])*lgupper(h,v);
   }
 }
 *b=1+fl(budget*F,A*G);
 L ans=10*F;
 for(int i=0;i<N;i++)ans=std::min(ans,R[i]+fl(-cost[i]*F,A*G));
 *e=R[s];
 return ans;
}
}
