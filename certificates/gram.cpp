// Exact enclosure of the quadratic form of a truncated divisor sum on rough integers.
// Build as a shared library. No floating-point arithmetic used.
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <array>
#include <vector>
#include <cstdlib>
using namespace std;
using I=__int128;
using L=int64_t;
static constexpr L S=1LL<<56, Q=1LL<<30, R=1LL<<58;
static constexpr int K=8;
static I ab(I x){return x<0?-x:x;}
static I up(I x,I d){assert(x>=0 && d>0);return (x+d-1)/d;}
struct Bin{
 L a,b,c,t;  // approximation in 2u-1, and total absolute sum including error
};
struct Full{
 L a[K+1],e;
};
static vector<Bin> form(int D,int t,int eps){
 vector<Bin> out(D+1);
 vector<Full> p(D+1);
 vector<I> U(D+2),E(D+2);
 int pas[K+1][K+1]={};
 pas[0][0]=1;
 for(int j=1;j<=K;j++)for(int i=0;i<=j;i++)
  pas[j][i]=(i>0?pas[j-1][i-1]:0)+(i<j?pas[j-1][i]:0);
 for(int i=t;i<=D;i++){
  auto &f=p[i], &prev=p[i-t];
  f.a[0]=(S+eps*U[i-t])/i;
  for(int j=1;j<=K;j++)f.a[j]=(I(eps)*prev.a[j-1]-I(j)*f.a[j-1])/(i*j);
  f.e=K+1+up(E[i-t]+prev.e+up(ab(prev.a[K]),K+1)+ab(f.a[K]),i);
  U[i+1]=U[i]; E[i+1]=E[i]+f.e+K+1;
  for(int j=0;j<=K;j++){
   assert(ab(f.a[j])<S/8);
   U[i+1]+=f.a[j]/(j+1);
  }
  assert(ab(U[i+1])<I(100)*S && f.e<S && f.e>=0);
  // When i==D, store the value at the left endpoint, not a whole interval.
  if(i==D){
    out[i]={L(f.a[0]/(S/Q)),0,0,L(1+up(f.e,S/Q))};
    break;
  }
  I sumerr=I(f.e)*(1<<K);
  L val[3]={};
  for(int j=0;j<=K;j++){
   I num=0;
   for(int l=j;l<=K;l++)num+=I(pas[l][j])*f.a[l]*(1<<(K-l));
   if(j<3)val[j]=num/((S/Q)*(1<<K));
   else sumerr+=ab(num);
  }
  I err=3+up(sumerr,(S/Q)*(1<<K));
  L aa=val[0],bb=val[1],cc=val[2];
  I td=ab(aa)+ab(bb)+ab(cc)+err;
  assert(td<Q/8 && err>0);
  out[i]={aa,bb,cc,L(td)};
 }
 return out;
}
struct Accum{
 I *out,*rad;
 int D,h;
 inline void add(int x,int y,I v,I total,int sh,int sig){
   if(x>=h||y>=h)return;
   assert(sh>=2&&sh<96&&total>=0);
   const int j=x*h+y;
   // Signed right shift rounded down. One unit for the centre and one for the radius.
   out[j]+=(sig*v)>>sh;
   rad[j]+=2+((120*total)>>sh);
 }
};
static inline I a4(L a,L b,L c,L d){return I(a*b)*(c*d);}
static void four(Accum &r,const vector<Bin>&p,const vector<Bin>&n,int t){
 // a,d: positive density. b,c: minus the signed density.
 for(int s=1;s<=3;s++)for(int ia=t;ia+3*t+s<=r.D;ia++){
  if(ia+t>=r.h) break;
  const auto &A=p[ia];
  for(int ib=t;ia+ib+2*t+s<=r.D && ia+ib<r.h;ib++){
   const auto &B=n[ib];
   for(int ic=t;ia+ib+ic+t+s<=r.D && ia+ic<r.h;ic++){
    const auto&C=n[ic];const auto&D=p[r.D-s-ia-ib-ic];
    L a=A.a,b=B.a,c=C.a,d=D.a;
    I T=a4(a,b,c,d);
    I U0=a4(A.b,b,c,d), U1=a4(a,B.b,c,d),U2=a4(a,b,C.b,d), U3=a4(a,b,c,D.b);
    I V0=a4(A.c,b,c,d),V1=a4(a,B.c,c,d),V2=a4(a,b,C.c,d),V3=a4(a,b,c,D.c);
    I M01=a4(A.b,B.b,c,d),M02=a4(A.b,b,C.b,d),M03=a4(A.b,b,c,D.b);
    I M12=a4(a,B.b,C.b,d),M13=a4(a,B.b,c,D.b),M23=a4(a,b,C.b,D.b);
    I tot=a4(A.t,B.t,C.t,D.t)-ab(T)-ab(U0)-ab(U1)-ab(U2)-ab(U3)
      -ab(V0)-ab(V1)-ab(V2)-ab(V3)-ab(M01)-ab(M02)-ab(M03)-ab(M12)-ab(M13)-ab(M23);
    I V=V0+V1+V2+V3, M=M01+M02+M03+M12+M13+M23;
    int x=ia+ib,y=ia+ic;
    if(s!=2){
     int t0=s==3?1:0;
     r.add(x+t0,y+t0,20*T+10*(s-2)*(U0+U1+U2+U3)+8*V+4*M,tot,62,1);
    }else{
     // Xi=(U+V+W,U-V-W,-U+V-W,-U-V+W), signs on U,V prescribed.
     I x0=20*T+6*V-2*M;
     I x1=5*(U0+U1-U2-U3),x2=5*(U0-U1+U2-U3);
     I x3=2*(V0-V1-V2+V3-M03+M12);
     r.add(x,y,x0-x1-x2+x3,tot,62,1);
     r.add(x+1,y,x0+x1-x2-x3,tot,62,1);
     r.add(x,y+1,x0-x1+x2-x3,tot,62,1);
     r.add(x+1,y+1,x0+x1+x2+x3,tot,62,1);
    }
   }
  }
 }
}
extern "C" void gram(int D,int t,int h,L *num,L *rad){
 assert(20<=t && t<D/2 && 100<=D && D<=2000 && 1<h && h<D);
 vector<I> out(h*h),err(h*h);
 Accum r{out.data(),err.data(),D,h};
 auto p=form(D,t,1),n=form(D,t,-1);
 out[0]=I(120)*(R/Q)*p[D].a;err[0]=I(120)*(R/Q)*p[D].t;
 if(4*t<D)four(r,p,n,t);
 for(int mask=1;mask<15;mask++){
  int k=__builtin_popcount((unsigned)mask);
  if(k<2 || (mask&3)==mask || (mask&5)==mask) continue;
  int ids[3]={},l=0;
  for(int i=0;i<4;i++)if(mask>>i&1)ids[l++]=i;
  int sg=__builtin_popcount((unsigned)(mask&6))%2?-1:1;
  for(int s=1;s<k;s++)
   for(int a=t;a+(k-1)*t<=D-s;a++)
    for(int b=k==2?D-s-a:t;b<=(k==2?D-s-a:D-s-a-t);b++){
     int c=D-s-a-b,idx[4]={};
     idx[ids[0]]=a; idx[ids[1]]=b;
     if(k==3)idx[ids[2]]=c;
     int x=idx[0]+idx[1]+int(s==2&&(mask&3)==3);
     int y=idx[0]+idx[2]+int(s==2&&(mask&5)==5);
     if(x>=h || y>=h)continue;
     Bin z[3]={};
     for(int i=0;i<k;i++) z[i]=((1<<ids[i])&6?n:p)[idx[ids[i]]];
     const Bin &A=z[0],&B=z[1],&C=z[2];
     I val=0,sm=0,tot=1;
     for(int i=0;i<k;i++)tot*=z[i].t;
     auto addmono=[&](I v,int f){val+=v*f;sm+=ab(v);};
     if(k==2){
      addmono(I(A.a)*B.a,120);
      addmono(I(A.c)*B.a,40);addmono(I(A.a)*B.c,40);
      addmono(I(A.b)*B.b,-40);
      sm+=ab(I(A.b)*B.a)+ab(I(A.a)*B.b);
     }else{
      addmono(I(A.a)*B.a*C.a,60);
      for(int i=0;i<3;i++){
       const Bin &l=z[i], &m=z[(i+1)%3], &o=z[(i+2)%3];
       addmono(I(l.b)*m.a*o.a,20*(2*s-3));
       addmono(I(l.c)*m.a*o.a,20);
       sm+=ab(I(l.b)*m.b*o.a);
      }
     }
     r.add(x,y,val,tot-sm,30*k-58,sg);
    }
 }
 for(int i=0;i<h*h;i++){
  // normalized by R, one additional rounding
  I a=out[i]*D/120,b=up(err[i]*D,120)+1;
  assert(ab(a)<I(1)<<62 && b>=0 && b<(I(1)<<62));
  num[i]=L(a);rad[i]=L(b);
 }
}

extern "C" void quad(int D,int t,int h,L const* v,L *o){
 assert(h<=360);
 vector<L>a(h*h),b(h*h);
 gram(D,t,h,a.data(),b.data());
 I sum=0,err=0;
 for(int j=0;j<h;j++)assert(ab(v[j])<=10000000);
 for(int i=0;i<h;i++)for(int j=0;j<h;j++){
  I c=I(v[i])*v[j];
  sum+=c*a[i*h+j];err+=ab(c)*b[i*h+j];
 }
 I den=100000000000000LL;
 I lo=(sum-err)/den-1,hi=(sum+err)/den+1;
 assert(-I(R)<lo && lo<=hi && hi<30*I(R));
 o[0]=L(lo);o[1]=L(hi);
}
