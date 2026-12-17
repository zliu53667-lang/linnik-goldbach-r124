// Exact order-class bound. Run with assertions, e.g. c++ -O3 -std=c++17 local.cpp
#include <iostream>
#include <cstdint>
#include <cassert>
#include <vector>
#include <algorithm>
using namespace std;
using i64=long long;
using i128=__int128;
const int b=28, P=1<<b, T=1<<20;
const i64 Q=100000000000000LL; // 10^14
i64 hi(i128 n,i64 d){
  assert(d>0&&n>=0&&n/d<(i128)8000000000000000000LL);
  return (i64)((n+d-1)/d);
}
int modpow2(int k,int p){
  i64 a=2,r=1;
  while(k){ if(k&1)r=(r*a)%p; a=(a*a)%p;k>>=1; }
  return (int)r;
}
#include <map>
#include <numeric>
#include <fstream>
#include <set>
using std::gcd;using std::lcm;
constexpr int K=24;
const int core[5]={3,5,7,13,17};
i64 W0=1,F0=1;
using I=__int128;
using L=long long;
constexpr L H=1LL<<44;
struct Pair{L l,u;};
L C0,Tail;
vector<vector<L>> sums(25,vector<L>(T+1));
void makeweights(){
  // Only odd entries, stored smallest odd prime factor for composites.
  vector<unsigned short> sp(P/2);
  for(int i=3;i*i<=P;i+=2)if(!sp[i>>1]){
    for(int j=i*i;j<P;j+=2*i)if(!sp[j>>1])sp[j>>1]=i;
  }
  vector<i64> up(T+1,Q),lo(T+1,Q);
  i64 c0=Q;
  int any=0,kept=0;
  for(int p=3;p<P;p+=2)if(!sp[p>>1]){
    if(p==3||p==5||p==7||p==13||p==17)continue;
    any++;
    if(p<200000){
      i64 a=1LL*(p-1)*(p-1);
      c0=hi((i128)c0*(a-1),a);
    }
    int d=p-1,n=d;
    while(n>1){
      int r=(n%2==0?2:(sp[n>>1]? sp[n>>1]:n));
      while(n%r==0)n/=r;
      while(d%r==0&&modpow2(d/r,p)==1)d/=r;
    }
    if(d>T)continue;
    kept++;
    for(int k=d;k<=T;k+=d){
      assert(Q<=lo[k]&&lo[k]<=up[k]&&up[k]<1000*Q);
      up[k]=hi((i128)up[k]*(p-1),p-2);
      lo[k]=(i64)((i128)lo[k]*(p-1)/(p-2));
      assert(up[k]<1000*Q);
    }
  }
  vector<int> mu(T+1,1);
  for(int p=2;p<=T;p+=(p==2?1:2))if(p==2||!sp[p>>1]){
    for(int j=p;j<=T;j+=p)mu[j]=-mu[j];
    if((i64)p*p<=T)for(int j=p*p;j<=T;j+=p*p)mu[j]=0;
  }
  i128 partial=0,wh=0;
  for(int k=1;k<=T;k++){
    wh+=up[k];
  }
  vector<i128> a(T+1);
  for(int d=1;d<=T;d++){
    for(int j=1;j<=T/d;j++){
      if(mu[j]==1)a[d*j]+=up[d];
      if(mu[j]==-1)a[d*j]-=lo[d];
    }
  }
  for(int k=1;k<=T;k++){assert(a[k]>=0);partial+=hi(a[k],k);}
  i64 small=hi(partial,1),large=hi(wh,(i64)b*(P-2)-T);
  // log 2 < 0.7, hence 20(1+log T)/T < 300/T.
  i64 tail=hi((i128)300*Q,T);
  assert(small<2*Q&&large<Q&&tail<Q&&c0<Q);

  C0=c0;Tail=large+tail;
  vector<int> gg(T+1);
  vector<L> ar(T+1);
  for(int k=1;k<=T;k++){gg[k]=gcd(k,K);ar[k]=hi(a[k],k);}
  for(int f=1;f<=T;f++)for(int k=f;k<=T;k+=f)sums[gg[k]][f]+=ar[k];
  cout<<"outer product, finite sum, large primes, large orders *10^14 "<<C0<<" "<<small<<" "<<large<<" "<<tail<<"\n";
}
// All fixed point values below have denominator H unless otherwise specified.
inline L mul(L a,L b){assert(a>=0&&b>=0);return L((I(a)*b+H-1)>>44);}
inline L low(L a,L b){assert(a>=0&&b>=0);return L((I(a)*b)>>44);}
inline L rat(L a,L b){return hi(I(a)*H,b);}
inline L add(L a,L b){
 assert(a>=0&&b>=0&&a<100000*H-b);
 return a+b;
}
int ord(int p){
 for(int i=2;i*i<=p;i++)assert(p%i);
 int j=1,b=2;
 while(b!=1){b=(b*2)%p;j++;assert(j<=p);}
 return j;
}
vector<int> PHI(T+1);
map<pair<int,int>,Pair> record;
Pair G(int h,int d){
 auto id=make_pair(h,d);
 if(record.count(id))return record.at(id);
 assert(1<=d&&d<=T);
 int a=gcd(d,K);
 if(h%a)return {0,0};
 I n=0;
 auto fun=[&](int f){
    for(int g=1;g<=h;g++)if(h%g==0)
      n+=I(lcm(g,a))*PHI[f]*sums[g][f];
 };
 for(int j=1;j*j<=d;j++)if(d%j==0){
   fun(j); if(j*j<d)fun(d/j);
 }
 I den=I(d)*Q;
 assert(0<=n&&n<50*den);
 return record[id]={L(n*H/den),L((n*H+den-1)/den)};
}
map<int,int> coremasks(){
 map<int,int> z;
 int all=(1<<K)-1;
 z[all]=1;
 for(int p:core){
   W0*=p;F0*=p-1;
   int d=ord(p);
   assert(K%d==0);
   map<int,int> y;
   for(auto [b,n]:z){
     y[b]+=n*(p-d);
     int k=all/((1<<d)-1);
     for(int i=0;i<d;i++) y[b&~(k<<i)]+=n;
   }
   z.swap(y);
 }
 map<int,int> m;
 L s=0;
 for(auto [b,n]:z){
   int p=b;
   for(int i=1;i<K;i++)p=min(p,int(((L(b)<<i)|(b>>(K-i)))&all));
   assert(p&&n>0);m[p]+=n;s+=n;
 }
 assert(s==W0);return m;
}
struct Mat{L a00,a01,a10,a11;};
int main(){
 assert((-3>>1)==-2);
 makeweights();
 for(int d=1;d<=T;d++)PHI[d]=d;
 for(int d=2;d<=T;d++)if(PHI[d]==d)
    for(int i=d;i<=T;i+=d)PHI[i]-=PHI[i]/d;
 auto ms=coremasks();
 ifstream in("local.txt"); int n;in>>n;
 assert(in&&n>1&&n<=200);
 vector<int> p(n),o(n);
 for(int i=0;i<n;i++){
   in>>p[i];assert(in&&p[i]>=11&&p[i]<=2000&&W0%p[i]&&(i==0||p[i]>p[i-1]));
   o[i]=ord(p[i]);assert(o[i]<=500);
 }
 vector<vector<Mat>> mx(25);
 vector<vector<L>> diag(25);
 for(int h=1;h<=K;h++)if(K%h==0){
   auto a=G(h,1);
   mx[h].resize(n*n);diag[h].resize(n);
   for(int i=0;i<n;i++){
     auto b=G(h,o[i]);
     diag[h][i]=b.u;
     for(int j=0;j<i;j++){
       auto c=G(h,o[j]),d=G(h,lcm(o[i],o[j]));
       Mat y={a.u-b.l-c.l+d.u,c.u-d.l,b.u-d.l,d.u};
       assert(min({y.a00,y.a01,y.a10,y.a11})>=0);
       mx[h][i*n+j]=y;
     }
   }
 }
 L MU=0,D2=0,R2=0,RA=0;
 for(auto [mask,mult]:ms){
    int key;L w0;in>>key>>w0;assert(in&&key==mask&&0<=w0&&w0<=10000000);
    L base=rat(w0,1000000),base0=I(w0)*H/1000000;
    vector<L> w(n),wlo(n);
    for(int i=0;i<n;i++){
      L v;in>>v;assert(in&&v>=0&&v<=10000000);
      w[i]=rat(v,1000000);wlo[i]=I(v)*H/1000000;
    }
    vector<int> ks;
    for(int k=0;k<K;k++)if(mask>>k&1)ks.push_back(k);
    int m=ks.size();
    vector<vector<int>> r(n,vector<int>(K));
    vector<int> den(n);vector<L> sq(n);
    L xmax=base,rvmax=0;
    for(int i=0;i<n;i++){
     int g=gcd(K,o[i]);den[i]=m*(o[i]/g);
     vector<int> c(g);
     for(int k:ks)c[k%g]++;
     L su=0;
     for(int k=0;k<g;k++)su+=c[k]*c[k]*(o[i]/g);
     for(int k:ks)r[i][k]=c[k%g];
     sq[i]=su;
     xmax=add(xmax,hi(w[i],p[i]-2));
     rvmax=add(rvmax,mul(mul(w[i],w[i]),rat(su,L(den[i])*den[i]*(p[i]-2))));
    }
    // conditioning on the first shift
    for(int k:ks){
      L a=base,b=base0,sv=0;
      for(int i=0;i<n;i++){
        L d=den[i],f=r[i][k],v=sq[i];
        L e=rat(d-f,d*(p[i]-1)),el=I(d-f)*H/(d*(p[i]-1));
        a=add(a,mul(w[i],e));b=add(b,low(wlo[i],el));
        L sx=rat(v-f*f,d*d*(p[i]-1))-low(el,el);
        sv=add(sv,mul(mul(w[i],w[i]),sx));
      }
      MU=add(MU,L(I(mult)*b/(F0*K)));
      D2=add(D2,hi(I(mult)*(add(mul(a,a),sv)),F0*K));
    }
    L ta=add(mul(xmax,xmax),rvmax);
    // NOTE tail can concentrate at k=0 mod K, so use the single-frequency bound.
    RA=add(RA,hi(I(mult)*m*W0*ta,K*F0*F0));
    vector<L> a(n),b(n),aa(n),bb(n);
    I ss=0;
    for(int l:ks)for(int k:ks)if(k<=l){
       int h=gcd(l-k,K);
       auto c=G(h,1);
       L tot=mul(c.u,mul(base,base));
       for(int i=0;i<n;i++){
          L d=den[i],t=r[i][k],u=r[i][l],v=sq[i];
          L c0=c.u-G(h,o[i]).l,c1=diag[h][i];
          assert(c0>=0&&c1>=0);
          // Infeasible alternatives are harmless, assign zero for negative numerators.
          a[i]=mul(w[i],rat(max(0LL,d-t-u),d*(p[i]-2)));
          b[i]=mul(w[i],rat(d-t,d*(p[i]-1)));
          aa[i]=mul(mul(w[i],w[i]),rat(max(0LL,v-t*t-u*u),d*d*(p[i]-2)));
          bb[i]=mul(mul(w[i],w[i]),rat(v-t*t,d*d*(p[i]-1)));
          tot=add(tot,add(mul(c0,aa[i]),mul(c1,bb[i])));
          tot=add(tot,2*mul(base,add(mul(a[i],c0),mul(b[i],c1))));
       }
       for(int i=0;i<n;i++){
          L x=0,y=0;
          for(int j=0;j<i;j++){
            auto g=mx[h][i*n+j];
            x=add(x,add(mul(g.a00,a[j]),mul(g.a01,b[j])));
            y=add(y,add(mul(g.a10,a[j]),mul(g.a11,b[j])));
          }
          tot=add(tot,2*add(mul(a[i],x),mul(b[i],y)));
       }
       ss+=(k==l?1:2)*I(tot);
    }
    R2=add(R2,hi(ss*mult*W0,K*K*F0*F0));
 }
 L w2=low(MU,MU);
 L normD=rat(D2,w2),normQ=rat(mul(rat(C0,Q),add(R2,mul(rat(Tail,Q),RA))),w2);
 cout<<"masks "<<ms.size()<<" core "<<W0<<" reduced "<<F0<<" extra "<<n<<"\n";
 cout<<"mu_lower D_upper finiteQ_raw omitted_max /2^44 "<<MU<<" "<<D2<<" "<<R2<<" "<<RA<<"\n";
 cout<<"diagonal, local square upper /10^8 "<<hi(I(normD)*100000000,H)<<" "<<hi(I(normQ)*100000000,H)<<"\n";
 assert(MU>0&&I(normD)*1000<1320*I(H)&&I(normQ)*100000<100934*I(H));
}
