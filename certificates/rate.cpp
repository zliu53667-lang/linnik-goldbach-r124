#include "rate.hpp"
using namespace transfer;
std::vector<L> v;
extern "C" void pressure(int p,int q,L*o){
 v=rates(p,q,"pressure.txt");
 std::copy(v.begin(),v.end(),o);
}
extern "C" L calc(int p,int q,int s,int k,L*w,L*u,L*b,L*e){
 return moments(v,p,q,s,k,w,u,b,e);
}
