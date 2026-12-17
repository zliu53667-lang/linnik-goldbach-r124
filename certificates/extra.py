from fractions import Fraction as F
from math import gcd
from pathlib import Path
T, P, Q = 2**18, 2**21, 10**14
spf = [0]*P
for p in range(2,1449):
    if not spf[p]:
        for j in range(p*p,P,p):
            spf[j]=p
def order(p):
    d=n=p-1
    while n>1:
        r=spf[n] or n
        while n%r==0: n//=r
        while d%r==0 and pow(2,d//r,p)==1: d//=r
    return d
U=[Q]*(T+1)
for p in range(3,P,2):
    if spf[p]: continue
    d=order(p)
    for k in range(d,T+1,d):
        U[k]=(U[k]*(p-1)+p-3)//(p-2)
avg=F(sum(a*a for a in U[1:]),T*Q**2)
e=F(T,21*(P-2))
z=F(18*7,10)
bound=2*avg/(1-e)**2+400*(z*z+2*z+2)/T
print(float(avg),float(bound))
assert bound<10
rows=[list(map(int,s.split())) for s in Path('local.txt').read_text().splitlines()]
primes=rows[0][1:]
assert len(primes)==151 and len(rows)==83
ds=list(map(order,primes))
def upper(mask,base,*coeff):
    J=[i for i in range(24) if (mask>>i)&1]
    def prob(d):
        g=gcd(d,24)
        return F(g*max(sum(i%g==j for i in J) for j in range(g)),len(J)*d)
    assert len(coeff)==len(ds)
    return (base+sum(c*prob(d) for c,d in zip(coeff,ds)))*F(2**44,10**6*16305914351129)
w=max(upper(*row) for row in rows[1:])
print(float(w))
assert w<50
c1=F('0.0033')**2/(6*10*(2500*F('3.414'))**2)
print(float(c1))
assert c1>F(2,10**15)
