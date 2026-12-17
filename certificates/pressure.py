"""Generate the exact lookup table and verify dyadic transfer upper bounds."""
from fractions import Fraction as F
from math import isqrt, factorial
from subprocess import run
from pathlib import Path
import tempfile, os, sys
root=Path(__file__).resolve().parent
U=65536
K=10**9
N=8192
def ceil(x):
    return -((-x.numerator)//x.denominator)
def fl(x):
    return x.numerator//x.denominator

def logtab():
    # lo[j] / T <= 2**(-j/U) <= hi[j] / T
    T=2**90
    a=b=T//2
    l=1
    while l<U:
        a=isqrt(a*T)
        b=isqrt(b*T)+1
        l*=2
    assert l==U and 0<a<=b<T
    x=y=T
    lo=[T]
    ans=[]
    s=0
    for i in range(16*U+1):
        if i:
            x=x*a//T
            y=(y*b+T-1)//T
            if i<=U:
                lo.append(x)
        while s+1<len(lo) and 2*lo[s+1]>=T+y:
            s+=1
        assert 2*lo[s]>=T+y
        ans.append(-s)
    return ans

def trig():
    def at(d):
        return sum(F((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(24))
    pi0=16*at(5)-4*at(239)
    pi=F(3141592653589793238,10**18)
    assert abs(pi0-pi)+F(20,5**49)<F(1,10**18)
    assert pi+F(1,10**18)<F(355,113)
    assert F(2**24,factorial(24))<F(1,10**15)
    # angle at the centre of a grid cell in the first quadrant
    base=[]
    for i in range(N//4):
        x=pi*(2*i+1)/N
        def comp(k):
            return fl(K*sum((-1)**j*x**(2*j+k)/factorial(2*j+k) for j in range(12)))
        base.append((comp(0),comp(1)))
    yield from base
    for x,y in base:yield -y,x
    for x,y in base:yield -x,-y
    for x,y in base:yield y,-x

if __name__=='__main__':
    if not __debug__: raise RuntimeError('do not disable assertions')
    with tempfile.TemporaryDirectory() as d:
        c=Path(d)/"verify"
        flags=[os.getenv("CXX","c++"),"-O3","-std=c++17"]
        if "--audit" in sys.argv:
            flags+=["-fsanitize=undefined","-fno-sanitize-recover=all"]
            if sys.platform=="darwin": flags+=["-fsanitize-trap=undefined"]
        run(flags+[str(root/'pressure.cpp'),"-o",str(c)],check=True)
        z=logtab()
        S=f'{U} {N}\n'+' '.join(str(v) for v in z)+'\n'+''.join(f'{x} {y}\n' for x,y in trig())
        raw=run([str(c)],input=S,capture_output=True,text=True,check=True).stdout
        path=root/'pressure.txt'
        if path.exists():assert path.read_text()==raw
        else:path.write_text(raw)
        print('verified',len(raw.splitlines()),'directions')
