"""Reproduce all finite inequalities. Python 3.9+, C++17, signed __int128.
No numpy/scipy, no floating-point decisions. Run in this directory.
"""
import os,json,ctypes as ct
from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys
root=Path(__file__).resolve().parent
os.chdir(root)
B=10**8
LD=F(69315,10**5)
Dmax=F(132,100)
Qmax=F(100934,100000)
Pmax=F(3414,1000)
C=F(1,50)
rho=F(49999,100000)
U0=(Pmax-1)*Qmax+LD/2*(1-rho)*Dmax
main=1-(Qmax-1)*(1+C)/(1-C)
def bound(x,scale=10**10):
    return (x*scale).__ceil__()
def report(x):
    y=bound(x)
    return f'{y//10**10}.{y%10**10:010d}'
def vec(s):
    return (ct.c_int64*len(s))(*s)
i64=ct.c_int64
p64=ct.POINTER(i64)
def bind(lib):
    def reg(f,a,v=None):
        f.argtypes=a
        f.restype=v
    i=ct.c_int
    reg(lib.roughbound,[i64,i64],i64)
    reg(lib.gain,[i],i64)
    reg(lib.pressure,[i,i,p64])
    reg(lib.calc,[i,i,i,i,p64,p64,p64,p64],i64)
    reg(lib.quad,[i,i,i,p64,p64])
def test(lib,rows,detail=False):
    bind(lib)
    # normalized linear sieve bounds
    stop=F(lib.roughbound(1,4),10**13)
    gain=F(lib.gain(3000),10**13)
    assert stop-gain<Pmax
    print('upper at 25/128, gain below, prime coefficient /10^13',
          int(stop*10**13),int(gain*10**13),int((stop-gain)*10**13))
    out=vec([0]*22001)
    lib.pressure(20,1000,out)
    assert all(out[i]<=out[i+1] for i in range(22000))
    assert F(69315,100000)>2*sum(F(1,(2*j+1)*3**(2*j+1)) for j in range(7))+F(3,3**15)
    assert len(rows)>1
    total=0
    U=U0;last=0
    print('global U upper',report(U0),'main lower /10^10',int(main*10**10))
    print('index s/20000 T b J (rates /10^8) D h t U(s) cumulative')
    for i,(s,w,r,D,h,v,f,g) in enumerate(rows):
        assert last<s<20000 and len(w)==len(r) and 0<len(w)<=100
        assert all(0<=u<=2*10**7 for u in w)
        assert all(0<=u<=10**6 for u in r)
        b=vec([0]);j=vec([0])
        T=lib.calc(20,1000,s,len(w),vec(w),vec(r),b,j)
        b,j=b[0],j[0]
        assert 0<b<T<=j and j>8*10**6
        total+=U*F(s-last,20000)
        last=s
        if i==len(rows)-1:
            assert T*3>B and not (v or f or g)
            U=F(0)
        else:
            assert 300<=D<=650 and D<2*h and h<=360
            assert len(v)==len(f)>0 and 0<min(f) and v==sorted(set(v))
            assert all(3*D<50*q and 3*q<D for q in v)
            assert 0<v[0]*B<T*D and 2*h*B<(B+j)*D
            assert len(g)==h and max(map(abs,g))<=10**7
            qf=[F(1)-2*F(g[0],10**7)]*2
            phi=0
            cost=0
            for k,q in enumerate(v):
                a=F(lib.roughbound(q,D),10**13)
                assert 3<a<11
                o=vec([0,0])
                lib.quad(D,q,h,vec(g),o)
                pair=[qf[n]+F(o[n],2**58) for n in range(2)]
                c0=1/phi if k else -LD/2*Dmax
                phi+=F(f[k],sum(f))/(a*Qmax)
                delta=1/phi-c0
                cost+=delta*pair[int(delta>=0)]
            assert cost>0
            U=min(U,F(bound(cost),10**10))
        if detail or i%10==0 or i==len(rows)-1:
            print(i,s,T,b,j,D,h,v[0] if v else '-',report(U),report(total),flush=True)
    print('layer bound',report(total),'positive margin below /10^10',int((main-total)*10**10))
    assert total<main-F(1,250)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    rows=json.loads(Path('witness.json').read_text())
    with TemporaryDirectory() as d:
        cxx=[os.getenv('CXX','c++'),'-O3','-std=c++17']
        if '--audit' in sys.argv:
            cxx+=['-fsanitize=undefined','-fno-sanitize-recover=all']
            # Use a trap instead of a sanitizer runtime in a ctypes-loaded library.
            if sys.platform=='darwin': cxx+=['-fsanitize-trap=undefined']
            elif sys.platform.startswith('linux'): cxx+=['-fsanitize-undefined-trap-on-error']
        if '--partial' not in sys.argv:
            run([sys.executable,'-B','pressure.py']+(['--audit'] if '--audit' in sys.argv else []),check=True)
            exe=Path(d)/'local'
            run(cxx+['local.cpp','-o',str(exe)],check=True)
            run([str(exe)],check=True)
        so=Path(d)/'finite.so'
        run(cxx+['-fPIC','-shared','gram.cpp','rate.cpp','sieve.cpp','-o',str(so)],check=True)
        test(ct.CDLL(str(so)),rows,'--all' in sys.argv)
