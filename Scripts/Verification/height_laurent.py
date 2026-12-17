"""Independent integer reproduction of the four definite-integral bounds.

This script is a diagnostic cross-check. Lean proves the inequalities separately.
The index order agrees with LaurentLists.lean.
"""
from math import factorial
from functools import lru_cache

Q = 10**7
D = 10**56
P = 2**86


@lru_cache(None)
def mag(t, a):
    neg, num, den, z, k = t
    x = z - k*a
    assert Q*P > abs(x)
    lo = D*(Q*P+x)//(Q*P)
    hi = D*Q*P//(Q*P-x)+1
    for _ in range(86):
        lo = lo*lo//D
        hi = hi*hi//D+1
    return num*lo//den, num*hi//den+1


def bound(a, b, t, u):
    def ends(x):
        r,s = mag(t,x)
        v,w = mag(u,-x)
        return (r*v,s*w) if t[0]==u[0] else (-s*w,-r*v)
    A,B = ends(a)
    C,E = ends(b)
    k = u[-1]-t[-1]
    if k==0:
        return (b-a)*A//Q
    return (C-B)//k if k>0 else (A-E)//(-k)


def tau(n):
    return [(i%2,1,factorial(i),-27540000*i,i) for i in range(n+1)]


def flip(L):
    return [(1-r,*rest) for r,*rest in L]


def losses(j):
    def units(n,m):
        c = ((14667000 if m==2 else 14787000) if j==0 else
             (14954337 if m==2 else 14894337))
        return n*(c+m*(12312000 if j==0 else 12866163))
    return [(n%2,j+1,factorial(n),-units(n,m),n*m)
            for n in range(1,6) for m in range(2,110//n+1)]


credit = [(0,40123460127608610571,576716800000000000000,-23502000,2),
          (1,37944810708914930359,10485760000000000000,-70506000,6)]
lhs = tau(6)+losses(0)
rhs = tau(6)+losses(1)
inputs = [('left',-10358000,9680000,lhs,rhs,12949000),
          ('middle',9680000,10917900,tau(6)+flip(credit),rhs,-415410),
          ('negative',10917900,55000000,flip(tau(6)),tau(60),-12536195),
          ('positive',10917900,47540000,credit,tau(60),2665)]
if __name__ == '__main__':
    for title,a,b,L,K,target in inputs:
        result = sum(bound(a,b,t,u) for t in L for u in K)
        print(title,len(L),len(K),result,result/D**2,target/Q)
        assert target*D**2 <= Q*result
