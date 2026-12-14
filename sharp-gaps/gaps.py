"""Independent exact checks for G1. Run with standard Python 3."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb, factorial, prod


def rows(p,n):
    if not p:
        yield ()
    else:
        for j in range(n+1):
            for t in rows(p-1,n-j):
                yield (j,)+t


def slots(u,m):
    a=0
    vv=[[0]*len(u) for _ in range(m)]
    for j,n in enumerate(u):
        for _ in range(n):
            vv[a][j]+=1
            a=(a+1)%m
    return vv


def fixed():
    count=0
    for p in range(1,6):
        for m in range(1,5):
            zcounts=[0]*(1<<p)
            for u in product(range(m),repeat=p):
                for v in slots(u,m):
                    mask=sum(1<<i for i,x in enumerate(v) if not x)
                    zcounts[mask]+=1
            for z in range(1<<p):
                runs=[len(b) for b in bin(z)[2:].split('0') if b]
                num=sum(n for mask,n in enumerate(zcounts) if z&mask==z)
                assert num==m**(p+1-sum(runs)-len(runs))*prod(comb(m+b,b+1) for b in runs)
                ordernum=sum(all(not(z>>i&1) or t[i]<t[i+1] for i in range(p)) for t in permutations(range(p+1)))
                assert ordernum*prod(factorial(b+1) for b in runs)==factorial(p+1)
                count+=1
    print("Fixed weights and permutations passed:",count)


def A(p,n):
    return sum((n-2*j+1)*comb(p+j-1,j) for j in range(n//2+1))


def losses(p,m,s):
    return sum(A(p,2*m-1-r)*(Q(s,p)*comb(p,r)-comb(s,r)) for r in range(2,p+1))


def finite():
    count=0
    for p in range(1,6):
        choices=tuple(rows(p,2))
        for radial in [False,True]:
            def g(v):
                k=sum(v)
                if radial: return int(k<2)
                return 4 if not k else 1+v[0] if k==1 else 0

            @lru_cache(None)
            def height(m,u):
                if m==0 or sum(u)>=2*m: return 0
                return min(g(v)+height(m-1,tuple(x-y for x,y in zip(u,v))) for v in choices if all(x>=y for x,y in zip(u,v)))

            for m in range(1,6):
                n=2*m-1
                S=0
                exact=0
                fixed_cost=[0]*p
                computed=[0]*(p+1)
                for u in rows(p,n):
                    exact+=height(m,u)
                    vlist=slots(u,m)
                    for i in range(p):
                        fixed_cost[i]+=sum(g(v[i:]+v[:i]) for v in vlist)
                    L=min(sum(u),2*m-sum(u))
                    S+=L//2
                    for s in range(p+1):
                        computed[s]+=Q(s*L,p)-max(0,2*m-sum(u)-sum(u[s:]))+2*max(0,m-sum(u))
                delta=Q(sum(fixed_cost),p)-exact
                rho=sum(A(p,n-r)*comb(p-1,r-1) for r in range(1,p+1))-Q(A(p,n),2)
                assert rho==S
                if p==1:
                    assert rho==comb(m,2)
                assert computed==[losses(p,m,s) for s in range(p+1)]
                if p>=2:
                    assert rho>=losses(p,m,1)==min(computed[1:p])
                assert delta==(rho if radial else losses(p,m,1)),(p,m,radial,delta)
                count+=1
                if not radial and p>=2:
                    print("d=%d m=%d length=%d finite gap=%s"%(p+1,m,exact,delta))
    print("All finite-power calculations passed:",count)


if __name__=="__main__":
    for m in range(2,101):
        assert sum(min(v,2*m-v)//2 for v in range(2*m+1)) == comb(m,2)
        assert 2*m*m-comb(m,2)-m*(m+1)==comb(m,2)
    print("Planar sharp constant passed for m = 2 through 100")
    fixed()
    finite()
