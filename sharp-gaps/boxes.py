"""Independent finite-length and coefficient checks. Python 3.10+, no packages."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O")

def coeff(d,k,m):
    return sum((-1)**(d+j)*comb(k,j)*comb(m*j,d) for j in range(k+1))

@lru_cache(None)
def stir(d,k):
    return int(k==0) if d==0 else (0 if k<1 or k>d else k*stir(d-1,k)+stir(d-1,k-1))

for d in range(1,13):
    for k in range(1,d+1):
        diff = sum((-1)**(d-i)*comb(d,i)*coeff(d,k,i) for i in range(d+1))
        assert diff == (-1)**(d-k)*factorial(k)*stir(d,k)
    for m,q in product(range(1,11),repeat=2):
        assert sum(coeff(d,k,m)*comb(q+k-1,k) for k in range(1,d+1))==comb(m*q+d-1,d)
print("Calibration for 1200 (d,m,q) triples and 78 leading coefficients passed.")
print("d=4, m=2 coefficients on face averages =",[coeff(4,k,2) for k in range(4,0,-1)])

# A down-set S in N^d is the set of standard exponents. Compute I^m independently
# by testing membership via sums of exponents, without using balanced rounding.
def border(S,d):
    edge=set()
    for x in S:
        for i in range(d):
            y=x[:i]+(x[i]+1,)+x[i+1:]
            if y not in S: edge.add(y)
    return {y for y in edge if all(y[i]==0 or y[:i]+(y[i]-1,)+y[i+1:] in S for i in range(d))}
def power_step(S,G,d):
    # Standard iff, for every generator dividing it, the quotient is standard at
    # the previous power. Traverse just the finite down-set and its border.
    todo=[(0,)*d]
    seen=set()
    out=set()
    while todo:
        x=todo.pop()
        if x in seen: continue
        seen.add(x)
        if any(all(y[i]<=x[i] for i in range(d)) and
               tuple(x[i]-y[i] for i in range(d)) not in S for y in G): continue
        out.add(x)
        for i in range(d): todo.append(x[:i]+(x[i]+1,)+x[i+1:])
    return out

def averages(S,d):
    return [F(sum(sum(all(x[i]==0 for i in J) for x in S)
              for J in combinations(range(1,d),d-k)),comb(d-1,d-k))
              for k in range(1,d+1)]
def radial(S,d):
    if d==1: return True
    dist={}
    for x in S: dist[x[1:]]=dist.get(x[1:],0)+1
    h=[]
    for j in range(max(sum(z) for z in dist)+1):
        group=[t for z,t in dist.items() if sum(z)==j]
        if len(group)!=comb(j+d-2,d-2) or len(set(group))!=1: return False
        h.append(group[0])
    h.extend([0,0])
    return all(a+c>=2*b for a,b,c in zip(h,h[1:],h[2:]))
def least(d,m):
    if d==2:
        return comb(m,2)
    p=d-1
    return sum(F(comb(p,r),p)*(2*m-r-2*j)*comb(p+j-1,j)
               for r in range(2,p+1) for j in range((2*m-1-r)//2+1))

minimum={}
def check(S,d,M):
    G=border(S,d)
    L=averages(S,d)
    eq=radial(S,d)
    A=S
    for m in range(2,M+1):
        A=power_step(A,G,d)
        bound=sum(coeff(d,k,m)*L[k-1] for k in range(1,d+1))
        assert (len(A)<=bound and (len(A)==bound)==eq),(S,d,m,len(A),bound,eq)
        if not eq:
            gap = bound-len(A)
            assert gap>=least(d,m),(d,m,S,gap,least(d,m))
            minimum[m]=min(minimum.get(m,gap),gap)
    return eq

def downsets(d,w):
    pts=sorted(product(range(w),repeat=d),key=sum)
    preds=[[z[:i]+(z[i]-1,)+z[i+1:] for i in range(d) if z[i]] for z in pts]
    def rec(index,S):
        if index==len(pts):
            if S: yield S
            return
        yield from rec(index+1,S)
        if all(a in S for a in preds[index]):
            yield from rec(index+1,S|{pts[index]})
    yield from rec(0,set())
for d,w,M in [(1,5,5),(2,5,4),(3,3,3),(4,2,3),(5,2,2)]:
    count=eq=0
    minimum.clear()
    for S in downsets(d,w):
        eq+=int(check(S,d,M))
        count+=1
    print(f"d={d}, box side={w}, powers 2..{M}: {count} ideals, {eq} with equality")
    for m,delta in minimum.items():
        print(f"m={m} least positive gap in box {delta}, universal bound {least(d,m)}")
def C(d,m):
    return coeff(d,d-1,m)+sum(j*coeff(d,d-j,m) for j in range(2,d-1,2))
assert [C(6,2),C(6,3),C(7,2)]==[-32,-23,-32]
for m in range(1,101):
    assert 6*C(4,m)==-m*m*(m-1)*(2*m+11)
    assert 2*C(5,m)==m**3*(m-1)*(m-7)
    assert all(C(d,m)<=0 for d in range(2,5))
print("Numerical criterion for products checked.")
