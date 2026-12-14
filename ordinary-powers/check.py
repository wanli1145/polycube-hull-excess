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
def check(S,d,M):
    G=border(S,d)
    L=averages(S,d)
    eq=radial(S,d)
    A=S
    for m in range(2,M+1):
        A=power_step(A,G,d)
        bound=sum(coeff(d,k,m)*L[k-1] for k in range(1,d+1))
        assert (len(A)<=bound and (len(A)==bound)==eq),(S,d,m,len(A),bound,eq)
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
    for S in downsets(d,w):
        eq+=int(check(S,d,M))
        count+=1
    print(f"d={d}, box side={w}, powers 2..{M}: {count} ideals, {eq} with equality")
# Explicit example with two lower faces.
S={(i,0,0,0) for i in range(21)}|{(0,1,0,0),(0,0,1,0),(0,0,0,1)}
assert averages(S,4)==[21,22,23,24] and check(S,4,4)
assert len(power_step(S,border(S,4),4))==130
assert 2**4+19==24*24-36*23+14*22-21==35
assert 2**3+19==27 and 3**3+3**2+3+1+1==41
assert 24*24-36*23+16*22-2*21==58
assert 24*24-36*23+18*22-3*21==81
print("Two-face example: multiplicity 35, successive upper bounds 81 (strict), 58, 41, 35. Square length 130.")
# Composition follows from taking subsequences with the same coordinate order.
def alloc(u,b):
    v=[[0]*len(u) for _ in range(b)]
    t=0
    for i,n in enumerate(u):
        for _ in range(n):
            v[t%b][i]+=1
            t+=1
    return [tuple(z) for z in v]
N=0
for p in range(1,5):
    for u in product(range(5), repeat=p):
        for a,b in product(range(1,5), repeat=2):
            step=[v for z in alloc(u,b) for v in alloc(z,a)]
            assert sorted(step)==sorted(alloc(u,a*b))
            N+=1
print(N,"cyclic composition tests passed.")
assert [5**4+6*5**3+c*5**2+l*5 for c,l in [(9,3),(10,6),(11,6)]]==[1615,1655,1680]
for a in range(11):
    for b in range(a+1):
        assert (a+b)*(a-b)**2==2*(a**2-b**2)-(a+b)+(a+b)*(a-b-1)**2
        assert a**3+a*a*b+a*b*b+b**3==2*(a**3+b**3)-(a+b)*(a-b)**2
A=[21,1,0,0]
B=[1,0,0,0]
assert [min(A[j]+B[z-j] for j in range(z+1)) for z in range(4)]==[22,2,1,0]
assert (2*27+2+27+19)//3+1==35
print("Scalar polynomials, square identities and exact mixed pair checked.")
