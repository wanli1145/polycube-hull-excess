"""Compare the full list emitted by corners.cpp with an incremental site hull."""
import sys
from functools import lru_cache
from itertools import combinations_with_replacement,product
from collections import Counter
from operator import itemgetter

# A planar center hull: shoelace sums along the two monotone chains.
def det2(p,q):return p[0]*q[1]-p[1]*q[0]
def minus(u,v):return tuple(a-b for a,b in zip(u,v))
def chain(p):
    L=[]
    for x,y in p:
        while len(L)>=2:
            a,b=L[-2]; c,d=L[-1]
            if (c-a)*(y-b)-(d-b)*(x-a)>0:break
            L.pop()
        L.append((x,y))
    return sum(det2(a,b) for a,b in zip(L,L[1:]))
def area2(X):
    L=sorted(set(X))
    return chain(L)+chain(reversed(L))
def cross(a,b):
    x,y,z=a;l,m,n=b
    return (y*n-z*m,z*l-x*n,x*m-y*l)
def dot(a,b):return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def det(a,b,c):return dot(a,cross(b,c))
def vol6(X):
    # Incremental hull of cell origins with oriented triangulated boundary.
    a,b=X[0:2]
    c=next(u for u in X if any(cross(minus(b,a),minus(u,a))))
    d=next(u for u in X if det(minus(b,a),minus(c,a),minus(u,a)))
    if det(minus(b,a),minus(c,a),minus(d,a))<0:c,d=d,c
    F=[(a,c,b),(a,b,d),(b,c,d),(c,a,d)]
    for p in X:
        G=[]; E=set()
        for i,j,k in F:
            if det(minus(j,i),minus(k,i),minus(p,i))<=0:G.append((i,j,k))
            else:
                for u,v in ((i,j),(j,k),(k,i)):
                    if (v,u) in E:E.remove((v,u))
                    else:E.add((u,v))
        F=G+[(u,v,p) for u,v in E]
    return sum(det(i,j,k) for i,j,k in F)
def excess(X,s):
    a,b,c=s
    v=vol6(sorted(X))
    assert v==vol6(sorted(X,reverse=True))
    return v + 3*sum(area2(map(itemgetter(i,j),X)) for i,j in ((0,1),(0,2),(1,2))) + 6*(a+b+c-2-len(X))

@lru_cache(None)
def lookup(w,h):
    grid=[(x,y) for y in range(h) for x in range(w)]
    cost=[999]*(1<<(w*h));groups=[[] for _ in range(4)]
    for m in range(1,len(cost)):
        P=[p for i,p in enumerate(grid) if (m>>i)&1]
        x,y=zip(*P); dx=max(x)-min(x)+1;dy=max(y)-min(y)+1
        k=area2(P)+2*(dx+dy-1-len(P))+(dx!=w)+(dy!=h)
        assert k>=0 and ((k==0)==(len(P)==w*h))
        cost[m]=k
        if k<4:groups[k].append(m)
    return cost,groups

def enum(s):
    a,b,c=s; A,B,C=a*b,a*c,b*c
    _,group=lookup(a,b)
    cx,_=lookup(b,c);cy,_=lookup(a,c)
    masks={}
    for m in sum(group,[]):
        T=[(q%a,q//a) for q in range(A) if m&(1<<q)]
        masks[m]=([sum(1<<j for i,j in T if i==x) for x in range(a)],[sum(1<<i for i,j in T if j==y) for y in range(b)])
    for costs in product(range(4),repeat=c):
        if sum(costs)>3 or costs.count(0)>1:continue
        for rows in product(*(group[v] for v in costs)):
            N=sum(r.bit_count() for r in rows); H=a*b*c-N
            if H<3 or N<4:continue
            Xc=[cx[sum(masks[r][0][x]<<(b*z) for z,r in enumerate(rows))] for x in range(a)]
            if sum(Xc)>3 or Xc.count(0)>1:continue
            Yc=[cy[sum(masks[r][1][y]<<(a*z) for z,r in enumerate(rows))] for y in range(b)]
            if sum(Yc)>3 or Yc.count(0)>1:continue
            F=Xc.count(0)+2*Yc.count(0)+4*costs.count(0)
            M=sum(r<<(A*z) for z,r in enumerate(rows))
            X={(x,y,z) for x,y,z in product(range(a),range(b),range(c)) if (M>>(x+a*y+A*z))&1}
            visited=set();front=[min(X)]
            while front:
                p=front.pop()
                if p in visited:continue
                visited.add(p)
                for q in X-visited:
                    if sum(abs(z) for z in minus(p,q))==1:front.append(q)
            if len(visited)==N:
                yield (excess(X,s),a,b,c,F,H,N,f'{M:016x}')

got=[t for s in combinations_with_replacement(range(2,5),3) for t in enum(s)]
print('hist:',sorted(Counter(x[0] for x in got).items()))
for k,n in sorted(Counter(x[:6] for x in got if x[0] in {10,11,13}).items()):print(k,n)
want=[tuple(map(int,row.split()[:7]))+(row.split()[7],) for row in sys.stdin]
assert sorted(got)==sorted(want)
print(len(got),'records match, including orientation, occupancy, m and all full-layer flags')
