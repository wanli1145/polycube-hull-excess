"""Classify cores with small hull excess (standard library, exact integer arithmetic)."""
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter, defaultdict
from staircase import volume
from kernels import connected, images

def double_area(points):
    p = sorted(set(points))
    def half(seq):
        out = []
        for x,y in seq:
            while len(out) >= 2:
                a,b = out[-2]
                c,d = out[-1]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                out.pop()
            out.append((x,y))
        return out[:-1]
    hull = half(p) + half(reversed(p))
    return sum(a*d-b*c for (a,b),(c,d) in zip(hull, hull[1:]+hull[:1]))

@lru_cache(None)
def cost(a,b,mask):
    if not mask: return 100  # empty internal slices are forbidden
    cells = [(i,j) for i in range(a) for j in range(b) if mask>>(i*b+j)&1]
    x,y = zip(*cells)
    w,h = max(x)-min(x)+1, max(y)-min(y)+1
    # twice planar excess plus one per incomplete coordinate span
    d = double_area(cells) + 2*(w+h-1-len(cells)) + (w<a) + (h<b)
    assert d >= 0 and (d == 0) == (len(cells) == a*b)
    return d

def layer_options(a,b):
    out = defaultdict(list)
    for m in range(1,1<<(a*b)):
        d = cost(a,b,m)
        if d <= 3:
            out[d].append(m)
    return out

def stacks(options, c):
    # No two slices may be full after reduction. A positive cost is at least one.
    for costs in product(range(4), repeat=c):
        if sum(costs)>3 or costs.count(0)>1:
            continue
        for layers in product(*(options[d] for d in costs)):
            if all(x & y for x,y in zip(layers,layers[1:])):
                yield layers

def classify(shape):
    a,b,c = shape
    grid = set(product(*map(range,shape)))
    opts = layer_options(a,b)
    seen = set()
    tally = Counter()
    found = Counter()
    # For each axis and fixed position, encode a perpendicular layer as a bitmask.
    for layers in stacks(opts,c):
        tally["stacks"] += 1
        if sum(x.bit_count() for x in layers) < 4:
            continue
        xmask = [sum(((m >> (i*b)) & ((1<<b)-1)) << (z*b) for z,m in enumerate(layers))
                 for i in range(a)]
        if xmask.count((1<<(b*c))-1)>1 or sum(cost(c,b,m) for m in xmask)>3:
            continue
        ymask = [sum(((m >> (i*b+j)) & 1) << (z*a+i)
                     for z,m in enumerate(layers) for i in range(a)) for j in range(b)]
        if ymask.count((1<<(a*c))-1)>1 or sum(cost(c,a,m) for m in ymask)>3:
            continue
        cells = frozenset((i,j,k) for i,j,k in grid if (layers[k]>>(i*b+j))&1)
        holes = frozenset(grid-cells)
        if len(holes) < 3 or holes in seen or not connected(cells):
            continue
        orbit = set(images(holes,shape))
        seen.update(orbit)
        tally["orbits"] += 1
        tally["labelled"] += len(orbit)
        # Expand the hull of sites by the unit cube, using all projections.
        twice_proj = sum(double_area((p[i],p[j]) for p in cells)
                         for i,j in [(0,1),(0,2),(1,2)])
        m = 6*volume(cells) + 3*twice_proj + 6*(a+b+c-2-len(cells))
        assert m.denominator == 1
        m = int(m)
        if m in [10,11,13]:
            flexible = tuple(len({p[i] for p in holes}) < shape[i] for i in range(3))
            record = tuple(sorted(zip(shape, flexible)))
            found[(m,record,len(holes))] += 1
    return tally,found

if __name__ == "__main__":
    if not __debug__: raise SystemExit("Run without -O")
    total = Counter()
    cases = Counter()
    for box in combinations_with_replacement(range(2,5),3):
        tally,found = classify(box)
        print(box, tally["stacks"],tally["labelled"],tally["orbits"], flush=True)
        total.update(tally)
        cases.update(found)
    print(total)
    print("m  sides (+ means stretchable)  holes  orbits")
    for (m,record,h),count in sorted(cases.items()):
        print(m," ".join(str(d)+("+" if flexible else " ") for d,flexible in record),h,count)


    assert total == {"stacks": 93040, "labelled": 580, "orbits": 47}
    # A positive length may grow. A negative length must remain fixed.
    signed = {(m, tuple(d if grow else -d for d, grow in record), h): count
              for (m,record,h),count in cases.items()}
    assert signed == {
        (10, (-2,-2,-2), 4): 2,
        (11, (-2,-2,-2), 3): 1, (11, (-2,-2,3), 3): 1,
        (11, (-2,2,-3), 4): 1, (11, (-2,2,3), 3): 2,
        (11, (-2,3,3), 3): 1,
        (13, (-2,-2,-3), 5): 1, (13, (-2,-2,3), 4): 4,
        (13, (-2,2,-3), 5): 2,
    }
