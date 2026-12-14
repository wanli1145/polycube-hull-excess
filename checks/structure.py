"""Test the structural conclusions of DIRECT.md against independent labelled cores.

Read corners.cpp output on stdin. Expand every allowed axis by zero to four
copies. Equalities at arbitrary expansion lengths need the paper proof.
"""
from itertools import product
import sys


def check(shape, cells, m):
    n = len(cells)
    grid = set(product(*map(range, shape)))
    holes = grid - cells
    H = len(holes)
    if m == 10:
        assert n < 5 or H == 2
    if n < 7:
        return
    if m == 13:
        assert H in (4, 5)
        assert sorted(shape)[:2] == [2,2] if H == 4 else 2 in shape and 3 in shape
    if m == 11:
        assert H in (2,3,4)
        if H == 3:
            assert 2 in shape
        if H == 4:
            # All holes lie on one end of a 2 by 3 face. Delete that end
            # to leave a box. The cap is a domino in the longer direction.
            for i, length in enumerate(shape):
                other = [j for j in range(3) if j != i]
                if sorted(shape[j] for j in other) != [2,3]:
                    continue
                if not any(all(p[i] == z for p in holes) for z in (0, length-1)):
                    continue
                j = next(j for j in other if shape[j] == 3)
                z = next(iter(holes))[i]
                p, q = [p for p in cells if p[i] == z]
                if abs(p[j]-q[j]) == 1 and p[3-i-j] == q[3-i-j]:
                    return
            raise AssertionError((shape, holes))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    total = raw = 0
    for line in sys.stdin:
        fields = line.split()
        m, a, b, c, flags, H, n = map(int, fields[:7])
        if m not in (10,11,13):
            continue
        raw += 1
        bits = int(fields[7],16)
        shape = a,b,c
        holes = {p for p in product(*map(range, shape))
                 if not (bits >> (p[0]+a*p[1]+a*b*p[2])) & 1}
        assert len(holes) == H and a*b*c-H == n
        fixed = [set(p[i] for p in holes) for i in range(3)]
        runs = [set(range(shape[i]))-fixed[i] for i in range(3)]
        assert all(len(s) <= 1 for s in runs)
        assert sum(len(s)<<i for i,s in enumerate(runs)) == flags
        for t in product(*(range(5 if r else 1) for r in runs)):
            sides = tuple(shape[i]+t[i] for i in range(3))
            missing = {tuple(x+(t[i] if runs[i] and min(runs[i]) < x else 0)
                             for i,x in enumerate(p)) for p in holes}
            check(sides, set(product(*map(range, sides)))-missing, m)
            total += 1
    assert raw == 208
    print(raw, 'labelled target cores,', total, 'instances including expansions passed')
