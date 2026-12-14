"""Exact check of the small boxes in the proof. Run with python3, without -O."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product, permutations
from staircase import measure

def connected(cells):
    stack = [min(cells)]
    seen = set(stack)
    while stack:
        p = stack.pop()
        for i in range(3):
            for step in (-1, 1):
                q = p[:i] + (p[i]+step,) + p[i+1:]
                if q in cells and q not in seen:
                    seen.add(q)
                    stack.append(q)
    return seen == cells

def images(holes, shape):
    for perm in permutations(range(3)):
        if tuple(shape[j] for j in perm) != shape:
            continue
        for flip in product((0, 1), repeat=3):
            yield frozenset(tuple(shape[i]-1-p[j] if flip[i] else p[j]
                                  for i, j in enumerate(perm)) for p in holes)

def check(shape):
    box = set(product(*map(range, shape)))
    # Pad the support of the missing cells to two coordinates in each axis.
    choices = [list(combinations(range(d), 2)) for d in shape]
    candidates = set()
    for support in product(*choices):
        small = list(product(*support))
        for k in range(2, 9):
            candidates.update(frozenset(g) for g in combinations(small, k))
    checked = set()
    cnt = Counter()
    for holes in sorted(candidates, key=lambda g: sorted(g)):
        if holes in checked:
            continue
        orbit = set(images(holes, shape))
        assert orbit <= candidates
        checked.update(orbit)
        cells = box - holes
        if len(cells) < 5 or any(len({p[i] for p in cells}) != size
                                for i, size in enumerate(shape)) or not connected(cells):
            continue
        d, h = measure(cells)
        assert h == len(holes) and (6*d).denominator == 1
        cnt["orbits"] += 1
        cnt["labelled"] += len(orbit)
        if 6*d == 10:
            cnt["target"] += 1
            assert h == 2, (shape, sorted(cells), d, h)
    assert checked == candidates
    return cnt

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for shape in combinations_with_replacement((2, 3), 3):
        stats = check(shape)
        print(shape, "labelled", stats["labelled"], "orbits", stats["orbits"],
              "m10_orbits", stats["target"], "exceptions", 0, flush=True)
