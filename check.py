"""Exact checks for the finite parts of Lemma 6.1 in paper/sums.tex. They repeat the counts in the text
and test the classification on small integers. They are not needed for the proof."""
from functools import reduce
from itertools import combinations_with_replacement, product
from math import gcd


def ties(a):
    """Number of 3-colourings of a in which all colours have the same sum."""
    if sum(a) % 3:
        return 0
    s, d = sum(a) // 3, {(0, 0): 1}
    for w in a:
        e = {}
        for (u, v), c in d.items():
            for key in ((u + w, v), (u, v + w), (u, v)):
                e[key] = e.get(key, 0) + c
        d = e
    return d.get((s, s), 0)


def positive(a):
    """3^m P(X > 0) for X = sum a_i (B_i - 1/3)."""
    d = {0: 1}
    for w in a:
        e = {}
        for s, c in d.items():
            e[s] = e.get(s, 0) + 2 * c
            e[s + w] = e.get(s + w, 0) + c
        d = e
    return sum(c for s, c in d.items() if 3 * s > sum(a))


def collisions(a):
    d = {}
    for colours in product(range(3), repeat=len(a)):
        v = [0, 0, 0]
        for w, c in zip(a, colours):
            v[c] += w
        d[tuple(v)] = d.get(tuple(v), 0) + 1
    return sum(c * c for c in d.values())


def ones(l, m):
    return [1] * l + [-1] * (m - l)


assert max(collisions(a) for a in product(range(1, 9), repeat=2) if a[0] != a[1]) == 9
assert collisions((1, 1, 1)) == 93
assert max(collisions(a) for a in combinations_with_replacement(range(1, 9), 3) if len(set(a)) > 1) == 51
assert max(collisions(a) for a in combinations_with_replacement(range(1, 6), 4)) == 639

# all but one absolute value equal to 1, last entry e > 1
found = {(m, l, e): ties(ones(l, m - 1) + [e]) for m in (4, 5) for e in range(2, m) for l in range(m)
         if (2 * l - (m - 1) + e) % 3 == 0}
assert found == {(4, 2, 2): 6, (4, 0, 3): 3, (4, 3, 3): 0, (5, 1, 2): 21, (5, 4, 2): 18, (5, 2, 3): 6,
                 (5, 0, 4): 3, (5, 3, 4): 0}
# all absolute values equal
found = {(m, l): (ties(ones(l, m)), positive(ones(l, m))) for m in range(4, 8) for l in range(m + 1)
         if (2 * l - m) % 3 == 0}
assert {key: value[0] for key, value in found.items()} == {
    (4, 2): 15, (5, 1): 36, (5, 4): 36, (6, 0): 90, (6, 3): 93, (6, 6): 90, (7, 2): 240, (7, 5): 240}
assert [found[key][1] for key in ((4, 2), (5, 1), (5, 4), (6, 0), (6, 3), (6, 6))] == [24, 80, 75, 256, 242, 233]

# the classification for small integers
for m, box in ((1, 9), (2, 9), (3, 9), (4, 8), (5, 6), (6, 4)):
    values = [v for v in range(-box, box + 1) if v]
    small = {tuple(v // reduce(gcd, map(abs, a)) for v in a)
             for a in combinations_with_replacement(values, m) if 27 * positive(a) <= 8 * 3**m}
    expected = {1: set(), 2: {(-1, 1)}, 3: {(1, 1, 1), (-1, -1, -1)}, 4: {(-1, -1, 1, 1)}}.get(m, set())
    assert {a for a in small if not (m == 3 and sum(a) == 0)} == expected
    assert all(positive(a) == 8 for a in small if m == 3 and sum(a) == 0)
print("all checks passed")
