"""Reconstruct the coset matrix, checking the matching table and rank over Q."""
from collections import Counter
from itertools import permutations

POS = ("123645", "132456", "152346", "142635")
NEG = ("123546", "132645", "142356", "152436")
TABLE = {
    1: "123456 142635 152436 152634 162345 162435",
    2: "123546 132456 132546 132645 142536 152346",
    3: "123645 142356",
}


def neighbors(w):
    yield w
    for i in range(5):
        yield w[:i] + w[i:i+2][::-1] + w[i+2:]


def expand(terms):
    counts = Counter()
    for perm in neighbors("123456"):
        for term in terms:
            t = term.translate(str.maketrans("123456", perm))
            pairs = ["".join(sorted(t[j:j+2])) for j in (0, 2, 4)]
            counts["".join(sorted(pairs))] += 1
    return counts


def weight(w):
    def indicator(term):
        a, b, c, d, e, f = (w[int(i)-1] for i in term)
        return int(a == b and c == d and e == f)
    return sum(map(indicator, POS)) - sum(map(indicator, NEG))


def rank(rows):
    """Integer row operations preserving rank over the rationals."""
    from math import gcd
    a = [r[:] for r in rows]
    k = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[k] = a[k], a[pivot]
        for i in range(k+1, len(a)):
            if a[i][j]:
                b = [a[k][j]*x - a[i][j]*y for x, y in zip(a[i], a[k])]
                g = gcd(*b) or 1
                a[i] = [x//g for x in b]
        k += 1
    return k


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert expand(POS) == expand(NEG) == {
        t: n for n, terms in TABLE.items() for t in terms.split()
    }
    label = lambda g: tuple(i//2 for i in g)
    counts = Counter(label(g) for g in permutations(range(6)))
    assert len(counts) == 90 and set(counts.values()) == {8}
    words = sorted(counts)
    rows = {w: Counter(neighbors(w)) for w in words}
    for g in permutations(range(6)):
        assert Counter(map(label, neighbors(g))) == rows[label(g)]
    a = [[rows[w][x] for x in words] for w in words]
    assert all(sum(r) == 6 for r in a) and a[0][0] == 4
    assert a == list(map(list, zip(*a)))
    v = list(map(weight, words))
    assert weight((0, 0, 1, 2, 1, 2)) == -1
    assert all(sum(x*y for x, y in zip(r, v)) == 0 for r in a)
    assert rank(a) == 89
    print("720 representatives, 90 cosets, matching table verified, Mv = 0, rank 89")


if __name__ == "__main__":
    main()
