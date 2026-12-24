"""First program for the paper "Associative graph products: all open cases of Nowakowski and Rall except Vizing's conjecture".

Python 3.8 or later, no other packages. Run it with

    python3 verify.py

The last line has to be CONFIRMED. The program works from the definitions. It does not use any theorem of the paper.

  Part 1  numbers that Nowakowski and Rall print in their paper of 1996, to see that products and parameters are the same here
  Part 2  every entry with a question mark in their tables, for all pairs of graphs with 2, 3 or 4 vertices
  Part 3  every counterexample of the paper, and the one of Kuenzel and Rall for item 2 of the list

How it computes: a set of vertices is a number below 2^n, and a family of sets is a number with 2^n binary digits, one for each
set. So "all irredundant sets of a graph with 16 vertices" is one number with 65536 digits, and a few operations with such
numbers go through all sets at once. Nothing is sampled, except that complete colorings are found by random merging. They
are checked after they are found.
"""
import itertools
import random
import sys
import time


def need(condition, text):
    if not condition:
        print('ERROR: ' + text)
        sys.exit(1)


# ---------------------------------------------------------------- graphs
# A graph with the vertices 0, ..., n-1 is a list g, and g[v] is the set (as a number) of the neighbors of v.

def graph(n, edges):
    g = [0] * n
    for a, b in edges:
        g[a] |= 1 << b
        g[b] |= 1 << a
    return g


def complete(n):
    return graph(n, itertools.combinations(range(n), 2))


def path(n):
    return graph(n, [(i, i + 1) for i in range(n - 1)])


def cycle(n):
    return graph(n, [(i, (i + 1) % n) for i in range(n)])


def matching(n):
    return graph(2 * n, [(2 * i, 2 * i + 1) for i in range(n)])


def multipartite(*parts):
    part = [i for i, size in enumerate(parts) for _ in range(size)]
    return graph(len(part), [(a, b) for a, b in itertools.combinations(range(len(part)), 2) if part[a] != part[b]])


def small_graphs(n):
    """One graph for every isomorphism class of graphs with n vertices."""
    pairs = list(itertools.combinations(range(n), 2))
    place = {p: i for i, p in enumerate(pairs)}
    moved = [[place[tuple(sorted((q[a], q[b])))] for a, b in pairs] for q in itertools.permutations(range(n))]
    seen, found = set(), []
    for code in range(1 << len(pairs)):
        if code not in seen:
            edges = [i for i in range(len(pairs)) if code >> i & 1]
            found.append(graph(n, [pairs[i] for i in edges]))
            seen.update(sum(1 << m[i] for i in edges) for m in moved)
    return found


def name(g):
    edges = ['%d%d' % (a, b) for a in range(len(g)) for b in range(a + 1, len(g)) if g[a] >> b & 1]
    return '%d vertices, edges %s' % (len(g), ' '.join(edges) or 'none')


# The products, as 3 by 3 matrices like in the paper of 1996. The rows belong to the first factor and the columns to the
# second one, in the order "adjacent, equal, neither". E means that the two vertices of the product are adjacent.
MATRIX = {
    'direct': ('ENN', 'N.N', 'NNN'), 'Cartesian': ('NEN', 'E.N', 'NNN'), 'strong': ('EEN', 'E.N', 'NNN'),
    'lexicographic': ('EEE', 'E.N', 'NNN'), 'symmetric difference': ('NEE', 'E.N', 'ENN'),
    'equivalence': ('EEN', 'E.N', 'NNE'), 'disjunction': ('EEE', 'E.N', 'ENN'),
    'co-Cartesian': ('EEE', 'E.N', 'ENE'), 'co-direct': ('EEE', 'E.E', 'EEN')}


def product(g, h, kind):
    """The vertex (a, x) of the product has the number a * len(h) + x."""
    matrix, n = MATRIX[kind], len(h)

    def relation(f, a, b):
        return 1 if a == b else 0 if f[a] >> b & 1 else 2

    return [sum(1 << (b * n + y) for b in range(len(g)) for y in range(n)
                if matrix[relation(g, a, b)][relation(h, x, y)] == 'E') for a in range(len(g)) for x in range(n)]


# ---------------------------------------------------------------- families of sets

class Families:
    def __init__(self, n):
        self.n, self.all = n, (1 << (1 << n)) - 1
        self.avoid = []                         # avoid[v]: all sets without v
        for v in range(n):
            f = (1 << (1 << v)) - 1
            for b in range(v + 1, n):
                f |= f << (1 << b)
            self.avoid.append(f)
        self.size = [1]                         # size[k]: all sets with k elements
        for b in range(n):
            old = self.size + [0]
            self.size = [old[k] | (old[k - 1] << (1 << b) if k else 0) for k in range(b + 2)]

    def inside(self, t):
        """All subsets of the set t."""
        f = 1
        for b in range(self.n):
            if t >> b & 1:
                f |= f << (1 << b)
        return f

    def minimal(self, f):
        """The members S of f such that S without v is not in f, for every v in S."""
        m = f
        for v in range(self.n):
            m &= self.all ^ ((f & self.avoid[v]) << (1 << v))
        return m

    def maximal(self, f):
        """The members S of f such that S with v is not in f, for every v outside S."""
        m = f
        for v in range(self.n):
            m &= self.all ^ ((f & (self.all ^ self.avoid[v])) >> (1 << v))
        return m

    def smallest(self, f):
        return min(k for k in range(self.n + 1) if f & self.size[k])

    def largest(self, f):
        return max(k for k in range(self.n + 1) if f & self.size[k])


def members(f):
    for i, byte in enumerate(f.to_bytes((f.bit_length() + 7) // 8, 'little')):
        if byte:
            for j in range(8):
                if byte >> j & 1:
                    yield 8 * i + j


FAMILIES = {}


class Sets:
    """The dominating, the irredundant and the independent sets of a graph, and the parameters that are defined by them."""
    def __init__(self, g):
        n = len(g)
        self.s = s = FAMILIES.setdefault(n, None) or Families(n)
        FAMILIES[n] = s
        self.g, self.full = g, (1 << n) - 1
        self.closed = [g[v] | 1 << v for v in range(n)]
        self.miss = [s.inside(self.full & ~self.closed[v]) for v in range(n)]   # miss[v]: all sets that do not meet N[v]
        self.value = {}

    def dominating(self):
        f = self.s.all
        for m in self.miss:
            f &= self.s.all ^ m
        return f

    def irredundant(self):
        f = self.s.all
        for d in range(self.s.n):
            fine = self.s.avoid[d]              # d is not in the set, or some N[w] meets the set in d only
            for w in range(self.s.n):
                if self.closed[d] >> w & 1:
                    fine |= self.miss[w] << (1 << d)
            f &= fine
        return f

    def independent(self):
        f = self.s.all
        for u in range(self.s.n):
            for v in range(u):
                if self.g[u] >> v & 1:
                    f &= self.s.avoid[u] | self.s.avoid[v]
        return f

    def indivisible(self):
        """The dominating sets that are not the union of two disjoint dominating sets."""
        dom = self.dominating()
        split = 0
        for a in members(self.s.minimal(dom)):  # all sets a + b with a dominating set b that is disjoint from a
            split |= (dom & self.s.inside(self.full & ~a)) << a
        return dom & (self.s.all ^ split)

    def compute(self, p):
        s = self.s
        if p == 'gamma':
            return s.smallest(self.dominating())
        if p == 'Gamma':
            return s.largest(s.minimal(self.dominating()))
        if p == 'i':
            return s.smallest(self.independent() & self.dominating())
        if p == 'IR':
            return s.largest(self.irredundant())
        if p == 'ir':
            return s.smallest(s.maximal(self.irredundant()))
        if p == 'chi':                          # colorable: all sets that are the union of k independent sets
            ind = self.independent()
            top = list(members(s.maximal(ind)))
            colorable, k = ind, 1
            while not colorable >> self.full & 1:
                new = 0
                for t in top:
                    f = colorable & s.inside(self.full & ~t)
                    for b in range(s.n):
                        if t >> b & 1:
                            f |= f << (1 << b)
                    new |= f
                colorable, k = new, k + 1
            return k
        if p == 'ad':
            good = self.indivisible()
            if good >> self.full & 1:
                return 1
            mirror = int(bin(good)[2:].zfill(1 << s.n)[::-1], 2)        # the complements of the members
            if good & mirror:
                return 2
            parts = list(members(good))         # unions: all sets that are the union of k disjoint indivisible dominating sets
            unions, k = good, 1
            while not unions >> self.full & 1:
                new = 0
                for a in parts:
                    new |= (unions & s.inside(self.full & ~a)) << a
                unions, k = new, k + 1
            return k
        if p == 'psi':
            return achromatic(self.g)
        raise ValueError(p)

    def __getitem__(self, p):
        if p not in self.value:
            self.value[p] = self.compute(p)
        return self.value[p]


def is_complete_coloring(g, classes):
    if sum(classes) != (1 << len(g)) - 1 or any(a & b for a, b in itertools.combinations(classes, 2)):
        return False
    around = []
    for c in classes:
        r = 0
        for v in range(len(g)):
            if c >> v & 1:
                r |= g[v]
        around.append(r)
    return all(c and not c & r for c, r in zip(classes, around)) and \
        all(around[i] & classes[j] for i in range(len(classes)) for j in range(i))


def achromatic(g):
    """All partitions into independent sets. Only for small graphs."""
    best = 0

    def go(v, classes):
        nonlocal best
        if v == len(g):
            if len(classes) > best and is_complete_coloring(g, classes):
                best = len(classes)
            return
        for i, c in enumerate(classes):
            if not c & g[v]:
                go(v + 1, classes[:i] + [c | 1 << v] + classes[i + 1:])
        go(v + 1, classes + [1 << v])
    go(0, [])
    return best


def find_complete_coloring(g, wanted, tries, rng):
    """A complete coloring with at least the wanted number of classes. Two classes without an edge between them are merged at
    random until every two are joined. This can fail although there is one. It returns None then."""
    n = len(g)
    for _ in range(tries):
        classes, around = [1 << v for v in range(n)], list(g)
        while True:
            free = [(i, j) for i in range(len(classes)) for j in range(i) if not around[i] & classes[j]]
            if not free or len(classes) < wanted:
                break
            i, j = rng.choice(free)
            classes[j] |= classes.pop(i)
            around[j] |= around.pop(i)
        if len(classes) >= wanted:
            need(is_complete_coloring(g, classes), 'complete coloring')
            return classes
    return None


# ---------------------------------------------------------------- part 1

K2, K3, P3, P4, C4, C5, E2 = complete(2), complete(3), path(3), path(4), cycle(4), cycle(5), graph(2, [])
G2 = graph(3, [(0, 1)])                                                                 # names as in Figure 3 of the paper of 1996
G3 = graph(7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6), (3, 6)])
G5 = graph(6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)])
PRINTED = [
    ('ir', 'strong', C4, C4, 3), ('ir', 'lexicographic', C4, C4, 2), ('ir', 'symmetric difference', C4, C4, 2),
    ('ir', 'disjunction', C4, C4, 2), ('ir', 'co-Cartesian', C4, C4, 2), ('ir', 'co-direct', C4, C4, 2),
    ('ir', 'direct', K3, K3, 3), ('ir', 'Cartesian', K3, K3, 3), ('ir', 'symmetric difference', P3, P3, 2),
    ('ir', 'strong', G3, P3, 3), ('ir', 'lexicographic', G3, P3, 3),
    ('i', 'symmetric difference', C5, G2, 3), ('i', 'equivalence', E2, E2, 2), ('i', 'co-Cartesian', E2, E2, 2),
    ('i', 'co-direct', C4, C4, 2), ('i', 'direct', P3, P3, 3), ('i', 'Cartesian', P3, K2, 2),
    ('i', 'symmetric difference', P3, P3, 4), ('gamma', 'symmetric difference', G2, C4, 2), ('gamma', 'direct', P3, P3, 3),
    ('Gamma', 'equivalence', P3, P4, 3), ('Gamma', 'disjunction', G5, P3, 4),
    ('IR', 'lexicographic', G5, P3, 4), ('IR', 'disjunction', G5, P3, 4), ('IR', 'equivalence', P3, P3, 3),
    ('IR', 'co-Cartesian', C4, C4, 2), ('IR', 'co-direct', P3, P3, 2), ('IR', 'direct', K2, K2, 2),
    ('IR', 'Cartesian', K2, K2, 2), ('IR', 'symmetric difference', P3, P3, 5), ('chi', 'co-direct', P3, P3, 7),
    ('psi', 'direct', K2, K2, 2), ('psi', 'Cartesian', K2, K2, 2), ('psi', 'symmetric difference', K2, K2, 2),
    ('ad', 'direct', K2, P3, 2), ('ad', 'Cartesian', K2, P3, 2), ('ad', 'strong', K2, P3, 2),
    ('ad', 'lexicographic', K2, P3, 3), ('ad', 'symmetric difference', K2, P3, 2), ('ad', 'equivalence', K2, P3, 2),
    ('ad', 'disjunction', K2, P3, 3), ('ad', 'co-Cartesian', K2, P3, 3), ('ad', 'equivalence', E2, E2, 2),
    ('ad', 'co-Cartesian', E2, E2, 2)]


def part1():
    for p, kind, g, h, number in PRINTED:
        value = Sets(product(g, h, kind))[p]
        need(value == number, 'the paper of 1996 has %s = %d for the %s product of (%s) and (%s), here it is %d'
             % (p, number, kind, name(g), name(h), value))
    print('Part 1: %d numbers printed in the paper of 1996 (pages 64 to 67) come out the same.' % len(PRINTED))
    value = Sets(product(G2, G2, 'co-direct'))['ad']
    print('        One comes out different: ad of the co-direct product of G_2 with itself is %d, not 2. It is still more than 1.' % value)
    need(value > 1, 'ad of the co-direct product of G_2 with itself')


# ---------------------------------------------------------------- part 2
# The 22 entries with a question mark: number in the list of 1996 (or none), parameter, sign, product, answer.
ENTRIES = [
    ('1', 'ir', '>=', 'Cartesian', 'false'), ('2', 'i', '>=', 'direct', 'false'), ('3', 'gamma', '>=', 'Cartesian', 'open'),
    ('4', 'Gamma', '>=', 'direct', 'true'), ('4', 'Gamma', '>=', 'Cartesian', 'true'),
    ('5', 'IR', '<=', 'disjunction', 'true'), ('5', 'IR', '<=', 'co-direct', 'true'),
    ('6', 'chi', '>=', 'co-Cartesian', 'true'), ('6', 'chi', '>=', 'co-direct', 'true'),
    ('7', 'psi', '>=', 'equivalence', 'false'), ('7', 'psi', '>=', 'co-direct', 'true'),
    ('', 'Gamma', '>=', 'co-Cartesian', 'false'), ('', 'Gamma', '>=', 'co-direct', 'false'),
    ('', 'psi', '<=', 'symmetric difference', 'false'), ('', 'psi', '<=', 'disjunction', 'false'),
    ('', 'ad', '>=', 'co-direct', 'false'), ('', 'ad', '<=', 'lexicographic', 'false'),
    ('', 'ad', '<=', 'symmetric difference', 'false'), ('', 'ad', '<=', 'disjunction', 'false'),
    ('', 'ad', '<=', 'direct', 'true'), ('', 'ad', '<=', 'Cartesian', 'true'), ('', 'ad', '<=', 'strong', 'true')]


def part2(largest):
    rng = random.Random(1996)
    factors = [Sets(g) for n in range(2, largest + 1) for g in small_graphs(n)]
    need([sum(len(f.g) == n for f in factors) for n in range(2, largest + 1)] == [2, 4, 11, 34, 156][:largest - 1], 'numbers of small graphs')
    pairs, failures, first = [0] * len(ENTRIES), [0] * len(ENTRIES), [''] * len(ENTRIES)
    more = 0
    for a, b in itertools.product(range(len(factors)), repeat=2):
        g, h = factors[a], factors[b]
        products = {}
        for e, (item, p, sign, kind, answer) in enumerate(ENTRIES):
            if a > b and kind != 'lexicographic':       # the other products do not depend on the order of the factors
                continue
            if kind not in products:
                products[kind] = Sets(product(g.g, h.g, kind))
            q, bound = products[kind], g[p] * h[p]
            pairs[e] += 1
            if p != 'psi':
                value = q[p]
                bad = value < bound if sign == '>=' else value > bound
            elif sign == '>=':                          # a complete coloring with psi(G) psi(H) classes shows that all is well
                found = find_complete_coloring(q.g, bound, 20000, rng)
                bad = found is None and achromatic(q.g) < bound
            else:                                       # one with more classes shows that the inequality fails
                found = find_complete_coloring(q.g, bound + 1, 1000, rng)
                value, bad = found and len(found), found is not None
            if bad:
                failures[e] += 1
                if not first[e]:
                    first[e] = '%s; %s: %d against %d' % (name(g.g), name(h.g), value, bound)
            elif kind == 'Cartesian' and p == 'ad':     # what the paper says about the Cartesian product is stronger
                need(q[p] == (1 if g[p] == h[p] == 1 else 2), 'ad of a Cartesian product')
                more += 1
    print('Part 2: the 22 entries with a question mark, for all pairs of graphs with 2 to %d vertices.' % largest)
    print('        item  inequality         product               answer   pairs  failures')
    for e, (item, p, sign, kind, answer) in enumerate(ENTRIES):
        print('        %-5s %-18s %-21s %-7s %6d %9d   %s' % (item or '-', '%s %s %s^2' % (p, sign, p), kind, answer, pairs[e], failures[e], first[e]))
        need(answer == 'false' or not failures[e], 'an entry that should be true fails')
    print('        For all %d Cartesian products ad is 2, or 1 if both factors have an isolated vertex.' % more)
    return {ENTRIES[e][1:4] for e in range(len(ENTRIES)) if failures[e]}


# ---------------------------------------------------------------- part 3

def corona(g):
    """A new vertex v + n is joined to v, for every vertex v."""
    n = len(g)
    return [g[v] | 1 << (v + n) for v in range(n)] + [1 << v for v in range(n)]


def is_maximal_irredundant(g, d):
    """From the definition, for graphs of any size."""
    n, closed = len(g), [g[v] | 1 << v for v in range(len(g))]

    def irredundant(s):
        once = twice = 0
        for v in range(n):
            if s >> v & 1:
                twice |= once & closed[v]
                once |= closed[v]
        return all(closed[v] & ~twice for v in range(n) if s >> v & 1)
    return irredundant(d) and not any(irredundant(d | 1 << v) for v in range(n) if not d >> v & 1)


def table_set(rows, table, m):
    """The vertices X = (a,b), R = (a,b'), C = (a',b), K = (a',b') of the cells of a table. The corona of a graph with n
    vertices has v' = v + n, so (a, x) has the number a * 2m + x if the second factor is the corona of a graph with m vertices."""
    n, d = len(rows), 0
    for a, r in enumerate(rows):
        entries = table[r].split()
        need(len(entries) == m, 'length of a row')
        for b, letters in enumerate(entries):
            for c in letters.replace('.', ''):
                first, second = a + (n if c in 'CK' else 0), b + (m if c in 'RK' else 0)
                d |= 1 << (first * 2 * m + second)
    return d


def named_graph(rows, edges):
    place = {r: i for i, r in enumerate(rows)}
    return graph(len(rows), [(place[a], place[b]) for a, b in edges])


def irredundance():
    rows = 'pqryzst'
    edges = 'pq pr qr yp yr zq zr yz st sp sq sr sy sz tp tq tr ty tz'.split()
    table = {'p': 'RC . C .', 'q': '. RC . C', 'r': '. . RC RC', 'y': 'R C R K', 'z': 'C R K R', 's': 'X X X X', 't': 'X X X X'}
    g, h = corona(named_graph(rows, edges)), corona(cycle(4))
    fg, fh = Sets(g), Sets(h)
    need((len(g), fg['ir'], fg['IR'], len(h), fh['ir'], fh['IR']) == (14, 7, 7, 8, 4, 4), 'ir and IR of the two coronas')
    d = table_set(rows, table, 4)
    need(bin(d).count('1') == 26 and is_maximal_irredundant(product(g, h, 'Cartesian'), d), 'the set with 26 vertices')
    print('        ir: factors with 14 and 8 vertices, ir = 7 and 4, a maximal irredundant set with 26 < 28 vertices in the Cartesian product')
    for k in range(1, 7):
        u, v = ['u%d' % i for i in range(k)], ['v%d' % i for i in range(k)]
        rows = u + v + ['y', 'z', 's', 't']
        edges = list(itertools.combinations(u, 2)) + list(itertools.combinations(v, 2)) + list(zip(u, v)) + [('s', 't')]
        edges += [('y', a) for a in u] + [('z', a) for a in v] + [(c, a) for c in 'st' for a in rows[:-2]]
        table = {'y': 'R RC K K RC R', 'z': 'K RC R R RC K', 's': 'X X X X X X', 't': 'X X X X X X'}
        for a in u:
            table[a] = 'RC . . . . RC'
        for a in v:
            table[a] = '. . RC RC . .'
        g, h = corona(named_graph(rows, edges)), corona(cycle(6))
        if k <= 3:
            fg = Sets(g)
            need(fg['ir'] == fg['IR'] == 2 * k + 4, 'ir of the corona')
        d = table_set(rows, table, 6)
        need(bin(d).count('1') == 8 * k + 28 and is_maximal_irredundant(product(g, h, 'Cartesian'), d), 'the family, k = %d' % k)
        print('            family, k = %d: %d and 12 vertices, a maximal irredundant set with %d vertices, ir ir = %d' % (k, len(g), 8 * k + 28, 12 * k + 24))
    fh = Sets(corona(cycle(6)))
    need(fh['ir'] == fh['IR'] == 6, 'ir of the corona of the 6-cycle')


def special_graph(types):
    """The graph in Section 6: vertex 0 is b_0, then come the vertices of S_0 with the given types, then a_1^0, a_1^1, a_2^0, ..."""
    p, s = len(types[0]), len(types) + 1
    edges = list(itertools.combinations(range(s), 2)) + [(0, s + i) for i in range(2 * p)]
    edges += [(b + 1, s + 2 * i + t[i]) for b, t in enumerate(types) for i in range(p)]
    edges += [(s + 2 * i + e, s + 2 * n + 1 - e) for i in range(p) for n in range(i + 1, p) for e in (0, 1)]
    return graph(s + 2 * p, edges), s


def equivalence():
    """Corollary 6.3. The product has 2209 vertices, so psi is not computed. The program checks the complete coloring of the
    factor and the two facts on which the upper bound for the product rests. They are counted from the definitions."""
    types = [t for t in itertools.product((0, 1), repeat=3) for _ in range(5)]
    g, s = special_graph(types)
    n, matrix = len(g), MATRIX['equivalence']
    need(is_complete_coloring(g, [1 << b for b in range(s)] + [3 << (s + 2 * i) for i in range(3)]), 'complete coloring with 44 classes')

    def adjacent(u, v):
        r = [1 if a == b else 0 if g[a] >> b & 1 else 2 for a, b in zip(u, v)]
        return matrix[r[0]][r[1]] == 'E'
    clique = [(b, y) for b in range(s) for y in range(s)]
    need(all(adjacent(u, v) for u in clique[::41] + clique[:41] for v in clique if u != v), 'the clique with s^2 vertices')
    need(all(matrix[i][j] == 'E' for i, j in ((0, 0), (0, 1), (1, 0))) and all(g[b] >> y & 1 for b, y in clique if b != y), 'the clique')
    light = [(a, x) for a in range(s, n) for x in range(s, n)]                                      # weight 0
    half = [(b, x) for b in range(1, s) for x in range(s, n)] + [(a, y) for a in range(s, n) for y in range(1, s)]
    full = [(0, x) for x in range(s, n)] + [(a, 0) for a in range(s, n)]                            # weight 1
    outside = len(light) + len(half) + len(full)
    need((outside, len(clique)) == (528, 1681) and len(half) + 2 * len(full) == 2 * 252, 'numbers and weights')
    # missed[u]: the vertices of the clique that are not adjacent to u; apart[u]: the vertices of weight 0 that are not adjacent to u
    missed = {u: sum(1 << i for i, v in enumerate(clique) if not adjacent(u, v)) for u in light + half + full}
    apart = {u: sum(1 << i for i, v in enumerate(light) if v != u and not adjacent(u, v)) for u in light + half}
    one = min(bin(m).count('1') for m in missed.values())
    count, more = 0, len(clique)

    def go(chosen, common, first):              # all independent sets of weight less than 1 with the chosen vertices of weight 0
        nonlocal count, more
        found = [common & missed[u] for u in half if not chosen & ~apart[u]]
        for i in range(first, len(light)):
            if not chosen & ~apart[light[i]]:
                found.append(common & missed[light[i]])
                go(chosen | 1 << i, common & missed[light[i]], i + 1)
        count += len(found)
        if chosen:
            more = min([more] + [bin(m).count('1') for m in found])
    go(0, (1 << len(clique)) - 1, 0)
    need(one == 820 and more == 20 and count == 79560, 'Lemma 6.1 for this graph')
    # psi of the product is at most 1681 plus the number N of the classes outside the clique. No class has only one vertex, because
    # 820 > 528. If all classes have weight 1 or more, then N <= 252. If not, then 2 N <= 528 - 20.
    bound = len(clique) + max(252, (outside - more) // 2)
    need(bound == 1935 < 44 ** 2, 'the bound')
    print('        psi: a graph with 47 vertices and psi >= 44; its equivalence product with itself has psi <= 1681 + 254 = %d < 44^2 = %d' % (bound, 44 ** 2))
    print('             (%d independent sets of weight less than 1; they miss at least 20 vertices of the clique, single vertices miss 820)' % count)


def is_indivisible_dominating_by_one_vertex(g, d):
    """True if d is dominating and some N[z] contains exactly one element of d. Then d does not split into two dominating sets."""
    numbers = [bin(d & (g[z] | 1 << z)).count('1') for z in range(len(g))]
    return min(numbers) == 1


def others():
    # Gamma, two isolated vertices twice
    e2 = Sets(E2)
    for kind in ('co-Cartesian', 'co-direct'):
        need(e2['Gamma'] == 2 and Sets(product(E2, E2, kind))['Gamma'] == 2, 'Gamma')
    print('        Gamma: 2K_1 and 2K_1 have Gamma = 2, and so have their co-Cartesian and their co-direct product: 2 < 4')
    # psi, 2K_1 and 2K_2
    m2 = matching(2)
    need(achromatic(E2) == 1 and achromatic(m2) == 2, 'psi of the factors')
    for kind in ('symmetric difference', 'disjunction'):
        need(achromatic(product(E2, m2, kind)) == 4, 'psi of the product')
    print('        psi: 1 for 2K_1 and 2 for 2K_2, but 4 for their symmetric difference and their disjunction')
    # ad, 3K_1 and K_4 - e
    e3, k4e = graph(3, []), multipartite(1, 1, 2)
    need(Sets(e3)['ad'] == 1 and Sets(k4e)['ad'] == 2 and Sets(multipartite(3, 3, 6))['ad'] == 3, 'ad of the factors and of K_{3,3,6}')
    for g, h, kind in ((k4e, e3, 'lexicographic'), (k4e, e3, 'symmetric difference'), (k4e, e3, 'disjunction')):
        need(Sets(product(g, h, kind))['ad'] == 3, 'ad of the product')
    print('        ad: 1 for 3K_1 and 2 for K_4 - e, but 3 for the lexicographic product, the symmetric difference and the disjunction')
    need(Sets(complete(4))['ad'] == 4 and Sets(product(k4e, complete(4), 'direct'))['ad'] == 3, 'the example in Question 12.3')
    print('        ad: 2 for K_4 - e and 4 for K_4, and 3 for their direct product (Question 12.3)')
    # ad, 3K_2 and 3K_2, co-direct product: a partition into three indivisible dominating sets
    m3 = matching(3)
    need(Sets(m3)['ad'] == 2, 'ad of 3K_2')
    p = product(m3, m3, 'co-direct')
    centers = [(2 * i) * 6 + 2 * i for i in range(3)]                   # one vertex in each of the blocks (1,1), (2,2), (3,3)
    common = (1 << 36) - 1
    for z in centers:
        common &= p[z] | 1 << z
    need(common == 0, 'the three vertices have a common closed neighbor')
    found = thin_partition(p, centers)
    need(len(found) <= 3 and sum(found) == (1 << 36) - 1 and all(is_indivisible_dominating_by_one_vertex(p, d) for d in found), 'partition for 3K_2')
    print('        ad: 2 for 3K_2, but the co-direct product of 3K_2 with itself has a partition into %d indivisible dominating sets: %d < 4' % (len(found), len(found)))
    # item 2, Kuenzel and Rall 2022, Section 5, with m = r = 3: i(X_3) = 5, i(K_{2,2,2}) = 2, and an independent dominating set with 8 vertices
    groups = {'A': range(4, 7), 'B': range(7, 10), 'C': range(10, 13), 'D': range(13, 16)}      # x_1, ..., x_4 are 0, ..., 3
    edges = [(0, 1), (2, 3)] + [(i, w) for i, s in enumerate(('AC', 'BD', 'AB', 'CD')) for c in s for w in groups[c]]
    x3, h = graph(16, edges), multipartite(2, 2, 2)
    p = product(x3, h, 'direct')
    s = sum(1 << (a * 6 + x) for a, x in [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3)])
    need(Sets(x3)['i'] == 5 and Sets(h)['i'] == 2, 'i of the factors')
    need(all(bool(s & (p[v] | 1 << v)) and not (s >> v & 1 and p[v] & s) for v in range(len(p))), 'independent dominating set')
    print('        i: the example of Kuenzel and Rall, i = 5 and 2, an independent dominating set with 8 < 10 vertices in the direct product')


def thin_partition(g, centers):
    """A partition into dominating sets D with one vertex z such that N[z] has only one element of D, by exchanges. If there is
    none with so few classes, this may not end. So the number of steps is limited, and the result is checked by the caller."""
    n, closed = len(g), [g[v] | 1 << v for v in range(len(g))]
    classes = [0] * len(centers)
    common = [v for v in range(n) if all(closed[z] >> v & 1 for z in centers)]
    for v in range(n):
        classes[common.index(v) if v in common else next(i for i, z in enumerate(centers) if not closed[z] >> v & 1)] |= 1 << v
    for _ in range(10000):
        classes = [c for c in classes if c]
        hole = next(((i, v) for i, c in enumerate(classes) for v in range(n) if not c & closed[v]), None)
        if hole is None:
            return classes
        i, v = hole
        j = next(j for j, c in enumerate(classes) if c >> v & 1)
        if classes[j] & g[v]:
            classes[j] ^= 1 << v
            classes[i] |= 1 << v
        else:
            classes[i] |= classes[j]
            classes[j] = 0
    need(False, 'no partition found')


def main():
    start = time.time()
    part1()
    failing = part2(4)
    print('Part 3: the counterexamples.')
    irredundance()
    equivalence()
    others()
    need({('Gamma', '>=', 'co-Cartesian'), ('Gamma', '>=', 'co-direct'), ('psi', '<=', 'symmetric difference'), ('psi', '<=', 'disjunction'),
          ('ad', '<=', 'lexicographic'), ('ad', '<=', 'symmetric difference'), ('ad', '<=', 'disjunction')} == failing, 'entries that fail for small graphs')
    print('Time: %.0f seconds.' % (time.time() - start))
    print('CONFIRMED')


if __name__ == '__main__':
    main()
