/* Exhaustive count of maximum-hull-volume polycubes with exactly N cells, D = 3 or 4.
 *
 * Uses no statement about which shapes are maximal. Every polycube is generated once
 * up to translation (Redelmeier's algorithm) and its hull volume is computed exactly
 * in integers. Classes are counted without storing shapes: a class whose stabiliser
 * has order S contains (2^D D!)/S translation-distinct shapes, so the number of classes
 * is the sum of S over all maximisers, divided by 2^D D!.
 *
 * Compile with -DD=3 or -DD=4. Usage: enumerate N [part parts]
 * The work is split by 5-cell prefix. Output: shapes, best D!*volume, stabiliser sum.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef D
#define D 4
#endif
#if D == 3
#define CELLS (SIDE * SIDE * SIDE)
#define ORIGIN (12 * (1 + SIDE + SIDE * SIDE))
#define FACT 6
#elif D == 4
#define CELLS (SIDE * SIDE * SIDE * SIDE)
#define ORIGIN (12 * (1 + SIDE + SIDE * SIDE + SIDE * SIDE * SIDE))
#define FACT 24
#else
#error "D must be 3 or 4"
#endif
#define K 4     /* array bound; k never exceeds D */
#define MAXN 12
#define SIDE 25
#define SPLIT 5

static int target, part = 0, parts = 1;
static int cell[MAXN][K];
static unsigned char seen[CELLS];
static long long fixed_count, stab_sum, prefix_count;
static int best = -1;

/* k! times the volume of the hull of n integer points in dimension k */
static int nvol(int k, int n, int p[][K])
{
    int faces[512], nf = 0, idx[K], total = 0, a, i, m;
    if (k == 1) {
        int lo = p[0][0], hi = p[0][0];
        for (i = 1; i < n; i++) {
            if (p[i][0] < lo) lo = p[i][0];
            if (p[i][0] > hi) hi = p[i][0];
        }
        return hi - lo;
    }
    if (n < k + 1) return 0;
    for (a = 0; a < k; a++) idx[a] = a + 1;     /* facets missing point 0 */
    for (;;) {
        int e[K - 1][K], nm[K], level = 0, above = 0, below = 0, face = 0, h = 0, axis;
        const int *o = p[idx[0]];
        for (i = 1; i < k; i++)
            for (a = 0; a < k; a++) e[i - 1][a] = p[idx[i]][a] - o[a];
        if (k == 2) {
            nm[0] = e[0][1]; nm[1] = -e[0][0];
        } else if (k == 3) {
            nm[0] = e[0][1] * e[1][2] - e[0][2] * e[1][1];
            nm[1] = e[0][2] * e[1][0] - e[0][0] * e[1][2];
            nm[2] = e[0][0] * e[1][1] - e[0][1] * e[1][0];
        } else {
            for (a = 0; a < 4; a++) {
                int x = a == 0 ? 1 : 0, y = a <= 1 ? 2 : 1, z = a <= 2 ? 3 : 2;
                int det = e[0][x] * (e[1][y] * e[2][z] - e[1][z] * e[2][y])
                        - e[0][y] * (e[1][x] * e[2][z] - e[1][z] * e[2][x])
                        + e[0][z] * (e[1][x] * e[2][y] - e[1][y] * e[2][x]);
                nm[a] = a & 1 ? -det : det;
            }
        }
        for (axis = 0; axis < k && !nm[axis]; axis++) ;
        if (axis < k) {
            for (a = 0; a < k; a++) level += nm[a] * o[a];
            for (m = 0; m < n; m++) {
                int s = -level;
                for (a = 0; a < k; a++) s += nm[a] * p[m][a];
                if (m == 0) { h = s; if (!s) break; }
                if (s > 0) above = 1; else if (s < 0) below = 1; else face |= 1 << m;
                if (above && below) break;
            }
            if (h && !(above && below)) {
                for (i = 0; i < nf && faces[i] != face; i++) ;
                if (i == nf) {
                    int q[MAXN][K], c = 0, b;
                    if (nf == 512) { fprintf(stderr, "too many facets\n"); exit(1); }
                    faces[nf++] = face;
                    for (m = 0; m < n; m++)
                        if (face >> m & 1) {
                            for (a = 0, b = 0; a < k; a++)
                                if (a != axis) q[c][b++] = p[m][a];
                            c++;
                        }
                    b = abs(h) * nvol(k - 1, c, q);
                    if (b % abs(nm[axis])) { fprintf(stderr, "inexact\n"); exit(1); }
                    total += b / abs(nm[axis]);
                }
            }
        }
        for (i = k - 1; i >= 0 && idx[i] == n - k + i; i--) ;
        if (i < 0) break;
        for (idx[i]++, i++; i < k; i++) idx[i] = idx[i - 1] + 1;
    }
    return total;
}

/* D! times the volume of conv(cells) + unit cube = sum over axis subsets J of
 * (D!/|J|!) * normalised volume of the projection of conv(cells) to J */
static int volume(int n)
{
    static const int factorial[5] = {1, 1, 2, 6, 24};
    int total = FACT, set;
    for (set = 1; set < 1 << D; set++) {
        int p[MAXN][K], m = 0, i, j, a, k = 0;
        for (i = 0; i < n; i++) {               /* project, dropping repeats */
            for (a = 0, k = 0; a < D; a++) if (set >> a & 1) p[m][k++] = cell[i][a];
            for (j = 0; j < m; j++) {
                for (a = 0; a < k && p[j][a] == p[m][a]; a++) ;
                if (a == k) break;
            }
            if (j == m) m++;
        }
        total += FACT / factorial[k] * nvol(k, m, p);
    }
    return total;
}

/* number of signed axis permutations mapping the shape to a translate of itself */
static int stabiliser(int n)
{
    int low[D], high[D], count = 0, s, i, j, a, code, codes = 1;
    for (a = 0; a < D; a++) {
        codes *= D;
        low[a] = high[a] = cell[0][a];
        for (i = 1; i < n; i++) {
            if (cell[i][a] < low[a]) low[a] = cell[i][a];
            if (cell[i][a] > high[a]) high[a] = cell[i][a];
        }
    }
    for (code = 0; code < codes; code++) {      /* base-D digits; keep permutations */
        int q[D], used = 0, c = code;
        for (a = 0; a < D; a++, c /= D) used |= 1 << (q[a] = c % D);
        if (used != (1 << D) - 1) continue;
        for (s = 0; s < 1 << D; s++) {
            for (i = 0; i < n; i++) {
                int t[D];
                for (a = 0; a < D; a++)
                    t[a] = low[a] + ((s >> a & 1) ? high[q[a]] - cell[i][q[a]]
                                                  : cell[i][q[a]] - low[q[a]]);
                for (j = 0; j < n && memcmp(t, cell[j], sizeof t); j++) ;
                if (j == n) break;
            }
            if (i == n) count++;
        }
    }
    return count;
}

static void grow(const int *untried, int count, int size)
{
    static const int step[8] = {1, -1, SIDE, -SIDE, SIDE * SIDE, -SIDE * SIDE,
                                SIDE * SIDE * SIDE, -SIDE * SIDE * SIDE};
    int list[2 * D * MAXN];
    memcpy(list, untried, count * sizeof(int));
    while (count) {
        int at = list[--count], added[2 * D], na = 0, i, a, v = at;
        for (a = 0; a < D; a++, v /= SIDE) cell[size][a] = v % SIDE - 12;
        if (size + 1 == SPLIT && target > SPLIT && prefix_count++ % parts != part) continue;
        if (size + 1 == target) {
            fixed_count++;
            v = volume(target);
            if (v > best) { best = v; stab_sum = 0; }
            if (v == best) stab_sum += stabiliser(target);
            continue;
        }
        for (i = 0; i < 2 * D; i++) {
            int nb = at + step[i];
            if (nb > ORIGIN && !seen[nb]) {
                seen[nb] = 1;
                added[na] = nb;
                list[count + na++] = nb;
            }
        }
        grow(list, count + na, size + 1);
        for (i = 0; i < na; i++) seen[added[i]] = 0;
    }
}

int main(int argc, char **argv)
{
    int start[1] = {ORIGIN};
    target = argc > 1 ? atoi(argv[1]) : 8;
    if (argc > 3) { part = atoi(argv[2]); parts = atoi(argv[3]); }
    if (target < 1 || target > MAXN || parts < 1) return 2;
    if (target <= SPLIT && part) { printf("0 -1 0\n"); return 0; }
    seen[ORIGIN] = 1;
    grow(start, 1, 0);
    printf("%.0f %d %.0f\n", (double)fixed_count, best, (double)stab_sum);   /* all < 2^53 */
    return 0;
}
