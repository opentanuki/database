/* Flip-graph search for short tensor decompositions over F_2 and F_3.

   Usage: census-groups-32-flip p seconds seed target < input > output

   Input and output: a line "p n1 n2 n3 r" and then r lines "a b c", each a vector written as
   n digits in 0..p-1 without spaces, for a decomposition T = sum_i a_i (x) b_i (x) c_i.
   A flip replaces two terms sharing a factor, x (x) y (x) z + x (x) y' (x) z', by
   x (x) (y + m y') (x) z + x (x) y' (x) (z' - m z), which keeps the tensor; two terms sharing two
   factors are merged into one. The walk adds a term by splitting when it stalls (Kauers and
   Moosbauer, Flip graphs for matrix multiplication, 2022). The best decomposition found within
   the time limit is printed. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t vec;
static int P, N[3];
#define MAXR 4096
static vec V[3][MAXR];
static int S[MAXR];          /* scalar of each term, 1 or 2 (always 1 over F_2) */
static int R;

static uint64_t rng = 88172645463325252ULL;
static inline uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

/* F_3 vectors: bits 0..31 mark coordinates equal to 1, bits 32..63 coordinates equal to 2. */
static inline vec add(vec a, vec b) {
  if (P == 2) return a ^ b;
  uint64_t a1 = a & 0xffffffffULL, a2 = a >> 32, b1 = b & 0xffffffffULL, b2 = b >> 32;
  uint64_t s1 = (a1 & ~(b1 | b2)) | (b1 & ~(a1 | a2)) | (a2 & b2);
  uint64_t s2 = (a2 & ~(b1 | b2)) | (b2 & ~(a1 | a2)) | (a1 & b1);
  return (s1 & 0xffffffffULL) | ((s2 & 0xffffffffULL) << 32);
}
static inline vec neg(vec a) { return P == 2 ? a : (a >> 32) | (a << 32); }
static inline vec scale(vec a, int s) { return s == 1 ? a : neg(a); }
/* Make the first nonzero coordinate 1 and return the scalar removed. */
static inline int normalize(vec *a) {
  if (P == 2 || *a == 0) return 1;
  uint64_t lo = *a & 0xffffffffULL, hi = *a >> 32, all = lo | hi;
  uint64_t first = all & (~all + 1);
  if (hi & first) { *a = neg(*a); return 2; }
  return 1;
}

/* Hash chains of term indices by the vector in each mode. */
#define HB 16
#define HSIZE (1 << HB)
static int head[3][HSIZE], nxt[3][MAXR], prv[3][MAXR];
static inline unsigned hsh(vec v) { return (unsigned)((v * 0x9E3779B97F4A7C15ULL) >> (64 - HB)); }
static void link_term(int m, int i) {
  unsigned h = hsh(V[m][i]);
  prv[m][i] = -1; nxt[m][i] = head[m][h];
  if (head[m][h] >= 0) prv[m][head[m][h]] = i;
  head[m][h] = i;
}
static void unlink_term(int m, int i) {
  if (prv[m][i] >= 0) nxt[m][prv[m][i]] = nxt[m][i];
  else head[m][hsh(V[m][i])] = nxt[m][i];
  if (nxt[m][i] >= 0) prv[m][nxt[m][i]] = prv[m][i];
}
static void link_all(int i) { for (int m = 0; m < 3; m++) link_term(m, i); }
static void unlink_all(int i) { for (int m = 0; m < 3; m++) unlink_term(m, i); }
static void rebuild(void) {
  for (int m = 0; m < 3; m++) for (int h = 0; h < HSIZE; h++) head[m][h] = -1;
  for (int i = 0; i < R; i++) link_all(i);
}
static void remove_term(int i) {
  unlink_all(i);
  int last = R - 1;
  if (i != last) {
    unlink_all(last);
    for (int m = 0; m < 3; m++) V[m][i] = V[m][last];
    S[i] = S[last];
    link_all(i);
  }
  R--;
}
/* Set term i to s * a (x) b (x) c, normalizing; returns 0 if the term vanished. */
static int set_term(int i, vec a, vec b, vec c, int s) {
  if (!a || !b || !c) { remove_term(i); return 0; }
  s = s * normalize(&a) % 3; s = s * normalize(&b) % 3; s = s * normalize(&c) % 3;
  if (P == 2) s = 1;
  unlink_all(i);
  V[0][i] = a; V[1][i] = b; V[2][i] = c; S[i] = s;
  link_all(i);
  return 1;
}

/* Merge term i with any term agreeing with it in two modes; repeat while merges happen. */
static int reduce_from(int i) {
  for (int m = 0; m < 3; m++) {
    for (int k = head[m][hsh(V[m][i])]; k >= 0; k = nxt[m][k]) {
      if (k == i || V[m][k] != V[m][i]) continue;
      for (int m2 = m + 1; m2 < 3; m2++) {
        if (V[m2][k] != V[m2][i]) continue;
        int z = 3 - m - m2;
        vec w = add(scale(V[z][i], S[i]), scale(V[z][k], S[k]));
        vec out[3]; out[m] = V[m][i]; out[m2] = V[m2][i]; out[z] = w;
        int hi = i > k ? i : k, lo = i > k ? k : i;
        remove_term(hi);      /* removing the larger index keeps the smaller one in place */
        if (set_term(lo, out[0], out[1], out[2], 1)) reduce_from(lo);
        return 1;
      }
    }
  }
  return 0;
}

static vec random_vec(int m) {
  vec v = 0;
  while (!v) {
    if (P == 2) v = rnd() & ((N[m] == 64 ? ~0ULL : (1ULL << N[m]) - 1));
    else {
      uint64_t mask = (1ULL << N[m]) - 1, x = rnd() & mask, y = rnd() & mask;
      v = (x & ~y) | ((y & ~x) << 32);
    }
  }
  return v;
}

/* One flip; returns 1 if the rank dropped. */
static int flip(void) {
  for (int attempt = 0; attempt < 64; attempt++) {
    int i = rnd() % R, m = rnd() % 3;
    int cand[64], nc = 0;
    for (int k = head[m][hsh(V[m][i])]; k >= 0 && nc < 64; k = nxt[m][k])
      if (k != i && V[m][k] == V[m][i]) cand[nc++] = k;
    if (!nc) continue;
    int j = cand[rnd() % nc];
    int x = (m == 0) ? 1 : 0, y = (m == 2) ? 1 : 2;
    int mu = (P == 3) ? 1 + (int)(rnd() % 2) : 1;
    vec Xi = scale(V[x][i], S[i]), Xj = scale(V[x][j], S[j]);
    vec ni[3], nj[3];
    ni[m] = V[m][i]; ni[x] = add(Xi, scale(Xj, mu)); ni[y] = V[y][i];
    nj[m] = V[m][j]; nj[x] = Xj; nj[y] = add(V[y][j], neg(scale(V[y][i], mu)));
    int r0 = R;
    /* set j first if it has the larger index, so removal does not move i */
    if (j > i) {
      int alive = set_term(j, nj[0], nj[1], nj[2], 1);
      int alive_i = set_term(i, ni[0], ni[1], ni[2], 1);
      if (alive_i) reduce_from(i);
      if (alive && j < R) reduce_from(j);
    } else {
      int alive_i = set_term(i, ni[0], ni[1], ni[2], 1);
      int alive = set_term(j, nj[0], nj[1], nj[2], 1);
      if (alive) reduce_from(j);
      if (alive_i && i < R) reduce_from(i);
    }
    return R < r0;
  }
  return 0;
}

/* Split a random term in a random mode, raising the rank by one. */
static void plus(void) {
  if (R + 1 >= MAXR) return;
  int i = rnd() % R, m = rnd() % 3;
  vec a2 = random_vec(m);
  if (a2 == V[m][i]) return;
  vec rest = add(V[m][i], neg(a2));
  vec t[3] = {V[0][i], V[1][i], V[2][i]};
  int s = S[i];
  t[m] = a2;
  set_term(i, t[0], t[1], t[2], s);
  vec u[3] = {V[0][i], V[1][i], V[2][i]};
  (void)u;
  t[m] = rest;
  vec w[3] = {t[0], t[1], t[2]};
  /* the other two factors of the original term */
  R++;
  V[0][R - 1] = 0; V[1][R - 1] = 0; V[2][R - 1] = 0;
  link_all(R - 1);
  set_term(R - 1, w[0], w[1], w[2], s);
}

static vec readvec(const char *s, int n) {
  vec v = 0;
  for (int k = 0; k < n; k++) {
    int d = s[k] - '0';
    if (d == 1) v |= 1ULL << k;
    else if (d == 2) v |= 1ULL << (k + 32);
  }
  return v;
}
static void writevec(FILE *f, vec v, int s, int n) {
  for (int k = 0; k < n; k++) {
    int d = ((v >> k) & 1) ? 1 : (((v >> (k + 32)) & 1) ? 2 : 0);
    if (P == 3 && s == 2 && d) d = 3 - d;
    fputc('0' + d, f);
  }
}

static vec BV[3][MAXR];
static int BS[MAXR], BR;

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: flip p seconds seed target\n"); return 2; }
  P = atoi(argv[1]);
  double limit = atof(argv[2]);
  rng ^= (uint64_t)atoll(argv[3]) * 0x9E3779B97F4A7C15ULL; if (!rng) rng = 1;
  int target = atoi(argv[4]);
  int p, r;
  if (scanf("%d %d %d %d %d", &p, &N[0], &N[1], &N[2], &r) != 5 || p != P) return 2;
  char a[80], b[80], c[80];
  R = 0;
  for (int i = 0; i < r; i++) {
    if (scanf("%79s %79s %79s", a, b, c) != 3) return 2;
    V[0][R] = readvec(a, N[0]); V[1][R] = readvec(b, N[1]); V[2][R] = readvec(c, N[2]);
    S[R] = 1;
    if (V[0][R] && V[1][R] && V[2][R]) R++;
  }
  /* normalize all terms */
  for (int i = 0; i < R; i++) {
    int s = 1;
    s = s * normalize(&V[0][i]) % 3; s = s * normalize(&V[1][i]) % 3; s = s * normalize(&V[2][i]) % 3;
    S[i] = P == 2 ? 1 : s;
  }
  rebuild();
  for (int i = 0; i < R; i++) if (i < R) reduce_from(i);
  BR = R; memcpy(BV, V, sizeof V); memcpy(BS, S, sizeof S);
  clock_t start = clock();
  long steps = 0, since = 0;
  long plateau = 20000L + 200L * R;
  while (BR > target) {
    if ((steps & 4095) == 0 && (double)(clock() - start) / CLOCKS_PER_SEC > limit) break;
    steps++; since++;
    if (R == 0) break;
    flip();
    if (R < BR) {
      BR = R; memcpy(BV, V, sizeof V); memcpy(BS, S, sizeof S); since = 0;
    }
    if (since > plateau) {
      if (R > BR + 2) { R = BR; memcpy(V, BV, sizeof V); memcpy(S, BS, sizeof S); rebuild(); }
      plus();
      since = 0;
    }
  }
  printf("%d %d %d %d %d\n", P, N[0], N[1], N[2], BR);
  for (int i = 0; i < BR; i++) {
    writevec(stdout, BV[0][i], 1, N[0]); putchar(' ');
    writevec(stdout, BV[1][i], 1, N[1]); putchar(' ');
    writevec(stdout, BV[2][i], BS[i], N[2]); putchar('\n');
  }
  fprintf(stderr, "rank %d after %ld steps\n", BR, steps);
  return 0;
}
