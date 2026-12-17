// Exhaustive search for order certificates on Z/n, for Proposition 10.
//
// A certificate of length k is a list of k total orders on Z/n such that for
// every a and every (x, d) != (a, 0) some term x + i d lies strictly below a
// in order i.  Orders are filled from the top: step s puts an element at
// height n-1-s/k of order s%k.  If a is not yet placed in order i, all
// elements placed in order i lie above it, so the up-set U_i(a) contains
// placed_i + {a}.  A branch is cut when these known parts of the up-sets of
// some a contain a progression other than (a,...,a).
//
//   usage: ./search n k normalise extremal
//   normalise = 1 (n prime): the top of order 0 is 0 and the next one is 1.
//               Translation and then a unit scaling achieve this.
//   extremal  = 1 (k = 4, n prime): also cut when sum_i |U_i(a)| = 2n + 2
//               becomes impossible for some a.  Lemma 8 of the paper forces
//               this equality at every a in a certificate of length four.
// Prints FOUND and the orders (least to greatest), verified independently,
// or NONE with the number of nodes.
#include <cstdio>
#include <charconv>
#include <cstring>
#include <vector>
typedef unsigned long long u64;

static int n, K, norm, ext;
static int height[8][64];   // -1 = not placed
static u64 placed[8];
static int nplaced[8];
static long long nodes = 0;
static std::vector<int> prog;   // prog[(x*n+d)*K+i] = x + i d mod n

static u64 upset(int i, int a) {
  if (height[i][a] < 0) return placed[i] | (1ULL << a);
  u64 m = 0;
  for (int y = 0; y < n; y++) if (height[i][y] >= height[i][a]) m |= 1ULL << y;
  return m;
}

static bool dead(int a) {
  u64 U[8];
  for (int i = 0; i < K; i++) U[i] = upset(i, a);
  for (int x = 0; x < n; x++) {
    if (!(U[0] >> x & 1)) continue;
    for (int d = 0; d < n; d++) {
      if (d == 0 && x == a) continue;
      const int *t = &prog[(x * n + d) * K];
      int i = 1;
      while (i < K && (U[i] >> t[i] & 1)) i++;
      if (i == K) return true;
    }
  }
  return false;
}

static bool sizes_impossible(int a) {
  int lo = 0, hi = 0;
  for (int i = 0; i < K; i++) {
    if (height[i][a] >= 0) { int u = n - height[i][a]; lo += u; hi += u; }
    else { lo += nplaced[i] + 1; hi += n; }
  }
  return lo > 2 * n + 2 || hi < 2 * n + 2;
}

static bool verify() {  // direct check of the definition on the finished orders
  for (int a = 0; a < n; a++)
    for (int x = 0; x < n; x++)
      for (int d = 0; d < n; d++) {
        if (x == a && d == 0) continue;
        bool dom = true;
        for (int i = 0; i < K && dom; i++) dom = height[i][(x + i * d) % n] >= height[i][a];
        if (dom) return false;
      }
  return true;
}

static bool rec(int s) {
  nodes++;
  if (s == n * K) return true;
  int i = s % K, h = n - 1 - s / K;
  for (int a = 0; a < n; a++) {
    if (placed[i] >> a & 1) continue;
    if (norm && s == 0 && a != 0) continue;
    if (norm && s == K && a != 1) continue;
    height[i][a] = h; placed[i] |= 1ULL << a; nplaced[i]++;
    bool ok = true;
    for (int b = 0; b < n && ok; b++) ok = !(ext && sizes_impossible(b)) && !dead(b);
    if (ok && rec(s + 1)) return true;
    height[i][a] = -1; placed[i] &= ~(1ULL << a); nplaced[i]--;
  }
  return false;
}

static bool parse_int(const char *s, int &value) {
  const char *end = s + std::strlen(s);
  const auto result = std::from_chars(s, end, value);
  return result.ec == std::errc{} && result.ptr == end;
}

int main(int argc, char **argv) {
  if (argc != 5) { fprintf(stderr, "usage: %s n k normalise extremal\n", argv[0]); return 1; }
  if (!parse_int(argv[1], n) || !parse_int(argv[2], K) ||
      !parse_int(argv[3], norm) || !parse_int(argv[4], ext) ||
      norm < 0 || norm > 1 || ext < 0 || ext > 1) {
    fprintf(stderr, "expected two integers and two binary flags\n");
    return 1;
  }
  if (n < 2 || n > 63 || K < 2 || K > 8 || (ext && K != 4)) { fprintf(stderr, "bad arguments\n"); return 1; }
  if (norm || ext) {
    for (int j = 2; j * j <= n; ++j) {
      if (n % j == 0) {
        fprintf(stderr, "normalisation and extremal pruning require a prime modulus\n");
        return 1;
      }
    }
  }
  prog.resize(n * n * K);
  for (int x = 0; x < n; x++)
    for (int d = 0; d < n; d++)
      for (int i = 0; i < K; i++) prog[(x * n + d) * K + i] = (x + i * d) % n;
  for (int i = 0; i < K; i++) for (int y = 0; y < n; y++) height[i][y] = -1;
  if (rec(0)) {
    if (!verify()) { fprintf(stderr, "invalid witness\n"); return 2; }
    printf("FOUND (%lld nodes), verified: yes\n", nodes);
    for (int i = 0; i < K; i++) {
      for (int r = 0; r < n; r++) for (int y = 0; y < n; y++) if (height[i][y] == r) printf("%d ", y);
      printf("\n");
    }
    return 0;
  }
  printf("NONE (%lld nodes)\n", nodes);
  return 0;
}
