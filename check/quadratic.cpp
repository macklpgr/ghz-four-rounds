// Exact optimum among strategies with one designated quadratic player.
// No data files, imported bounds or external solver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Table = std::array<int, 8>;
static void check(bool ok) {
    if (!ok)
        std::abort();
}

// Solve a restricted three-round instance with quadratic first response.
// The three values f(3),f(5),f(6) specify the quadratic coefficients after
// subtracting the unique affine map agreeing at 0,1,2,4.
struct SmallGame {
    struct Pair {
        int z, value;
    };
    Pair entry[8][8]{};
    int hist[8][8]{};
    Table order{}, count{}, remaining{};
    int optimum = 0;
    Table B{}, C{};
    int collect = 0, coeff = 0;
    struct Entry {
        int code, value;
        Table g, h;
    };
    std::vector<Entry> list;
    // For a fixed second table, enumerate every third table reaching the
    // threshold. Include choices below a histogram maximum when affordable.
    void emit(int z, int score, const Table &best) {
        if (z == 8) {
            list.push_back({coeff, score, B, C});
            return;
        }
        for (int i = 0; i < 8; ++i)
            if (score - best[z] + hist[z][i] >= collect) {
                C[z] = i;
                emit(z + 1, score - best[z] + hist[z][i], best);
            }
    }

    void assign(int i, const Table &best, int score) {
        if (i == 8 || (!collect && count[i] == 0)) {
            if (collect && score >= collect) {
                check(i == 8);
                emit(0, score, best);
            } else if (!collect)
                optimum = std::max(optimum, score);
            return;
        }
        // A common constant on players two and three fixes the first choice.
        for (int value = 0; value < (i ? 8 : 1); ++value) {
            B[order[i]] = value;
            Table next = best;
            int total = score;
            for (int j = 0; j < count[i]; ++j) {
                auto [z, t] = entry[i][j];
                int frequency = ++hist[z][t ^ value];
                if (frequency > best[z]) {
                    next[z] = frequency;
                    ++total;
                }
            }
            if (total + remaining[i] > (collect ? collect - 1 : optimum))
                assign(i + 1, next, total);
            for (int j = 0; j < count[i]; ++j) {
                auto [z, t] = entry[i][j];
                --hist[z][t ^ value];
            }
        }
    }

    // Zero threshold computes the optimum. A positive threshold lists all
    // normalized solutions at or above it for one prescribed quadratic q.
    int solve(Mask m, int threshold = 0, int q = 0) {
        collect = threshold;
        Table degrees{};
        for (int y = 0; y < 8; ++y) {
            order[y] = y;
            for (int x = 0; x < 8; ++x)
                degrees[y] += (m >> (8 * x + y)) & 1;
        }
        std::stable_sort(order.begin(), order.end(),
                         [&](int i, int j) { return degrees[i] > degrees[j]; });
        for (int code = q; code < (collect ? q + 1 : 512); ++code) {
            coeff = code;
            Table f{};
            f[3] = code & 7;
            f[5] = (code >> 3) & 7;
            f[6] = code >> 6;
            f[7] = f[3] ^ f[5] ^ f[6];
            int left = __builtin_popcountll(m);
            for (int i = 0; i < 8; ++i) {
                int y = order[i];
                count[i] = 0;
                for (int x = 0; x < 8; ++x)
                    if ((m >> (8 * x + y)) & 1)
                        entry[i][count[i]++] = {x ^ y, f[x] ^ (x | y)};
                left -= count[i];
                remaining[i] = left;
            }
            assign(0, Table{}, 0);
        }
        return optimum;
    }
};

// Cache scores only under transformations preserving the first player.
// Generators are common binary basis changes, input translations,
// and the interchange of the second and third players.
static std::unordered_map<Mask, int> bounds;
static int instances = 0;

static int change(int k, int v) {
    if (k == 0)
        return (v & 4) | ((v & 1) << 1) | ((v & 2) >> 1);
    if (k == 1)
        return (v & 2) | ((v & 1) << 2) | ((v & 4) >> 2);
    if (k == 2)
        return v ^ ((v & 2) >> 1);
    return v;
}

static int upper(Mask m) {
    if (bounds.count(m))
        return bounds.at(m);
    ++instances;
    SmallGame game;
    int cap = game.solve(m);
    std::vector<Mask> orbit{m};
    bounds[m] = cap;
    for (unsigned i = 0; i < orbit.size(); ++i)
        for (int k = 0; k < 6; ++k) {
            Mask w = 0;
            for (int x = 0; x < 8; ++x)
                for (int y = 0; y < 8; ++y)
                    if ((orbit[i] >> (8 * x + y)) & 1) {
                        int X = change(k, x), Y = change(k, y);
                        if (k == 3)
                            X ^= 1;
                        if (k == 4)
                            Y ^= 1;
                        if (k == 5)
                            Y ^= X;
                        w |= Mask(1) << (8 * X + Y);
                    }
            if (bounds.emplace(w, cap).second)
                orbit.push_back(w);
            else
                check(bounds.at(w) == cap);
        }
    std::cout << "Mask " << std::hex << m << std::dec << " cap " << cap << " orbit "
              << orbit.size() << std::endl;
    return cap;
}

using Whole = std::array<unsigned, 16>;
static std::set<Whole> survivors;
static int margin[16], success[16], eligible = 0, worst = 0;

// The scalar mask uses rows z=x XOR y and columns y. Rotate back to x,y
// in each three-round block to keep the quadratic player first.
static void signs(int i, int bias) {
    if (bias < 46)
        return;
    if (i < 16) {
        signs(i + 1, bias);
        success[i] ^= 65535;
        signs(i + 1, bias - 2 * margin[i]);
        success[i] ^= 65535;
        return;
    }
    ++eligible;
    int total = 0, mass = 0;
    for (int a = 0; a < 2; ++a)
        for (int b = 0; b < 2; ++b) {
            Mask m = 0;
            for (int x = 0; x < 8; ++x)
                for (int y = 0; y < 8; ++y) {
                    int Z = (x ^ y) + 8 * (a ^ b), Y = y + 8 * b;
                    if ((success[Z] >> Y) & 1)
                        m |= Mask(1) << (8 * x + y);
                }
            mass += __builtin_popcountll(m);
            total += upper(m);
        }
    check(mass == 128 + bias && total <= 128);
    worst = std::max(worst, total);
    if (total >= 101) {
        Whole m{};
        for (int i = 0; i < 16; ++i)
            m[i] = success[i];
        check(survivors.insert(m).second);
    }
}

int phase1() {
    // A scalar quadratic in four inputs has six free quadratic coefficients.
    for (int code = 0; code < 64; ++code) {
        int f[16] = {};
        for (int x = 0; x < 16; ++x) {
            int k = 0;
            for (int i : {1, 2, 4, 8})
                for (int j : {1, 2, 4, 8})
                    if (i < j) {
                        if ((x & i) && (x & j))
                            f[x] ^= (code >> k) & 1;
                        ++k;
                    }
        }
        int base[16] = {};
        for (int z = 0; z < 16; ++z)
            for (int y = 0; y < 16; ++y)
                base[z] |= (f[z ^ y] ^ ((y | z) >> 3)) << y;
        // Normalize the second scalar answer at input 15. For each z
        // the third answer independently keeps or complements that row.
        for (int g = 0; g < 32768; ++g) {
            int best = 0;
            for (int z = 0; z < 16; ++z) {
                int w = base[z] ^ g;
                int d = __builtin_popcount(w) - 8;
                margin[z] = std::abs(d);
                best += margin[z];
                success[z] = (d < 0 ? w ^ 65535 : w);
            }
            signs(0, best);
        }
    }
    check(instances == 32 && eligible == 163288 && worst == 103 && survivors.size() == 65972);
    std::cout << instances << " restricted games, " << eligible << " masks, "
              << survivors.size() << " above 100 in the independent bound." << std::endl;
    return 0;
}

using namespace std;
using Block = array<Mask, 4>;

using E = SmallGame::Entry;
Mask extract(Whole &t, int u, int v, bool sw) {
    Mask r = 0;
    for (int x = 0; x < 8; ++x)
        for (int g = 0; g < 8; ++g) {
            int y = sw ? (x ^ g) : g;
            if (t[(x ^ y) + 8 * (u ^ v)] >> (y + 8 * v) & 1)
                r |= Mask(1) << (8 * x + g);
        }
    return r;
}
int linear(const Table &v, int i) {
    return (i & 1 ? v[1] : 0) ^ (i & 2 ? v[2] : 0) ^ (i & 4 ? v[4] : 0);
}
// Move the arbitrary constant used in enumeration to g(0). Entries now
// match precisely when they have equal quadratic first part and the
// second tables differ by a linear map. Encode the four remaining values.
int key(E &e) {
    int m = e.g[0], k = e.code;
    for (int i = 0; i < 8; i++) {
        e.g[i] ^= m;
        e.h[i] ^= m;
    }
    for (int i : {3, 5, 6, 7})
        k = 8 * k + (e.g[i] ^ linear(e.g, i));
    return k;
}
Table f0(int q) {
    Table r{};
    r[3] = q & 7;
    r[5] = (q >> 3) & 7;
    r[6] = q >> 6;
    r[7] = r[3] ^ r[5] ^ r[6];
    return r;
}
int main() {
    phase1();
    auto &ms = survivors;
    Whole t{};
    int orbit = 0;
    long long totalMatches = 0;
    using M = Whole;
    // Reduce by translations, common linear maps preserving the top bit,
    // and the interchange of the second and third players.
    while (!ms.empty()) {
        t = *ms.begin();
        ms.erase(t);
        vector<M> orb{t};
        for (size_t r = 0; r < orb.size(); r++)
            for (int k = 0; k < 7; k++) {
                M u = {};
                for (int z = 0; z < 16; z++)
                    for (int y = 0; y < 16; y++)
                        if (orb[r][z] >> y & 1) {
                            int Y = y, Z = z;
                            auto T = [&](int v) {
                                if (k == 2)
                                    return (v & 12) | ((v & 2) >> 1) | ((v & 1) << 1);
                                if (k == 3)
                                    return (v & 10) | ((v & 4) >> 2) | ((v & 1) << 2);
                                if (k == 4)
                                    return v ^ ((v & 2) >> 1);
                                if (k == 5)
                                    return v ^ ((v & 8) >> 3);
                                return v;
                            };
                            if (k == 0)
                                Z ^= 1;
                            if (k == 1)
                                Z ^= 8;
                            if (k == 6)
                                swap(Y, Z);
                            u[T(Z)] |= 1 << T(Y);
                        }
                if (ms.erase(u))
                    orb.push_back(u);
            }
        ++orbit;
        cout << "Orbit " << orbit << " (" << orb.size() << ") ";
        // Choose the larger block in each row. If they lie in opposite
        // columns, swapping Y and Z makes them share one second-player table.
        int u = 0, v = 0;
        if (__builtin_popcountll(extract(t, 0, 1, false)) >
            __builtin_popcountll(extract(t, 0, 0, false)))
            u = 1;
        if (__builtin_popcountll(extract(t, 1, 1, false)) >
            __builtin_popcountll(extract(t, 1, 0, false)))
            v = 1;
        Block m = {extract(t, 0, u, u != v), extract(t, 0, 1 - u, u != v),
                   extract(t, 1, v, u != v), extract(t, 1, 1 - v, u != v)};
        int k[4], sum = 0;
        for (int j = 0; j < 4; j++) {
            k[j] = upper(m[j]);
            sum += k[j];
        }
        int loss = sum - 101;
        cout << "case " << orbit << " caps " << k[0] << " " << k[1] << " " << k[2] << " "
             << k[3] << ", spare " << loss << flush;
        check(loss >= 0);
        // A retained solution can lose at most 'loss' from the four caps.
        // Hold the quadratic part fixed throughout both block lists.
        int best = 0;
        long long tries = 0, count1 = 0, count2 = 0;
        for (int code = 0; code < 512; code++) {
            SmallGame A, B;
            A.solve(m[0], k[0] - loss, code);
            if (A.list.empty())
                continue;
            int hi = 0;
            map<int, vector<E *>> index;
            for (E &e : A.list) {
                hi = max(hi, e.value);
                index[key(e)].push_back(&e);
            }
            B.solve(m[2], k[2] - loss + (k[0] - hi), code);
            count1 += A.list.size();
            count2 += B.list.size();
            for (E &e : B.list)
                for (const E *stored : index[key(e)]) {
                    const E &r = *stored;
                    if (r.value + e.value + k[1] + k[3] < 101)
                        continue;
                    ++tries;
                    Table T = f0(e.code), L{};
                    for (int i = 0; i < 8; ++i)
                        L[i] = e.g[i] ^ r.g[i];
                    // Shared G0 is r.g, F0=T, F1=T+L, H0=r.h, H1=e.h+L.
                    // The two outstanding blocks can now be optimized pointwise in G1.
                    int z = r.value + e.value;
                    for (int y = 0; y < 8; ++y) {
                        Table count{};
                        for (int x = 0; x < 8; ++x) {
                            if ((m[1] >> (8 * x + y)) & 1)
                                ++count[(x | y) ^ T[x] ^ e.h[x ^ y] ^ L[x ^ y]];
                            if ((m[3] >> (8 * x + y)) & 1)
                                ++count[(x | y) ^ T[x] ^ L[x] ^ r.h[x ^ y]];
                        }
                        z += *max_element(count.begin(), count.end());
                    }
                    best = max(best, z);
                }
        }
        cout << " lists " << count1 << "," << count2 << " matches " << tries << " best " << best
             << endl;
        check(best < 101);
        totalMatches += tries;
    }
    check(orbit == 18 && totalMatches == 399894528);
    cout << "Maximum with any designated quadratic player is at most 100." << endl;
}
