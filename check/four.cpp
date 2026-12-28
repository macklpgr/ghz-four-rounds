// Four parallel GHZ rounds. Exhaustive upper and lower certificate, C++17.
// The code uses no solver or external data. The paper explains the reductions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;              // 8 by 8 grid, bit 8*x+y
using Blocks = std::array<Mask,4>;       // order 00,01,10,11
using Scalar = std::array<unsigned,16>;  // 16 by 16 grid of scalar successes
using Table = std::array<int,8>;
using Strategy = std::array<Table,3>;
using std::vector;

static void check(bool ok) { if (!ok) std::abort(); }
static int size_of(Mask m) { return __builtin_popcountll(m); }
static bool has(Mask m, int x, int y) { return ((m>>(8*x+y))&1)!=0; }

static int score3(Mask m, const Strategy &p) {
    int count=0;
    for (int x=0; x<8; ++x) for (int y=0; y<8; ++y)
        count+=has(m,x,y) && (p[0][x]^p[1][y]^p[2][x^y])==(x|y);
    return count;
}

static void check_lower() {
    const int f[]={6,9,6,3,6,5,6,7,9,9,10,11,12,13,14,15};
    const int g[]={0,0,0,0,0,0,0,1,0,0,0,2,0,4,8,1};
    const int h[]={0,0,0,0,0,0,0,1,0,0,0,2,0,4,8,8};
    int w=0;
    for (int x=0; x<16; ++x) for (int y=0; y<16; ++y)
        w+=((f[x]^g[y]^h[x^y])==(x|y));
    check(w==106);
    std::cout << "Direct lower certificate wins " << w << " of 256.\n";
}

// For a fixed masked three-round game and a proposed cap, rule out scores
// above the cap. On the two special masks also list all strategies at the cap,
// normalized by a common affine correction.
struct MaskCheck {
    struct Entry { int z, label; };
    Entry entry[8][8]{};
    int hist[8][8]{};
    Table order{}, degree{}, remaining{};
    Strategy p{};
    vector<int> absent;
    vector<Strategy> *out = nullptr;
    int cap=0;

    void save(int z,const Table &maxima) {
        if (z==8) {
            for (int code=0; code<(1<<(3*absent.size())); ++code) {
                for (unsigned j=0; j<absent.size(); ++j)
                    p[0][absent[j]]=(code>>(3*j))&7;
                out->push_back(p);
            }
            return;
        }
        for (int t=0; t<8; ++t) if (hist[z][t]==maxima[z]) {
            p[2][z]=t;
            save(z+1,maxima);
        }
    }

    void choose_second(int i, const Table &maxima, int current) {
        if (i==8 || degree[order[i]]==0) {
            check(current<=cap);
            if (out && current==cap) {
                check(i==8);
                save(0,maxima);
            }
            return;
        }
        int y=order[i];
        for (int v=0; v<(i ? 8 : 1); ++v) {
            p[1][y]=v;
            Table next=maxima;
            int value=current;
            for (int j=0; j<degree[y]; ++j) {
                auto [z,t]=entry[i][j];
                int updated=++hist[z][v^t];
                if (updated>maxima[z]) { next[z]=updated; ++value; }
            }
            if (value+remaining[i] >= cap+(out ? 0 : 1))
                choose_second(i+1,next,value);
            for (int j=0; j<degree[y]; ++j) {
                auto [z,t]=entry[i][j];
                --hist[z][v^t];
            }
        }
    }

    void run(Mask m, int bound, vector<Strategy> *collect=nullptr) {
        cap=bound;
        out=collect;
        vector<int> free;
        int basis[4]={};
        for (int x=0; x<8; ++x) {
            if (!((m>>(8*x))&255)) { absent.push_back(x); continue; }
            // Independent augmented rows (1,x) can all be set to zero
            // by an affine change of the first table.
            int w=8|x;
            for (int j=3; j>=0; --j) if ((w>>j)&1) {
                if (basis[j]) w^=basis[j];
                else { basis[j]=w; break; }
            }
            if (!w) free.push_back(x);
        }
        for (int y=0; y<8; ++y) {
            order[y]=y;
            for (int x=0; x<8; ++x) degree[y]+=has(m,x,y);
        }
        std::stable_sort(order.begin(),order.end(),
                         [&](int i,int j){return degree[i]>degree[j];});
        if (out) check(order[0]==0 && free.size()+absent.size()==4);
        check(free.size()<=4);
        for (int code=0; code<(1<<(3*free.size())); ++code) {
            for (unsigned j=0; j<free.size(); ++j)
                p[0][free[j]]=(code>>(3*j))&7;
            int left=size_of(m);
            for (int i=0; i<8; ++i) {
                int y=order[i], j=0;
                for (int x=0; x<8; ++x) if (has(m,x,y))
                    entry[i][j++]={x^y,p[0][x]^(x|y)};
                check(j==degree[y]);
                left-=j;
                remaining[i]=left;
            }
            choose_second(0,Table{},0);
        }
    }
};

// None of the numbers in this list are assumed. Each bound is checked,
// and any scalar mask using a restriction outside these orbits aborts.
struct Bound { Mask m; int cap; };
static const Bound proposed[]={

    {0x0000000000000000ULL, 0},
    {0xffffffffffffffffULL,31},
    {0x00ffffffffffffffULL,30},
    {0xff00000000000000ULL, 8},
    {0xffff000000000000ULL,12},
    {0x0000ffffffffffffULL,28},
    {0xffffff0000000000ULL,16},
    {0x000000ffffffffffULL,24},
    {0xffffffff00000000ULL,20},
    {0xffffff00ff000000ULL,20},
    {0x01fefefefefefefeULL,28},
    {0xfe01010101010101ULL,14},
    {0xfefe010101010101ULL,17},
    {0xfefefe0101010101ULL,20},
    {0xfefefefe01010101ULL,22},
    {0xfefefe01fe010101ULL,23},
    {0xfefefefefe010101ULL,25},
    {0xfefefefefefe0101ULL,27},
    {0xfcfc030303030303ULL,18},
    {0xfc03fc0303030303ULL,20},
    {0xfcfcfc0303030303ULL,21},
    {0xfc03fc03fc030303ULL,23},
    {0xee21418100030509ULL,18},
    {0xeede418100030509ULL,20},
    {0xeedebe8100030509ULL,22},
    {0x11214181ff030509ULL,15},
    {0xee214181ff030509ULL,20},
    {0xeede4181ff030509ULL,21},
    {0xeedebe81ff030509ULL,24},
    {0xeede418100fc0509ULL,22},
    {0xeede4181fffc0509ULL,24},
    {0xec234383fd01070bULL,22},
    {0x13234383fdfe070bULL,20},
    {0xec234383fdfe070bULL,23},
    {0xff3c55965596ff3cULL,24},
};

// Each generator acts on the two independent questions. All preserve the
// GHZ game up to relabeling of answers. For four rounds the linear part
// preserves the last bit, so it also preserves scalar successes in that bit.
static int change(int k,int x) {
    if (k==0) return (x&~3)|((x&1)<<1)|((x&2)>>1);
    if (k==1) return (x&~5)|((x&1)<<2)|((x&4)>>2);
    if (k==2) return x^((x&2)>>1);
    if (k==3) return x^((x&8)>>3);
    return x;
}

static std::unordered_map<Mask,int> bound;
static vector<Strategy> special[2];

static void verify_masks() {
    for (auto [m,b] : proposed) {
        int size=size_of(m);
        MaskCheck test;
        if (size==48 || size==56) {
            int k=(size==56);
            check(m==((Mask(1)<<size)-1) && b==28+2*k);
            test.run(m,b,&special[k]);
            check(special[k].size()==(k?5376:3072));
        } else {
            test.run(m,b);
        }
        vector<Mask> list{m};
        check(bound.emplace(m,b).second);
        for (unsigned i=0; i<list.size(); ++i)
        for (int k=0; k<7; ++k) {
            Mask w=0;
            for (int x=0; x<8; ++x) for (int y=0; y<8; ++y)
            if (has(list[i],x,y)) {
                int X=change(k,x), Y=change(k,y);
                if (k==4) X^=1;
                if (k==5) std::swap(X,Y);
                if (k==6) X^=Y;
                w|=Mask(1)<<(8*X+Y);
            }
            if (bound.emplace(w,b).second) list.push_back(w);
            else check(bound.at(w)==b);
        }
        std::cout << "Certified mask " << std::hex << m << std::dec
                  << " cap " << b << " orbit " << list.size() << std::endl;
    }
}

static Blocks split(const Scalar &s,int first=0,int flip=0) {
    Blocks m{};
    for (int i=0; i<16; ++i) for (int j=0; j<16; ++j) if ((s[i]>>j)&1) {
        int p[]={i,j,i^j};
        int x=p[first], y=p[(first+1)%3];
        int b=2*((x>>3)^flip)+(y>>3);
        m[b]|=Mask(1)<<(8*(x&7)+(y&7));
    }
    return m;
}

static std::set<Scalar> covered;
static vector<Scalar> representatives;

static void mark(const Scalar &s) {
    if (!covered.insert(s).second) return;
    representatives.push_back(s);
    vector<Scalar> q{s};
    for (unsigned i=0; i<q.size(); ++i) for (int k=0; k<8; ++k) {
        Scalar a{};
        for (int x=0; x<16; ++x) for (int y=0; y<16; ++y) if ((q[i][x]>>y)&1) {
            int X=change(k,x), Y=change(k,y);
            if (k==4) X^=1;
            if (k==5) X^=8;
            if (k==6) std::swap(X,Y);
            if (k==7) X^=Y;
            a[X]|=1U<<Y;
        }
        if (covered.insert(a).second) q.push_back(a);
    }
    std::cout << "Surviving scalar orbit " << q.size() << std::endl;
}

static Scalar success{};
static int margin[16];
static unsigned long long qualifying=0, survivors=0;

static void signs(int i,int bias) {
    if (bias<50) return;
    if (i<16) {
        signs(i+1,bias);
        success[i]^=65535;
        signs(i+1,bias-2*margin[i]);
        success[i]^=65535;
        return;
    }
    ++qualifying;
    int upper=0, mass=0;
    for (Mask m : split(success)) {
        upper+=bound.at(m);
        mass+=size_of(m);
    }
    check(mass==128+bias);
    if (upper>=107) { ++survivors; mark(success); }
}

// For the scalar equation on the top bit normalize the response on x XOR y
// to vanish at zero and the basis vectors, and the response on y at word 15.
// The remaining response on x can select either the preferred or opposite
// sign independently at each word. Keep every tie.
static void scan_scalar() {
    vector<int> free;
    for (int i=1; i<16; ++i) if (i&(i-1)) free.push_back(i);
    check(free.size()==11);
    for (int code=0; code<2048; ++code) {
        unsigned third[16]={}, base[16]={};
        for (int j=0; j<11; ++j) third[free[j]]=(code>>j)&1;
        for (int x=0; x<16; ++x) for (int y=0; y<16; ++y)
            base[x]|=(third[x^y]^((x|y)>>3))<<y;
        for (unsigned second=0; second<32768; ++second) {
            int best=0;
            for (int x=0; x<16; ++x) {
                margin[x]=std::abs(__builtin_popcount(base[x]^second)-8);
                best+=margin[x];
            }
            if (best<50) continue;
            for (int x=0; x<16; ++x) {
                unsigned d=base[x]^second;
                success[x]=__builtin_popcount(d)<8 ? d^65535 : d;
            }
            signs(0,best);
        }
    }
    check(survivors==64064 && covered.size()==survivors && representatives.size()==6);
    std::cout << qualifying << " scalar masks with at least 178 successes, "
              << survivors << " surviving the sum of caps.\n";
}


struct Partial { Table g,h; };
using Lists = std::array<vector<Partial>,4096>;

// Transport the canonical optimizers to a mask missing one or two lines.
// In addition to checking the score, check normalization and distinctness.
// The orbit bijection guarantees the number of normalized optimizers.
static void transport(Mask m,Lists &out) {
    int k=(size_of(m)==56);
    int P=-1,u=-1,v=-1;
    for (int i=0; i<3; ++i) for (int a=0; a<8; ++a) for (int b=a; b<8; ++b) {
        if ((a==b)!=k) continue;
        Mask s=0;
        for (int x=0; x<8; ++x) for (int y=0; y<8; ++y) {
            int z[]={x,y,x^y};
            if (z[i]!=a && z[i]!=b) s|=Mask(1)<<(8*x+y);
        }
        if (s==m) { P=i; u=a; v=b; }
    }
    check(P>=0);
    Table L{0,1,2,3,4,5,6,7}, inv{}, Q{};
    int diff=u^v;
    if (!k) for (int x=0; x<8; ++x) {
        int pivot=diff&-diff;
        int w=x;
        if (w&pivot) w^=diff^pivot;
        if (pivot!=1 && (!!(w&pivot)!=!!(w&1))) w^=pivot^1;
        L[x]=w;
    }
    check(k || L[diff]==1);
    int s=L[u]^7;
    for (int i=0; i<8; ++i) {
        inv[L[i]]=i;
        for (int a : {1,2,4}) for (int b : {1,2,4})
            if (a<b && (i&a) && (i&b)) Q[i]^=L[a]&L[b];
    }
    std::set<Strategy> unique;
    for (const auto &w : special[k]) {
        Strategy o{};
        for (int p=0; p<3; ++p) for (int x=0; x<8; ++x) {
            int shift=(p==1 ? 0 : s);
            o[(P+p)%3][x]=inv[w[p][L[x]^shift]^Q[x]^(shift&L[x])^(p==2?s:0)];
        }
        int a=o[0][0], b=o[1][0];
        Table lin{};
        for (int x=0; x<8; ++x) for (int j : {1,2,4})
            if (x&j) lin[x]^=o[0][j]^a;
        int c[]={a,b,a^b};
        for (int p=0; p<3; ++p) for (int x=0; x<8; ++x) o[p][x]^=lin[x]^c[p];
        check(score3(m,o)==28+2*k);
        check(!(o[0][0]|o[0][1]|o[0][2]|o[0][4]|o[1][0]));
        check(unique.insert(o).second);
        int idx=0;
        for (int x : {7,6,5,3}) idx=8*idx+o[0][x];
        out[idx].push_back({o[1],o[2]});
    }
}

static int paired(const Blocks &m) {
    Lists first{}, second{};
    transport(m[0],first);
    transport(m[1],second);
    int top=0;
    const int base=bound.at(m[0])+bound.at(m[1]);
    for (int idx=0; idx<4096; ++idx)
    for (const auto &l : first[idx]) for (const auto &r : second[idx]) {
        int val=base;
        // In high-bit blocks 10 and 11 only the first table remains free.
        for (int x=0; x<8; ++x) {
            int hist[8]={};
            for (int y=0; y<8; ++y) {
                if (has(m[2],x,y)) ++hist[l.g[y]^r.h[x^y]^(x|y)];
                if (has(m[3],x,y)) ++hist[r.g[y]^l.h[x^y]^(x|y)];
            }
            val+=*std::max_element(hist,hist+8);
        }
        top=std::max(top,val);
    }
    return top;
}

static bool regular(Mask m) { return size_of(m)==56 || size_of(m)==48; }

static void check_joins(const Scalar &s) {
    int total=0, count=0;
    for (Mask m : split(s)) {
        total+=bound.at(m);
        count+=regular(m);
    }
    check(total>=107 && count>=2+total-107);
    int top=0, pairs=0;
    for (int a=0; a<3; ++a) for (int c=0; c<2; ++c) {
        Blocks m=split(s,a,c);
        if (!regular(m[0]) || !regular(m[1])) continue;
        ++pairs;
        top=std::max(top,paired(m));
    }
    check(pairs==count*(count-1)/2 && top<=106);
    std::cout << "Caps";
    for (Mask m : split(s)) std::cout << " " << bound.at(m);
    std::cout << ", pairs " << pairs << ", best joined score " << top << std::endl;
}

int main() {
    check_lower();
    verify_masks();
    scan_scalar();
    for (const auto &s : representatives) check_joins(s);
    std::cout << "All higher scores excluded. W_4 = 106.\n";
}

