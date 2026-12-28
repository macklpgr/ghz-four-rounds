// Second program for four parallel GHZ rounds. C++17, no solver or external data.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Grid=array<uint16_t,16>; // high-coordinate wins, row z and column x
using Mask=uint64_t;           // low-coordinate subproblem, row x and column y
using Table=array<int,8>;
using Triple=array<Table,3>;
using Blocks=array<Mask,4>;
static int pc(Mask w){return __builtin_popcountll(w);}
static void require(bool b){if(!b) abort();}
set<Grid> survivor;
uint16_t g_perm[32768][16], basewin[16];
int extra[16];
void visit_scalar(int z,int n,Grid &s){
    if(n<178) return;
    if(z==16){
        require(survivor.insert(s).second);
        return;
    }
    visit_scalar(z+1,n,s);
    s[z]^=0xffff;
    visit_scalar(z+1,n-extra[z],s);
    s[z]^=0xffff;
}
void scalars(){
    for(int G=0;G<32768;G++)
        for(int z=0;z<16;z++)for(int x=0;x<16;x++)
            if((2*G)>>(x^z)&1) g_perm[G][z] |= 1<<x;
    for(int F=0;F<65536;F++){
        if(F&((1<<0)|(1<<1)|(1<<2)|(1<<4)|(1<<8)))continue;
        for(int z=0;z<16;z++){
            basewin[z]=0;
            for(int x=0;x<16;x++)
                if(((F>>x)&1)==((x|z)>>3)) basewin[z]|=1<<x;
        }
        for(auto &P:g_perm){
            Grid s;
            int n=0;
            for(int z=0;z<16;z++){
                s[z]=P[z]^basewin[z];
                int w=pc(s[z]);
                extra[z]=2*abs(w-8);
                if(w<8)s[z]^=0xffff;
                n+=max(w,16-w);
            }
            if(n>=178)visit_scalar(0,n,s);
        }
    }
}
int lin(int i,int a){
    if(i>=0&&i<3)return a^(((a>>i)&1)<<((i+1)%3));
    if(i==3)return a^(a>>3);
    return a;
}
vector<Grid> representatives(){
    vector<Grid> out;
    while(!survivor.empty()){
        Grid f=*survivor.begin();
        survivor.erase(f);
        out.push_back(f);
        vector<Grid> q{f};
        for(size_t j=0;j<q.size();j++)for(int i=0;i<8;i++){
            Grid d{};
            for(int z=0;z<16;z++)for(int x=0;x<16;x++)if(q[j][z]>>x&1){
                int Z=lin(i,z),X=lin(i,x);
                if(i==4)Z^=1;
                if(i==5)Z^=8;
                if(i==6)swap(X,Z);
                if(i==7)Z^=X;
                d[Z]|=1<<X;
            }
            if(survivor.erase(d))q.push_back(d);
        }
    }
    return out;
}
Blocks split(const Grid& s,int player=0,int high=0){
    Blocks r{};
    for(int z=0;z<16;z++)for(int x=0;x<16;x++)if(s[z]>>x&1){
        int w[]={x,x^z,z};
        int a=w[player], b=w[(player+1)%3];
        r[2*((a>>3)^high)+(b>>3)] |= Mask(1)<<(8*(a&7)+(b&7));
    }
    return r;
}
Mask rotate(Mask x,int i){
    Mask v=0;
    for(int a=0;a<8;a++)for(int b=0;b<8;b++)if(x>>(8*a+b)&1){
        int w[]={a,b,a^b};
        v|=Mask(1)<<(8*w[i]+w[(i+1)%3]);
    }
    return v;
}
// A second small orbit search for the unrestricted low-dimensional case.
void mark(Table f,set<Table>& seen){
    vector<Table> q{f};
    seen.insert(f);
    for(size_t j=0;j<q.size();j++)for(int i=0;i<4;i++){
        Table d{};
        for(int x=0;x<8;x++){
            if(i==3)d[x^1]=q[j][x]^(x&1);
            else {
                int in=1<<i,out=1<<((i+1)%3);
                d[lin(i,x)]=lin(i,q[j][x])^(((x&in)&&(x&out))?out:0);
            }
        }
        Table a=d;
        for(int x=0;x<8;x++){
            d[x]^=a[0];
            for(int e:{1,2,4})if(x&e)d[x]^=a[e]^a[0];
        }
        if(seen.insert(d).second)q.push_back(d);
    }
}
struct Solve {
    Mask m;
    Triple T{};
    int h[8][8]{};
    int rot, best, avail[9]{}, ys[8], deg[8]{};
    vector<int> active,holes,freeX;
    vector<Triple> *save;

    void emit(int z, Table mx){
        if(z<8){
            for(int a=0;a<8;a++)if(h[z][a]==mx[z]){
                T[2][z]=a;
                emit(z+1,mx);
            }
            return;
        }
        for(int v=0;v<(1<<(3*holes.size()));v++){
            for(int j=0;j<int(holes.size());j++)T[0][holes[j]]=(v>>(3*j))&7;
            Triple U;
            for(int i=0;i<3;i++)U[(rot+i)%3]=T[i];
            Table f=U[0];
            int b[3]={f[0],U[1][0],f[0]^U[1][0]};
            for(int i=0;i<3;i++)for(int x=0;x<8;x++){
                U[i][x]^=b[i];
                for(int j:{1,2,4})if(x&j)U[i][x]^=f[0]^f[j];
            }
            save->push_back(U);
        }
    }
    void next(int i,Table mx,int score){
        if(score+avail[i]<best+(save?0:1))return;
        if(i==8||deg[ys[i]]==0){
            if(save){
                require(i==8 && score==best);
                emit(0,mx);
            }else best=score;
            return;
        }
        int y=ys[i], n=0;
        int z[8],d[8];
        for(int x:active)if(m>>(8*x+y)&1){
            z[n]=x^y;d[n]=T[0][x]^(x|y);n++;
        }
        for(int a=0;a<(i?8:1);a++){
            T[1][y]=a;
            Table v=mx;
            int s=score;
            for(int j=0;j<n;j++){
                int r=z[j];
                if(++h[r][d[j]^a]>v[r]){s++;v[r]++;}
            }
            next(i+1,v,s);
            for(int j=0;j<n;j++)--h[z[j]][d[j]^a];
        }
    }
    int run(Mask M,int cap=0,vector<Triple>*out=nullptr){
        best=cap;
        save=out;
        rot=0;
        int low=9;
        for(int k=0;k<3;k++){
            Mask t=rotate(M,k);
            int r=0;
            for(int j=0;j<8;j++)if((t>>(8*j))&255)r++;
            if(r<low){low=r;rot=k;m=t;}
        }
        bool span[16]={true};
        for(int x=0;x<8;x++){
            if(!((m>>(8*x))&255)){holes.push_back(x);continue;}
            active.push_back(x);
            if(span[x+8])freeX.push_back(x);
            else for(int t=0;t<16;t++)if(span[t])span[t^(x+8)]=true;
        }
        if(save)require(low>=6&&low<=7&&int(freeX.size())==low-4);
        for(int y=0;y<8;y++){
            ys[y]=y;
            for(int x=0;x<8;x++)deg[y]+=m>>(8*x+y)&1;
        }
        sort(ys,ys+8,[&](int u,int v){return deg[u]>deg[v];});
        for(int i=7;i>=0;i--)avail[i]=avail[i+1]+deg[ys[i]];
        set<Table> seen;
        for(int w=0;w<(1<<(3*freeX.size()));w++){
            for(int j=0;j<int(freeX.size());j++)T[0][freeX[j]]=(w>>(3*j))&7;
            if(m==~Mask(0)){
                if(seen.count(T[0]))continue;
                mark(T[0],seen);
            }
            next(0,{},0);
        }
        return best;
    }
};
map<Mask,int> cached;
int upper(Mask m){
    if(cached.count(m))return cached.at(m);
    int a=Solve().run(m);
    vector<Mask> q{m};cached.emplace(m,a);
    for(size_t j=0;j<q.size();j++)for(int i=0;i<6;i++){
        Mask d=0;
        for(int x=0;x<8;x++)for(int y=0;y<8;y++)if(q[j]>>(8*x+y)&1){
            int X=lin(i,x),Y=lin(i,y);
            if(i==3)X^=1;
            if(i==4)swap(X,Y);
            if(i==5)X^=Y;
            d|=Mask(1)<<(8*X+Y);
        }
        if(cached.emplace(d,a).second)q.push_back(d);
        else require(cached.at(d)==a);
    }
    cout<<"mask "<<hex<<m<<dec<<" size "<<pc(m)<<" upper "<<a<<endl;
    return a;
}
using Lists=map<Table,vector<Triple>>;
map<Mask,Lists> sol;
const Lists &optima(Mask m){
    if(sol.count(m))return sol.at(m);
    vector<Triple> out;
    int cap=upper(m);
    Solve().run(m,cap,&out);
    Lists& r=sol[m];
    for(auto t:out){
        int n=0;
        for(int x=0;x<8;x++)for(int y=0;y<8;y++)
            if((m>>(8*x+y)&1)&&((t[0][x]^t[1][y]^t[2][x^y])==(x|y)))n++;
        require(n==cap);
        r[t[0]].push_back(t);
    }
    require(!out.empty());
    return r;
}
void audit(const Grid& s,int b){
    require(b<=108);
    auto easy=[](Mask t){return pc(t)==48||pc(t)==56;};
    Blocks a=split(s);
    require(count_if(a.begin(),a.end(),easy)>=b-105);
    int ct=0;
    for(int p=0;p<3;p++)for(int h=0;h<2;h++){
        Blocks u=split(s,p,h);
        if(!easy(u[0])||!easy(u[1]))continue;
        ct++;
        auto& A=optima(u[0]);auto& B=optima(u[1]);
        int fixed=upper(u[0])+upper(u[1]), best=0, pairs=0;
        for(auto& [f,ls]:A){
            if(!B.count(f))continue;
            for(auto& l:ls)for(auto& r:B.at(f)){
                ++pairs;
                int score=fixed;
                for(int x=0;x<8;x++){
                    Table hist{};
                    for(int y=0;y<8;y++){
                        if(u[2]>>(8*x+y)&1)hist[(x|y)^l[1][y]^r[2][x^y]]++;
                        if(u[3]>>(8*x+y)&1)hist[(x|y)^r[1][y]^l[2][x^y]]++;
                    }
                    score+=*max_element(hist.begin(),hist.end());
                }
                best=max(best,score);
            }
        }
        require(best<=106);
        cout<<"  common "<<p<<" high "<<h<<" pairs "<<pairs<<" maximum "<<best<<endl;
    }
    require(ct>=(b==107?1:3));
}
void witness(){
    const char *T[3]={"6963656799abcdef","0000000100020481","0000000100020488"};
    auto at=[&](int i,int x){int c=T[i][x];return c<='9'?c-'0':c-'a'+10;};
    int w=0;
    for(int x=0;x<16;x++)for(int y=0;y<16;y++)
        w+=((at(0,x)^at(1,y)^at(2,x^y))==(x|y));
    cout<<"witness "<<w<<endl;
    require(w==106);
}
int main(){
    witness();
    scalars();
    cout<<"eligible scalar tests "<<survivor.size()<<endl;
    auto G=representatives();
    cout<<"representatives "<<G.size()<<endl;
    int k=0;
    for(const Grid &s:G){
        int b=0;
        for(auto t:split(s))b+=upper(t);
        if(b>106){
            k++;
            cout<<"candidate "<<k<<" independent upper "<<b<<endl;
            audit(s,b);
        }
    }
    cout<<"verified candidates "<<k<<endl;
}
