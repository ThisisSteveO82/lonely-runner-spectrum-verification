// Stage 4: same exact root coverage, with last-slot intersection and stack clauses.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint32_t;using L=uint64_t;constexpr int N=10,C=1<<N;
using V=array<U,N>;
struct Bits{
 array<L,C/64> a{};
 bool any()const{for(auto v:a)if(v)return true;return false;}
 bool has(int b)const{return (a[b/64]>>(b%64))&1;}
 void set(int b){a[b/64]|=1ULL<<(b%64);}
 void clear(int b){a[b/64]&=~(1ULL<<(b%64));}
 void minus(const Bits&b){for(int i=0;i<C/64;i++)a[i]&=~b.a[i];}
 void meet(const Bits&b){for(int i=0;i<C/64;i++)a[i]&=b.a[i];}
 int pop()const{int n=0;for(auto v:a)n+=__builtin_popcountll(v);return n;}
};
Bits z[N][2];vector<Bits> masks;int pow3[N];
void init(){int p=1;for(int j=0;j<N;j++){pow3[j]=p;p*=3;for(int a=0;a<C;a++)z[j][(a>>j)&1].set(a);}masks.resize(p);for(int c=0;c<p;c++){auto &b=masks[c];b.a.fill(~0ULL);int q=c;for(int j=0;j<N;j++){int r=q%3;q/=3;if(r)b.meet(z[j][r-1]);}}}
U fold(L x,U m){U r=x%m;return min(r,m-r);}
vector<U> inverses(U m){vector<U>a(m);for(U x=1;x<m;x++)if(gcd(x,m)==1){int64_t b=x,c=m,s=1,t=0;while(c){int64_t q=b/c,k=b-q*c;b=c;c=k;k=s-q*t;s=t;t=k;}s%=m;if(s<0)s+=m;a[x]=s;assert((L)a[x]*x%m==1);}return a;}
V canon(V x,U m,const vector<U>&inv){sort(x.begin(),x.end());V best;best.fill(UINT32_MAX);U old=UINT32_MAX;for(U a:x)if(inv[a]&&a!=old){old=a;V y;for(int i=0;i<N;i++)y[i]=fold((L)x[i]*inv[a],m);sort(y.begin(),y.end());best=min(best,y);}assert(find(best.begin(),best.end(),1)!=best.end());return best;}
bool product(V x){sort(x.begin(),x.end());for(int e=0;e<N;e++){U a=x[e==0?1:0];int j=0;bool ok=true;for(int i=0;i<N;i++)if(i!=e){if(x[i]!=(L)a*(++j)){ok=false;break;}}if(ok)return true;}return false;}
bool parity_exclude(const V&x,U m){for(U d=2;m%d==0;d*=2){int w=0;for(U a:x){U q=d/gcd(a,d);if(q>1)w+=q==2?2:1;}if(w<4)return true;}return false;}
struct Edge {U bit,u;V target;};
struct Certificate { vector<U> witness,shorts; vector<Edge> edges; vector<pair<U,U>> cuts; };
struct Count{L lifts=0,witness=0,parity=0,directions=0,invalid=0,product=0,surv=0;};
struct Rec{U mod,t; V v;};
void emit_dir(V w,U mod,U t,Count&c,vector<Rec>&dirs){U g=0;for(U a:w)g=gcd(g,a);assert(g);for(U &a:w)a/=g;sort(w.begin(),w.end());if(w[0]==0||adjacent_find(w.begin(),w.end())!=w.end()){c.invalid++;return;}if(product(w)){c.product++;return;}c.directions++;dirs.push_back({mod,t,w});}
// For early levels precompute the two-bit witness restrictions: 0 either,
// 1 lift bit 0 only, 2 lift bit 1 only. Larger moduli use direct arithmetic.
struct Table{U m,stride;vector<uint8_t>a;Table(U t,bool direct):m(t),stride(t/2+1){if(direct||t>8192)return;a.resize((L)((m+1)/2)*stride);for(U s=1;s<=m;s+=2)for(U x=0;x<stride;x++){U f=fold((L)s*x,2*m);a[(L)(s/2)*stride+x]=10ULL*f<2*m?2:10ULL*(m-f)<2*m?1:0;}}};
void lift(const V&x,U m,const vector<U>&inv,const Table&T,vector<V>&out,Count&c,vector<Rec>&dirs,bool direct,Certificate &cert){
 U mod=2*m;int pivot=find(x.begin(),x.end(),1)-x.begin();assert(pivot<N);Bits live;L before_short=c.directions+c.invalid+c.product;
 if(direct){
  for(int a=0;a<C;a++){
   if(!(m&1)&&((a>>pivot)&1))continue;
   c.lifts++;V y;for(int j=0;j<N;j++)y[j]=fold(x[j]+((a>>j&1)?m:0),mod);
   int odd=0;for(U u:y)odd+=u&1;
   if(!odd||odd==N){c.parity++;continue;}
   U exponent=1,cut=0;
   for(U d=2;mod%d==0;d*=2,exponent++){
     int weight=0;
     for(U u:y){U q=d/gcd(u,d); if(q>1)weight+=q==2?2:1;}
     if(weight<4){cut=exponent;break;}
   }
   if(cut){c.parity++;cert.cuts.push_back({(U)a,cut});continue;}
   live.set(a);
  }
 }else{
  live.a.fill(~0ULL);if(!(m&1))live.meet(z[pivot][0]);
  for(int j=1;j<N;j++)if(x[j]==x[j-1]){Bits b=z[j-1][1];b.meet(z[j][0]);live.minus(b);}
  // Midpoint has only one folded lift at even m.
  for(int j=0;j<N;j++)if(2*x[j]==m)live.meet(z[j][0]);
  int init=live.pop();c.lifts+=init;
  if(m&1){int oddmask=0;for(int j=0;j<N;j++)if(x[j]&1)oddmask|=1<<j;for(int a=0;a<C;a++)if(live.has(a)){int n=__builtin_popcount((unsigned)(oddmask^a));if(n<2||n==N)live.clear(a);}}
  else{U d=m&-m;int mask=0,base=0;for(int j=0;j<N;j++)if(x[j]%d==0){mask|=1<<j;if((x[j]/d)&1)base|=1<<j;}int outside=N-__builtin_popcount((unsigned)mask);if(outside<4){for(int a=0;a<C;a++)if(live.has(a)&&outside+2*__builtin_popcount((unsigned)((base^a)&mask))<4)live.clear(a);}}
  c.parity+=init-live.pop();
 }
 int initial_live=live.pop();
 auto shortcheck=[&](U t){if(!live.any())return;int mask=0;V w;
  for(int j=0;j<N;j++){
   U a=fold((L)t*x[j],mod),b=direct?fold((L)t*(x[j]+m),mod):m-a;
   if(95ULL*a<=mod)w[j]=a;
   else if(95ULL*b<=mod){w[j]=b;mask|=1<<j;}
   else return;
  }
  if(live.has(mask)){live.clear(mask);cert.shorts.push_back(t);emit_dir(w,mod,t,c,dirs);}
  // A midpoint parent yields equal lifted coordinates, but neither midpoint
  // lift can be short for odd t except if m is tiny; inequality still exact.
 };
 // A normalized coordinate 1 is fixed on the even-modulus lift. Consequently
 // only odd t <= m_new/95 can be short; only t >= m_new/10 can witness.
 if(m&1){for(U t=1;t<=m&&live.any();t+=2)shortcheck(t);}
 else for(U t=1;95ULL*t<=mod&&live.any();t+=2)shortcheck(t);
 U from=(m&1)?1:(mod+9)/10;if(!(from&1))from++;
 for(U t=from;t<=m&&live.any();t+=2){
  if(direct){Bits cand=live;for(int j=0;j<N&&cand.any();j++)for(int b=0;b<2;b++)if(10ULL*fold((L)t*(x[j]+b*m),mod)<mod)cand.minus(z[j][b]);if(cand.any())cert.witness.push_back(t);live.minus(cand);}
  else{int code=0;if(!T.a.empty()){const uint8_t*r=T.a.data()+(L)(t/2)*T.stride;for(int j=0;j<N;j++)code+=r[x[j]]*pow3[j];}
   else for(int j=0;j<N;j++){U a=fold((L)t*x[j],mod);if(10ULL*a<mod)code+=2*pow3[j];else if(10ULL*(m-a)<mod)code+=pow3[j];}live.minus(masks[code]);}
 }
 L nshort=c.directions+c.invalid+c.product-before_short;assert((L)initial_live>=nshort+(L)live.pop());c.witness+=initial_live-nshort-live.pop();
 for(int a=0;a<C;a++)if(live.has(a)){V y;for(int j=0;j<N;j++)y[j]=fold(x[j]+((a>>j&1)?m:0),mod);V target=canon(y,mod,inv);out.push_back(target);c.surv++;U u=0;for(U d:y)if(inv[d]){V zz;for(int j=0;j<N;j++)zz[j]=fold((L)y[j]*inv[d],mod);sort(zz.begin(),zz.end());if(zz==target){u=inv[d];break;}}assert(u&&u%2);cert.edges.push_back({(U)a,u,target});}
}
vector<V> root_exhaustive(U p,bool direct){auto inv=inverses(p);vector<V>out;L visited=0,raw=0;V x{};
 if(p==2){for(int n=2;n<N;n++){V y{};fill(y.end()-n,y.end(),1);out.push_back(y);}cerr<<"ROOT p 2 visited 11 witnessless "<<out.size()<<" unique "<<out.size()<<"\n";return out;}
 auto rec=[&](auto&&self,int i,U a)->void{if(i==N){visited++;for(U t=1;t<=p/2;t++){bool ok=true;for(U r:x)if(10ULL*fold((L)t*r,p)<p){ok=false;break;}if(ok)return;}raw++;out.push_back(canon(x,p,inv));return;}for(U j=a;j<=p/2;j++){x[i]=j;self(self,i+1,j);}};
 if(direct)rec(rec,0,1);else{x[0]=1;rec(rec,1,1);}
 sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());cerr<<"ROOT p "<<p<<" visited "<<visited<<" witnessless "<<raw<<" unique "<<out.size()<<"\n";return out;
}
using M128=unsigned __int128;
int pop128(M128 x){return __builtin_popcountll((L)x)+__builtin_popcountll((L)(x>>64));}
int first128(M128 x){assert(x);L a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((L)(x>>64));}
vector<V> roots(U p,bool direct){
 if(direct||p==2)return root_exhaustive(p,direct);
 int h=p/2;auto inv=inverses(p);vector<M128> W(h+1),B(h+1);
 for(int x=1;x<=h;x++)for(int t=1;t<=h;t++)if(10ULL*fold((L)t*x,p)>=p)W[x]|=(M128)1<<t;else B[t]|=(M128)1<<x;
 vector<V>out;L visits=0,supports=0,expanded=0;
 #pragma omp parallel num_threads(2)
 {vector<V>local;L nvis=0,nsup=0,nexp=0;
 #pragma omp for schedule(dynamic,1)
 for(int b=2;b<=h;b++){
  if(fold(inv[b],p)<(U)b)continue;
  vector<M128> good(h+1);for(int i=1;i<=h;i++)for(int j=b+1;j<=h;j++)if(i!=j&&min(fold((L)i*inv[j],p),fold((L)j*inv[i],p))>=(U)b)good[i]|=(M128)1<<j;
  vector<U>chosen={1,(U)b};V x{};
  auto emit=[&](){nsup++;auto mul=[&](auto&&self,int i,int pos)->void{if(i+1==(int)chosen.size()){for(int j=pos;j<N;j++)x[j]=chosen[i];local.push_back(canon(x,p,inv));nexp++;return;}
   for(int k=1;k<=N-pos-((int)chosen.size()-i-1);k++){for(int j=0;j<k;j++)x[pos+j]=chosen[i];self(self,i+1,pos+k);}};mul(mul,0,0);};
  auto expand=[&](auto&&self,M128 av)->void{emit();if(chosen.size()==N)return;while(av){int v=first128(av);av&=av-1;chosen.push_back(v);self(self,av&good[v]);chosen.pop_back();}};
  auto search=[&](auto&&self,M128 av,M128 w)->void{
   nvis++;if(!w){expand(expand,av);return;}int left=N-chosen.size();if(left==0)return;
   if(left==1){M128 common=av;for(M128 zz=w;zz&&common;zz&=zz-1)common&=B[first128(zz)];
      while(common){int v=first128(common);common&=common-1;chosen.push_back(v);emit();chosen.pop_back();}
      return;
   }
   int best=INT_MAX;M128 clause=0;struct Clause{int n;M128 a;};Clause cs[128];int nc=0;for(M128 z=w;z;z&=z-1){int t=first128(z);M128 a=av&B[t];int n=pop128(a);if(!n)return;if(n<best){best=n;clause=a;}cs[nc++]={n,a};}
   sort(cs,cs+nc,[](auto&a,auto&b){return a.n<b.n;});M128 used=0;int pack=0;for(int j=0;j<nc;j++){auto[n,a]=cs[j];if(!(used&a)){used|=a;if(++pack>left)return;}}
   // Partition by the first chosen member of a still-unhit clause.
   while(clause){int v=first128(clause);M128 bit=(M128)1<<v;clause&=clause-1;av&=~bit;chosen.push_back(v);self(self,av&good[v],w&W[v]);chosen.pop_back();}
  };
  search(search,good[1]&good[b],W[1]&W[b]);
 }
 #pragma omp critical
 {out.insert(out.end(),local.begin(),local.end());visits+=nvis;supports+=nsup;expanded+=nexp;}
 }
 sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());cerr<<"ROOT p "<<p<<" visited "<<visits<<" witnessless "<<expanded<<" unique "<<out.size()<<"\n";cerr<<"SUPPORTS "<<supports<<"\n";return out;
}
int main(int argc,char**argv){assert(argc>=4);U p=stoul(argv[1]);int depth=stoi(argv[2]);bool direct=stoi(argv[3]);assert(direct);size_t cap=argc>4?stoull(argv[4]):3000000;assert((p==2||(p>=11&&p<=251))&&depth>=0&&depth<=16);for(U d=2;d*d<=p;d++)assert(p%d);init();auto cur=roots(p,direct);U m=p;set<V> all;
 // Optional deterministic root partition (index, count). Without it, use all roots.
 if(argc>5){size_t i=stoull(argv[5]),n=argc>6?stoull(argv[6]):1;assert(i<cur.size()&&n&&i+n<=cur.size());cerr<<"PART start "<<i<<" count "<<n<<"\n";cur=vector<V>(cur.begin()+i,cur.begin()+i+n);}
 for(int k=0;k<depth&&!cur.empty();k++){
 U mod=2*m;auto inv=inverses(mod);Table tab(m,direct);vector<V>next;vector<Rec>dirs;Count sum;vector<Certificate> certs(cur.size());
 #pragma omp parallel num_threads(2)
 {vector<V>local;vector<Rec>dd;Count c;
  #pragma omp for schedule(dynamic,32)
  for(size_t i=0;i<cur.size();i++)lift(cur[i],m,inv,tab,local,c,dd,direct,certs[i]);
  #pragma omp critical
  {next.insert(next.end(),local.begin(),local.end());dirs.insert(dirs.end(),dd.begin(),dd.end());sum.lifts+=c.lifts;sum.witness+=c.witness;sum.parity+=c.parity;sum.directions+=c.directions;sum.invalid+=c.invalid;sum.product+=c.product;sum.surv+=c.surv;}
 }
 assert(sum.lifts==sum.witness+sum.parity+sum.directions+sum.invalid+sum.product+sum.surv);
 sort(dirs.begin(),dirs.end(),[](auto&a,auto&b){return tie(a.v,a.t)<tie(b.v,b.t);});for(auto&r:dirs){all.insert(r.v);cerr<<"DIR "<<r.mod<<" "<<r.t;for(U a:r.v)cerr<<" "<<a;cerr<<"\n";}
 sort(next.begin(),next.end());next.erase(unique(next.begin(),next.end()),next.end());cerr<<"LEVEL "<<mod<<" parents "<<cur.size()<<" lifts "<<sum.lifts<<" witness "<<sum.witness<<" parity "<<sum.parity<<" directions "<<sum.directions<<" invalid "<<sum.invalid<<" product "<<sum.product<<" live "<<sum.surv<<" unique "<<next.size()<<"\n";
 
 // Emit all data for a verifier that checks *all* 1024 assignments.
 string path="p17_data/cert_"+to_string(mod)+".txt";
 ofstream os(path);os<<m<<" "<<cur.size()<<" "<<next.size()<<"\n";
 for(auto&v:next){for(U a:v)os<<a<<" ";os<<"\n";}
 for(size_t i=0;i<cur.size();i++){
   auto &x=cur[i];auto &c=certs[i];c.witness.push_back(m);
   if(m%2==0){
      U mask=0;for(int j=0;j<N;j++)if(x[j]%2)mask|=1u<<j;
      size_t nw=c.witness.size();for(size_t j=0;j<nw;j++)c.witness.push_back(((L)c.witness[j]*(1+m))%mod);
      size_t ns=c.shorts.size();for(size_t j=0;j<ns;j++)c.shorts.push_back(((L)c.shorts[j]*(1+m))%mod);
      size_t ne=c.edges.size();for(size_t j=0;j<ne;j++){auto e=c.edges[j];c.edges.push_back({e.bit^mask,(U)((L)e.u*(1+m)%mod),e.target});}
      size_t nc=c.cuts.size();for(size_t j=0;j<nc;j++){auto e=c.cuts[j];c.cuts.push_back({e.first^mask,e.second});}
   }
   for(U a:x)os<<a<<" ";os<<"| ";
   for(U t:c.witness)os<<t<<" ";os<<"| ";
   for(U t:c.shorts)os<<t<<" ";os<<"| ";
   for(auto&e:c.edges){auto it=lower_bound(next.begin(),next.end(),e.target);assert(it!=next.end()&&*it==e.target);os<<e.bit<<" "<<e.u<<" "<<(it-next.begin())<<" ";}
   os<<"| ";for(auto&cut:c.cuts)os<<cut.first<<" "<<cut.second<<" ";
   os<<"\n";
 }
 cur=move(next);m=mod;if(cur.size()>cap){cerr<<"STOP cap\n";break;}
 }
 // Store unresolved classes only for reasonably small runs; never claim closure on cap.
 if(cur.size()<=100000||depth==0)for(auto&v:cur){for(U a:v)cout<<a<<' ';cout<<'\n';}else cerr<<"OUTPUT omitted for large unresolved frontier\n";
 cerr<<"FINAL p "<<p<<" modulus "<<m<<" unresolved "<<cur.size()<<" distinct_directions "<<all.size()<<"\n";return !cur.empty();
}
