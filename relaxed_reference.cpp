#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
struct Stats {U raw=0, pruned=0, leaves=0, products=0, other=0, nodes=0;};
int N=10,K=9;
U factorial(int x){U z=1;for(int j=2;j<=x;j++) z*=j;return z;}
struct Search {
 int r,s,u[10],w[10],rem[10],mask=0;
 Stats st;
 int available(int q) const {return rem[q];}
 U subtree(int depth) const {
   // All remaining signs free, including the first coordinate.
   U z=factorial(N-depth);
   for(int a=1;a<=K;a++)z/=factorial(rem[a]);
   return z << (N-depth);
 }
 bool possible_zero(int a,int b,int depth)const{
   int aa=abs(a),bb=abs(b);
   for(int k=depth;k<N;k++){
     int q=bb*u[k];
     if(q%aa==0){q/=aa;if(q<=K&&q>=1)return true;}
   }return false;
 }
 bool partial_ok(int d)const {
   // All pairs assigned to date; both coalescence signs.
   for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)for(int e:{1,-1}){
     int a=u[i]-e*u[j],b=w[i]-e*w[j];
     if(!a){if(!b)return false;continue;} // identical forms or the u line
     if(!b)continue; // the w line
     int z[10],g=0,hi=0;
     bool zero=false;
     for(int k=0;k<d;k++){z[k]=abs(a*w[k]-b*u[k]);if(!z[k]){zero=true;break;}}
     if(zero||possible_zero(a,b,d))continue;
     // All completions on this coalescence line have nonzero coordinates.
     // A primitive support 1,...,K implies all abs values = m*(one of 1,...,K).
     for(int k=0;k<d;k++){g=gcd(g,z[k]);hi=max(hi,z[k]);}
     if(hi>K*g)return false;
     if(d==N) for(int h=1;h<=K;h++) if(find(z,z+N,h*g)==z+N) return false;
     // Full support is checked above; no partial duplicate test.
     
   }return true;
 }
 bool product()const {
   for(int exclude:{r-1,K}){
     int ref=(exclude==0?1:0);bool ok=true;
     for(int i=0;i<N;i++)if(i!=exclude&&u[ref]*w[i]!=w[ref]*u[i]){ok=false;break;}
     if(ok)return true;
   }return false;
 }
 void dfs(int depth){
   st.nodes++;
   if(!partial_ok(depth)){st.pruned+=subtree(depth);return;}
   if(depth==N){
     st.leaves++;
     if(product()){st.products++;return;}
     st.other++;
     #pragma omp critical
     {cout<<"OTHER "<<r<<" "<<s;for(int i=0;i<N;i++)cout<<" "<<w[i];cout<<"\n";}
     return;
   }
   for(int a=1;a<=K;a++)if(rem[a]){
      --rem[a];if(!rem[a])mask&=~(1<<a);
      w[depth]=a;dfs(depth+1);
      {w[depth]=-a;dfs(depth+1);}
      ++rem[a];mask|=1<<a;
   }
 }
 Stats run(int rr,int ss){
   r=rr;s=ss;mask=0;
   for(int i=1;i<=K;i++){u[i-1]=i;rem[i]=1;mask|=1<<i;}
   u[K]=r;rem[s]++;
   st.raw=subtree(0);
   dfs(0);
   assert(st.raw==st.pruned+st.leaves);
   return st;
 }
};
int main(int argc,char**argv){
 if(argc>1)N=stoi(argv[1]);assert(N==9||N==10);K=N-1;
 vector<pair<int,int>> jobs;for(int r=1;r<=K;r++)for(int s=1;s<=K;s++)jobs.emplace_back(r,s);
 if(argc==4)jobs={{stoi(argv[2]),stoi(argv[3])}};
 Stats sum;
 #pragma omp parallel for schedule(dynamic,1) num_threads(8)
 for(size_t j=0;j<jobs.size();j++){
   Search p;auto[r,s]=jobs[j];auto c=p.run(r,s);
   #pragma omp critical
   {cerr<<r<<" "<<s<<" raw "<<c.raw<<" pruned "<<c.pruned<<" leaves "<<c.leaves<<" product "<<c.products<<" other "<<c.other<<" nodes "<<c.nodes<<"\n";
   sum.raw+=c.raw;sum.pruned+=c.pruned;sum.leaves+=c.leaves;sum.products+=c.products;sum.other+=c.other;sum.nodes+=c.nodes;}
 }
 cerr<<"FINAL D "<<N<<" raw "<<sum.raw<<" pruned "<<sum.pruned<<" leaves "<<sum.leaves<<" product "<<sum.products<<" other "<<sum.other<<" nodes "<<sum.nodes<<"\n";
 return sum.other!=0;
}
