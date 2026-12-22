// Exhaust every character subset of a small signed cross graph.
// Signs affect coefficients, but not the valid matching-kernel majorants.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
struct Edge {int x,y,soft;};
struct Witness {uint32_t required; int exponent; vector<int> off;};
int main(){
 int n,m;cin>>n>>m;assert(n<=12&&m<=26);
 vector<Edge> edges(m);vector<uint32_t> rows(n),cols(n);uint32_t soft=0;
 vector<vector<int>> index(n,vector<int>(n,-1)),adj(n,vector<int>(n));
 for(int e=0;e<m;e++){
  cin>>edges[e].x>>edges[e].y>>edges[e].soft;
  int i=edges[e].x,j=edges[e].y;assert(index[i][j]<0);
  index[i][j]=e;rows[i]|=1u<<e;cols[j]|=1u<<e;
  if(edges[e].soft)soft|=1u<<e;
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)cin>>adj[i][j];
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)assert(adj[i][j]==adj[j][i]);
 auto incident=[&](const vector<int>&v){
  int result=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
   if(adj[i][j]&&(find(v.begin(),v.end(),i)!=v.end()||find(v.begin(),v.end(),j)!=v.end()))result++;
  return result;
 };
 vector<Witness> pairs,triples;
 auto add=[&](vector<int> e,vector<Witness>&target){
  vector<int>x,y;uint32_t mask=0;
  for(int a:e){x.push_back(edges[a].x);y.push_back(edges[a].y);mask|=1u<<a;}
  auto xx=x,yy=y;sort(xx.begin(),xx.end());sort(yy.begin(),yy.end());
  if(unique(xx.begin(),xx.end())!=xx.end()||unique(yy.begin(),yy.end())!=yy.end())return;
  Witness w{mask,incident(x)+incident(y),{}};
  for(unsigned i=0;i<e.size();i++)for(unsigned j=0;j<e.size();j++)if(i!=j)w.off.push_back(index[x[i]][y[j]]);
  target.push_back(w);
 };
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
  add({i,j},pairs);
  for(int k=j+1;k<m;k++)add({i,j,k},triples);
 }
 auto cmp=[](const Witness&a,const Witness&b){return a.exponent<b.exponent;};
 stable_sort(pairs.begin(),pairs.end(),cmp);stable_sort(triples.begin(),triples.end(),cmp);
 array<int,64> primitive;
 for(int bits=0;bits<64;bits++){
  bool reach[3][3]={};int k=0;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)reach[i][j]=(bits>>(k++))&1;
  for(int a=0;a<3;a++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)reach[i][j]=reach[i][j]||(reach[i][a]&&reach[a][j]);
  bool three=true;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j&&!reach[i][j])three=false;
  if(three){primitive[bits]=(bits==63?6:0);continue;}
  int cycles=0;for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)cycles+=reach[i][j]&&reach[j][i];
  assert(cycles<=1);primitive[bits]=cycles?2:1;
 }
 map<tuple<int,int,int,int>,uint64_t> hist;
 map<int,uint64_t> star_counts;
 uint64_t n2=0,n3=0;
 const uint32_t end=1u<<m;
 for(uint32_t mask=0;mask<end;mask++){
  if(!mask){star_counts[0]++;continue;}
  const auto first=edges[__builtin_ctz(mask)];int degree=__builtin_popcount(mask);
  if(!(mask&~rows[first.x])||!(mask&~cols[first.y])){star_counts[degree]++;continue;}
  const int softness=__builtin_popcount(mask&soft);
  bool found=false;
  for(const auto&w:triples){
   if((mask&w.required)!=w.required)continue;
   int bits=0;
   for(unsigned k=0;k<w.off.size();k++)if(w.off[k]>=0&&(mask&(1u<<w.off[k])))bits|=1u<<k;
   int mult=primitive[bits];if(!mult)continue;
   hist[{3,w.exponent,mult,softness}]++;n3++;found=true;break;
  }
  if(found)continue;
  int best=1000;
  for(const auto&w:pairs){
   if(w.exponent>=best)break;
   if((mask&w.required)!=w.required)continue;
   bool cycle=w.off[0]>=0&&w.off[1]>=0&&(mask&(1u<<w.off[0]))&&(mask&(1u<<w.off[1]));
   best=min(best,w.exponent+2*int(cycle));
  }
  assert(best<1000);hist[{2,best,1,softness}]++;n2++;
 }
 uint64_t total=n2+n3;for(auto [k,v]:star_counts)total+=v;assert(total==end);
 cout<<"{\"subsets\":"<<total<<",\"two\":"<<n2<<",\"three\":"<<n3<<",\"stars\":{";
 bool sep=false;for(auto [k,v]:star_counts){if(sep)cout<<',';sep=true;cout<<'"'<<k<<"\":"<<v;}
 cout<<"},\"histogram\":[";sep=false;
 for(auto [key,count]:hist){if(sep)cout<<',';sep=true;auto [k,e,mult,s]=key;cout<<'['<<k<<','<<e<<','<<mult<<','<<s<<','<<count<<']';}
 cout<<"]}\n";
}
