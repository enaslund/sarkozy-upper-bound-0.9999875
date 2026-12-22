// Independent exhaustive reviewer. Primitive validity is checked by testing
// ordered blocks of size at most two, rather than computing reachability.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
struct Choice {unsigned need; int charge; array<unsigned,6> extra;};
int main(){
 int n,m;cin>>n>>m;assert(n<=12&&m<=26);
 vector<int>x(m),y(m),soft(m);vector<vector<int>>a(n,vector<int>(n));
 vector<vector<unsigned>>bit(n,vector<unsigned>(n));
 for(int k=0;k<m;k++){cin>>x[k]>>y[k]>>soft[k];assert(!bit[x[k]][y[k]]);bit[x[k]][y[k]]=1u<<k;}
 for(auto&r:a)for(auto&v:r)cin>>v;
 auto weight=[&](vector<int>v){int s=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
  if(a[i][j]&&(count(v.begin(),v.end(),i)||count(v.begin(),v.end(),j)))s++;return s;};
 vector<Choice>three;vector<array<int,3>>pair;
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
  if(x[i]==x[j]||y[i]==y[j])continue;
  pair.push_back({i,j,weight({x[i],x[j]})+weight({y[i],y[j]})});
  for(int k=j+1;k<m;k++){
   if(x[k]==x[i]||x[k]==x[j]||y[k]==y[i]||y[k]==y[j])continue;
   array<int,3>v{i,j,k};Choice c;c.need=(1u<<i)|(1u<<j)|(1u<<k);
   c.charge=weight({x[i],x[j],x[k]})+weight({y[i],y[j],y[k]});int t=0;
   for(int p=0;p<3;p++)for(int q=0;q<3;q++)if(p!=q)c.extra[t++]=bit[x[v[p]]][y[v[q]]];
   three.push_back(c);
  }
 }
 stable_sort(three.begin(),three.end(),[](auto&a,auto&b){return a.charge<b.charge;});
 array<int,64>mult{};
 for(int z=0;z<64;z++){
  bool e[3][3]{};int t=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)e[i][j]=(z>>(t++))&1;
  array<int,3>p{0,1,2};
  do {
   // Three singleton blocks: no backward arc.
   if(!e[p[1]][p[0]]&&!e[p[2]][p[0]]&&!e[p[2]][p[1]])mult[z]=1;
  }while(next_permutation(p.begin(),p.end()));
  if(mult[z])continue;
  do {
   // A two-vertex block followed by a singleton, or the reverse.
   if((!e[p[2]][p[0]]&&!e[p[2]][p[1]])||(!e[p[0]][p[2]]&&!e[p[1]][p[2]]))mult[z]=2;
  }while(next_permutation(p.begin(),p.end()));
  if(z==63)mult[z]=6;
 }
 map<tuple<int,int,int,int>,unsigned long long>h;map<int,unsigned long long>stars;
 unsigned long long two=0,triple=0;
 for(unsigned mask=0;mask<(1u<<m);mask++){
  vector<int>selected;int b=0;for(int k=0;k<m;k++)if(mask&(1u<<k)){selected.push_back(k);b+=soft[k];}
  bool row=true,col=true;for(int k:selected){row&=x[k]==x[selected[0]];col&=y[k]==y[selected[0]];}
  if(row||col){stars[selected.size()]++;continue;}
  bool done=false;
  for(auto&c:three){
   if((mask&c.need)!=c.need)continue;int z=0;
   for(int t=0;t<6;t++)if(mask&c.extra[t])z+=1<<t;
   if(!mult[z])continue;
   h[{3,c.charge,mult[z],b}]++;triple++;done=true;break;
  }
  if(done)continue;
  int best=1000;
  for(auto p:pair){int i=p[0],j=p[1];if(!(mask&(1u<<i))||!(mask&(1u<<j)))continue;
   int charge=p[2]+2*((mask&bit[x[i]][y[j]])&&(mask&bit[x[j]][y[i]]));best=min(best,charge);}
  assert(best<1000);h[{2,best,1,b}]++;two++;
 }
 cout<<"{\"subsets\":"<<(1u<<m)<<",\"two\":"<<two<<",\"three\":"<<triple<<",\"stars\":{";
 bool comma=false;for(auto [k,c]:stars){if(comma)cout<<',';comma=true;cout<<'"'<<k<<"\":"<<c;}
 cout<<"},\"histogram\":[";comma=false;
 for(auto [key,c]:h){if(comma)cout<<',';comma=true;auto[k,e,v,b]=key;cout<<'['<<k<<','<<e<<','<<v<<','<<b<<','<<c<<']';}
 cout<<"]}\n";
}
