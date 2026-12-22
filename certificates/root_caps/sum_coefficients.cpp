// Sum all 19 anchors in one pass over a shard with checked leaf multiplicities.
// The factor file gives rigorous upward-rounded integer bases for each anchor.
#include <gmpxx.h>
#include <zlib.h>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using cpp_int=mpz_class;
static void require(bool ok,const char *what){if(!ok){std::cerr<<what<<'\n';std::exit(2);}}
int main(int argc,char **argv){
 require(argc==4,"usage: sum histogram factors.txt checked-rows");
 std::ifstream input(argv[2]);int nb,n,dmax;uint64_t expected;
 require(bool(input>>nb>>n>>dmax>>expected),"factor header");
 require(nb>0&&nb<=32&&n>2&&n<=36&&dmax==20,"factor dimensions");
 std::vector<int> bits(nb);
 std::vector<std::vector<std::vector<cpp_int>>> powers(nb,std::vector<std::vector<cpp_int>>(160));
 for(int b=0;b<nb;b++){
  require(bool(input>>bits[b]),"factor endpoint");
  for(int j=0;j<160;j++){
   uint64_t base;require(bool(input>>base),"factor base");
   if(base){powers[b][j].resize(2*n+1);powers[b][j][0]=1;
    for(int v=1;v<=2*n;v++)powers[b][j][v]=powers[b][j][v-1]*base;
   }
  }
 }
 std::string extra;require(!(input>>extra),"trailing factor data");
 std::vector<std::array<std::array<cpp_int,2>,3>> sums(nb);
 std::array<std::array<cpp_int,2>,3> plain;
 std::array<uint64_t,3> leaves{};uint64_t rows=0;
 gzFile f=gzopen(argv[1],"rb");require(f,"open gzip");gzbuffer(f,1<<20);
 char buf[4096];require(gzgets(f,buf,sizeof(buf)),"histogram header");
 while(gzgets(f,buf,sizeof(buf))){
  const char *p=buf;while(*p&&(*p==','||std::isspace(*p)))++p;
  if(*p!='[')continue;
  std::vector<uint64_t> a;
  for(;*p;++p){
   if(std::isdigit(*p)){
    uint64_t x=0;
    do{require(x<=UINT64_MAX/10,"integer overflow");x=x*10+(*p-'0');++p;}while(std::isdigit(*p));
    a.push_back(x);--p;
   }else require(*p=='['||*p==']'||*p==','||std::isspace(*p),"invalid row character");
  }
  require(a.size()>=4&&(a.size()-4)%2==0,"row arity");
  int k=a[0],ex=a[1],mult=a[2];uint64_t count=a[3];
  require(k>=2&&k<=4&&ex>=0&&ex<65536&&mult==1&&count>0,"row scalar bounds");
  int nf=0,last=-1;
  for(size_t z=4;z<a.size();z+=2){
   int index=a[z],value=a[z+1];require(index>last&&index<160&&value>0&&value<=2*n,"signature entry");
   require(index<=dmax||(index>=80&&index<=80+dmax),"factor range");nf+=value;last=index;
  }
  require(nf==2*(n-k),"factor multiplicity");
  cpp_int coefficient=cpp_int(count)<< (ex/2);
  plain[k-2][ex%2]+=coefficient;
  require(UINT64_MAX-leaves[k-2]>=count,"leaf count overflow");leaves[k-2]+=count;
  for(int b=0;b<nb;b++){
   cpp_int term=coefficient;
   for(size_t z=4;z<a.size();z+=2){require(!powers[b][a[z]].empty(),"missing factor");term*=powers[b][a[z]][a[z+1]];}
   sums[b][k-2][ex%2]+=term;
  }
  ++rows;
  if(rows%1000000==0)std::cerr<<"rows="<<rows<<'\n';
 }
 int error=0;gzerror(f,&error);require(error==Z_OK||error==Z_STREAM_END,"gzip read failure");
 require(gzclose(f)==Z_OK,"gzip close");require(rows==std::stoull(argv[3]),"checked histogram row count");
 std::cout<<"{\"rows\":"<<rows<<",\"leaves\":["<<leaves[0]<<','<<leaves[1]<<','<<leaves[2]<<"],\"plain\":[";
 for(int k=0;k<3;k++){if(k)std::cout<<',';std::cout<<"[\""<<plain[k][0]<<"\",\""<<plain[k][1]<<"\"]";}
 std::cout<<"],\"tables\":[";
 for(int b=0;b<nb;b++){
  if(b)std::cout<<',';std::cout<<"{\"bits\":"<<bits[b]<<",\"sums\":[";
  for(int k=0;k<3;k++){if(k)std::cout<<',';std::cout<<"[\""<<sums[b][k][0]<<"\",\""<<sums[b][k][1]<<"\"]";}
  std::cout<<"]}";
 }
 std::cout<<"]}\n";
}
