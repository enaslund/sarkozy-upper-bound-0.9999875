// Exact segmented prime sieve and genuine budgeted block-start histograms.
// Floating sqrt is only a search seed; every returned square root is checked
// by exact integer inequalities. All certified quantities use integers.
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <tuple>
#include <vector>

using U=unsigned __int128;
constexpr unsigned LOG_BITS=40, WEIGHT_BITS=95, PRICE_BITS=16;
const U WEIGHT_UNIT=U(1)<<WEIGHT_BITS;
struct Bin {uint64_t lo,hi,n1,n3,loghi;};
struct Part {uint64_t lo,hi;};
struct Row {uint64_t count=0;U w2=0,w3=0,w4=0;};
using Key=std::tuple<unsigned,unsigned,unsigned,uint64_t>;
using Histogram=std::map<Key,Row>;

void require(bool ok,const char* s){if(!ok)throw std::runtime_error(s);}
std::string decimal(U x){if(!x)return "0";std::string s;while(x){s+=char('0'+x%10);x/=10;}std::reverse(s.begin(),s.end());return s;}
U ceil_div(U a,U b){require(b>0,"zero divisor");return a/b+(a%b!=0);}
uint64_t root128(U x){
  uint64_t y=static_cast<uint64_t>(sqrtl(static_cast<long double>(x)));
  while(U(y)*y>x)--y;
  while(U(y+1)*(y+1)<=x)++y;
  require(U(y)*y<=x&&U(y+1)*(y+1)>x,"integer root check");
  return y;
}
void add_checked(U& a,U b){U c=a+b;require(c>=a,"weight accumulator overflow");a=c;}

struct WorkerResult {
  Histogram hist;
  std::vector<uint64_t> counts1,counts3;
  uint64_t block_count=0,prime3=0,prime1=0;
  std::vector<uint64_t> maxlogs,maxcounts;
};

int main(int argc,char**argv){
 require(argc==6,"usage: exact_block_starts BINS PARTS BUDGETS OUT.csv COUNTS.csv");
 std::ifstream bi(argv[1]),pa(argv[2]),bu(argv[3]);
 require(bool(bi)&&bool(pa)&&bool(bu),"input unavailable");
 std::vector<Bin> bins;std::vector<Part> parts;std::vector<uint64_t> budgets;
 std::string line;std::getline(bi,line);
 require(line=="lo,hi,class1,class3,log_upper_2pow40","bad bin header");
 while(std::getline(bi,line)){
  std::replace(line.begin(),line.end(),',',' ');std::istringstream ss(line);Bin b;
  require(bool(ss>>b.lo>>b.hi>>b.n1>>b.n3>>b.loghi),"bad bin");
  require(b.lo%2==0&&b.hi%2==0&&b.lo<b.hi,"bad bin endpoints");
  require(bins.empty()||bins.back().hi==b.lo,"bin gap");bins.push_back(b);
 }
 std::getline(pa,line);require(line=="lo,hi","bad parts header");
 while(std::getline(pa,line)){
  std::replace(line.begin(),line.end(),',',' ');std::istringstream ss(line);Part p;
  require(bool(ss>>p.lo>>p.hi),"bad part");
  require(p.lo%2==0&&p.hi%2==0&&p.lo<p.hi,"bad part endpoints");
  require(parts.empty()||parts.back().hi==p.lo,"part gap");parts.push_back(p);
 }
 while(std::getline(bu,line)){if(!line.empty())budgets.push_back(std::stoull(line));}
 require(!bins.empty()&&!parts.empty()&&!budgets.empty(),"empty inputs");
 require(bins.front().lo==parts.front().lo&&bins.back().hi==parts.back().hi,"coverage mismatch");
 const uint64_t stop=parts.back().hi;
 uint64_t root=root128(stop-1);
 std::vector<uint8_t> composite(root+1,0);
 std::vector<uint64_t> primes;
 for(uint64_t p=2;p<=root;++p){
  if(composite[p])continue;
  if(p>2)primes.push_back(p);
  if(p*p<=root)for(uint64_t q=p*p;q<=root;q+=p)composite[q]=1;
 }
 std::atomic<size_t> next{0};std::mutex loglock;
 WorkerResult results[2];
 auto work=[&](unsigned who){
  auto& result=results[who];
  result.counts1.resize(bins.size());result.counts3.resize(bins.size());
  result.maxlogs.resize(budgets.size());result.maxcounts.resize(budgets.size());
  for(;;){
   size_t part_id=next.fetch_add(1);if(part_id>=parts.size())break;
   Part part=parts[part_id];
   std::vector<uint64_t> sums(budgets.size()),starts(budgets.size()),ns(budgets.size());
   std::vector<size_t> start_bins(budgets.size());
   auto close=[&](unsigned budget_id){
    if(!ns[budget_id])return;
    uint64_t b=starts[budget_id],sum=sums[budget_id];
    require(sum<=budgets[budget_id],"actual logarithmic budget exceeded");
    uint64_t bucket=static_cast<uint64_t>(ceil_div(U(sum)<<PRICE_BITS,budgets[budget_id]));
    require(bucket>0&&bucket<=(1u<<PRICE_BITS),"price bucket range");
    Row& row=result.hist[Key(budget_id,static_cast<unsigned>(part_id),static_cast<unsigned>(start_bins[budget_id]),bucket)];
    ++row.count;
    add_checked(row.w2,ceil_div(WEIGHT_UNIT,b));
    uint64_t sq=root128(U(b)<<64);
    add_checked(row.w3,ceil_div(U(1)<<127,U(b)*sq));
    add_checked(row.w4,ceil_div(WEIGHT_UNIT,U(b)*b));
    ++result.block_count;
    result.maxlogs[budget_id]=std::max(result.maxlogs[budget_id],sum);
    result.maxcounts[budget_id]=std::max(result.maxcounts[budget_id],ns[budget_id]);
    sums[budget_id]=ns[budget_id]=0;
   };
   size_t bin_id=std::upper_bound(bins.begin(),bins.end(),part.lo,
       [](uint64_t x,const Bin&b){return x<b.hi;})-bins.begin();
   // Find the first half-open bin with hi>part.lo.
   while(bin_id&&bins[bin_id-1].hi>part.lo)--bin_id;
   while(bin_id<bins.size()&&bins[bin_id].hi<=part.lo)++bin_id;
   constexpr uint64_t segment_odds=1u<<20;
   for(uint64_t lo=part.lo+1;lo<part.hi;lo+=2*segment_odds){
    uint64_t count=std::min(segment_odds,(part.hi-lo+1)/2),end=lo+2*count;
    std::vector<uint8_t> marked(count,0);
    for(uint64_t p:primes){
     if(p*p>=end)break;
     uint64_t first=std::max(p*p,((lo+p-1)/p)*p);
     if(first%2==0)first+=p;
     for(uint64_t index=(first-lo)/2;index<count;index+=p)marked[index]=1;
    }
    for(uint64_t i=0;i<count;++i)if(!marked[i]){
     uint64_t p=lo+2*i;while(p>=bins[bin_id].hi)++bin_id;
     require(p>=bins[bin_id].lo&&p<bins[bin_id].hi,"prime bin mismatch");
     if(p%4==1){++result.counts1[bin_id];++result.prime1;continue;}
     ++result.counts3[bin_id];++result.prime3;
     uint64_t log= bins[bin_id].loghi;
     for(unsigned h=0;h<budgets.size();++h){
      require(log<=budgets[h],"singleton does not fit chosen true budget");
      if(sums[h]>budgets[h]-log)close(h);
      if(!ns[h]){starts[h]=p;start_bins[h]=bin_id;}
      sums[h]+=log;++ns[h];
     }
    }
   }
   for(unsigned h=0;h<budgets.size();++h)close(h);
   std::lock_guard<std::mutex> guard(loglock);
   std::cerr<<"completed part "<<part_id<<" ["<<part.lo<<","<<part.hi<<")\n";
  }
 };
 std::thread first(work,0),second(work,1);first.join();second.join();
 Histogram hist=std::move(results[0].hist);
 for(const auto& [key,row]:results[1].hist){auto& target=hist[key];target.count+=row.count;
  add_checked(target.w2,row.w2);add_checked(target.w3,row.w3);add_checked(target.w4,row.w4);}
 std::ofstream out(argv[4]);out<<"budget_id,part_id,first_bin,price_bucket,blocks,w2_2pow95,w3_2pow95,w4_2pow95\n";
 for(const auto& [key,row]:hist){auto [h,p,b,k]=key;
  out<<h<<','<<p<<','<<b<<','<<k<<','<<row.count<<','<<decimal(row.w2)<<','<<decimal(row.w3)<<','<<decimal(row.w4)<<'\n';}
 std::ofstream co(argv[5]);co<<"lo,hi,class1,class3\n";
 uint64_t n1=0,n3=0;
 for(size_t j=0;j<bins.size();++j){uint64_t a=results[0].counts1[j]+results[1].counts1[j],b=results[0].counts3[j]+results[1].counts3[j];
  require(a==bins[j].n1&&b==bins[j].n3,"independent prime-count mismatch");
  co<<bins[j].lo<<','<<bins[j].hi<<','<<a<<','<<b<<'\n';n1+=a;n3+=b;}
 std::cout<<"{\"status\":\"PASS_EXACT_PRIME_BLOCK_STARTS\",\"threads\":2,\"class1\":"<<n1
          <<",\"class3\":"<<n3<<",\"histogram_rows\":"<<hist.size()<<",\"budget_count\":"<<budgets.size()
          <<",\"parts\":"<<parts.size()<<",\"log_bits\":"<<LOG_BITS<<",\"weight_bits\":"<<WEIGHT_BITS
          <<",\"price_bits\":"<<PRICE_BITS<<",\"budgets\":[";
 for(unsigned h=0;h<budgets.size();++h){if(h)std::cout<<',';
  std::cout<<"{\"log_budget_integer\":"<<budgets[h]<<",\"max_used_log_integer\":"
      <<std::max(results[0].maxlogs[h],results[1].maxlogs[h])<<",\"max_factor_count\":"
      <<std::max(results[0].maxcounts[h],results[1].maxcounts[h])<<'}';}
 std::cout<<"]}\n";
}
