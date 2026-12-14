#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=unsigned long long;
struct Pt{
 int x,y,z;
 Pt operator-(Pt b)const{return {x-b.x,y-b.y,z-b.z};}
 int dot(Pt b)const{return x*b.x+y*b.y+z*b.z;}
 Pt cross(Pt b)const{return {y*b.z-z*b.y,z*b.x-x*b.z,x*b.y-y*b.x};}
};
struct Node{
 int u,v,idx;
 bool operator<(Node b)const{return u<b.u||(u==b.u&&v<b.v);}
 bool operator==(Node b)const{return u==b.u&&v==b.v;}
};
int turn(Node a,Node b,Node c){return (b.u-a.u)*(c.v-a.v)-(b.v-a.v)*(c.u-a.u);}
vector<Node> boundary(vector<Node> p){
 sort(p.begin(),p.end());p.erase(unique(p.begin(),p.end()),p.end());
 assert(p.size()>=3);
 vector<Node> out;
 for(auto z:p){
  while(out.size()>=2&&turn(out[out.size()-2],out.back(),z)<=0)out.pop_back();
  out.push_back(z);
 }
 const auto pivot=out.size();
 for(int j=int(p.size())-2;j>=0;--j){
  Node z=p[j];
  while(out.size()>pivot&&turn(out[out.size()-2],out.back(),z)<=0)out.pop_back();
  out.push_back(z);
 }
 out.pop_back();assert(out.size()>=3);
 return out;
}
int fee(int a,int b,unsigned mask){
 int l=a,r=0,d=b,t=0,n=0;
 vector<Node> corners;
 while(mask){
  int idx=__builtin_ctz(mask);mask&=mask-1;
  const int x=idx%a,y=idx/a;
  l=min(l,x);r=max(r,x+1);d=min(d,y);t=max(t,y+1);
  ++n;
  for(int u=x;u<=x+1;u++)for(int v=y;v<=y+1;v++)corners.push_back({u,v,idx});
 }
 auto h=boundary(corners);
 int twice=0;
 for(int i=2;i<(int)h.size();++i)twice+=turn(h[0],h[i-1],h[i]);
 int w=twice-2*n+(r-l<a)+(t-d<b);
 assert(w>=0 && ((w==0)==(n==a*b)));
 return w;
}
struct Table{
 vector<int> cost;
 vector<unsigned> by_cost[4];
};
Table tabs[5][5];
Table& table(int a,int b){
 Table& T=tabs[a][b];
 if(!T.cost.empty())return T;
 T.cost.assign(1<<(a*b),100);
 for(unsigned m=1;m<T.cost.size();++m){
  int w=T.cost[m]=fee(a,b,m);
  if(w<=3)T.by_cost[w].push_back(m);
 }
 return T;
}
bool connected(U mask,int a,int b,int c){
 U seen=mask&(-mask),fringe=seen;
 const int h=a*b;
 while(fringe){
  int i=__builtin_ctzll(fringe);fringe&=fringe-1;
  int x=i%a,y=i/a%b,z=i/h;
  auto visit=[&](int j){U bit=1ULL<<j;if((mask&bit)&&!(seen&bit)){seen|=bit;fringe|=bit;}};
  if(x)visit(i-1);if(x+1<a)visit(i+1);
  if(y)visit(i-a);if(y+1<b)visit(i+a);
  if(z)visit(i-h);if(z+1<c)visit(i+h);
 }
 return seen==mask;
}
// Sum tetrahedron determinants from a corner of P, once per maximal supporting plane.
int vol6(U mask,int a,int b,int c){
 int multiplicity[5][5][5]={};
 while(mask){
  int i=__builtin_ctzll(mask);mask&=mask-1;
  int x=i%a,y=i/a%b,z=i/(a*b);
  for(int u=x;u<=x+1;u++)for(int v=y;v<=y+1;v++)for(int w=z;w<=z+1;w++)++multiplicity[u][v][w];
 }
 vector<Pt> pts;
 for(int i=0;i<=a;i++)for(int j=0;j<=b;j++)for(int k=0;k<=c;k++)
  if(multiplicity[i][j][k]==1)pts.push_back({i,j,k});
 // A multiply-covered grid corner is the midpoint of two distinct cube corners along a coordinate.
 const int N=pts.size();
 assert(N>=4);
 set<array<int,4>> facets;
 int v6=0;
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
  Pt n=(pts[j]-pts[i]).cross(pts[k]-pts[i]);
  if(!n.x&&!n.y&&!n.z)continue;
  int scale=gcd(gcd(abs(n.x),abs(n.y)),abs(n.z));
  if((n.x?n.x:n.y?n.y:n.z)<0)scale=-scale;
  n={n.x/scale,n.y/scale,n.z/scale};
  int d=n.dot(pts[i]);array<int,4> key{n.x,n.y,n.z,d};
  if(facets.count(key))continue;
  bool pos=false,neg=false;
  for(auto p:pts){int s=n.dot(p)-d;pos|=s>0;neg|=s<0;if(pos&&neg)break;}
  if(pos&&neg)continue;
  assert(pos||neg);
  facets.insert(key);
  vector<Node> face;
  for(int q=0;q<N;q++){
   Pt p=pts[q];if(n.dot(p)!=d)continue;
   if(n.z)face.push_back({p.x,p.y,q});
   else if(n.y)face.push_back({p.x,p.z,q});
   else face.push_back({p.y,p.z,q});
  }
  auto hull=boundary(face);
  auto r=[&](int h){return pts[hull[h].idx]-pts[0];};
  for(int h=2;h<(int)hull.size();h++)v6+=abs(r(0).dot(r(h-1).cross(r(h))));
 }
 assert(facets.size()>=4);
 return v6;
}
using Key=array<int,6>;
map<Key,int> grouped;
map<int,int> hist;
int certified=0;
void run(int a,int b,int c){
 auto& XY=table(a,b);auto& XZ=table(a,c);auto& YZ=table(b,c);
 const int size=a*b*c;
 int leaves=0,filtered=0,ok=0;
 auto dfs=[&](auto&& go,int depth,int cost,int full,U mask)->void{
  if(depth<c){
   for(int w=0;w<=3-cost;w++){
    int nfull=full+(w==0);
    if(nfull>1||cost+w+max(0,c-depth-1-(1-nfull))>3)continue;
    for(unsigned m:XY.by_cost[w])go(go,depth+1,cost+w,nfull,mask|(U(m)<<(depth*a*b)));
   }
   return;
  }
  ++leaves;
  int n=__builtin_popcountll(mask),H=size-n;
  if(n<4||H<3)return;
  unsigned xs[4]={},ys[4]={};
  for(U rem=mask;rem;rem&=rem-1){
   int i=__builtin_ctzll(rem),x=i%a,y=i/a%b,z=i/(a*b);
   xs[x]|=1U<<(y+b*z);ys[y]|=1U<<(x+a*z);
  }
  int cx=0,cy=0,fx=0,fy=0;
  for(int x=0;x<a;x++){int t=YZ.cost[xs[x]];cx+=t;fx+=t==0;}
  for(int y=0;y<b;y++){int t=XZ.cost[ys[y]];cy+=t;fy+=t==0;}
  if(cx>3||cy>3||fx>1||fy>1)return;
  ++filtered;
  if(!connected(mask,a,b,c))return;
  ++ok;
  const int m=vol6(mask,a,b,c)-6*n;
  assert(m>=0&&m<=6*H);
  ++hist[m]; ++certified;
  printf("%d %d %d %d %d %d %d %016llx\n",m,a,b,c,fx+2*fy+4*full,H,n,mask);
  if(m==10||m==11||m==13)grouped[{m,a,b,c,fx+fy+full>0,H}]++;
 };
 dfs(dfs,0,0,0,0);
 cerr<<"box "<<a<<b<<c<<" zlists "<<leaves<<" filtered "<<filtered<<" connected "<<ok<<"\n";
}
int main(){
 assert(vol6(0xff,2,2,2)==48);
 assert(vol6(0x7f,2,2,2)==47);
 assert(vol6(0x7e,2,2,2)==46);
 for(int a=2;a<=4;a++)for(int b=a;b<=4;b++)for(int c=b;c<=4;c++)run(a,b,c);
 cerr<<"m a b c stretch H raw\n";
 for(auto kv:grouped){for(int val:kv.first)cerr<<val<<" ";cerr<<kv.second<<"\n";}
 cerr<<"hist ";for(auto kv:hist)cerr<<kv.first<<":"<<kv.second<<" ";cerr<<"\ntotal "<<certified<<"\n";
}
