#include <stdio.h>
#include <math.h>
static int sq(long x){long r=(long)sqrtl((long double)x);while(r*r>x)r--;while((r+1)*(r+1)<=x)r++;return r*r==x;}
static long g(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
int Q(int N,long q,long a){int c=0;for(int n=0;n<N;n++)c+=sq(q*n+a);return c;}
int main(){int Ns[]={8,13,16,23,27,36,41,52};
 for(int t=0;t<8;t++){int N=Ns[t];int best=Q(N,24,1);int found=0;
  for(long y=2;y<3000;y++)for(long x=1;x<y;x++){long D=y*y-x*x;
   for(int d=1;d<N;d++){if(D%d)continue;long q=D/d;
    for(int i=0;i+d<N;i++){long a=x*x-i*q;if(a<1)break;if(g(q,a)!=1)continue;if(q==1&&a==1)continue;
     if(q==24)continue;int c=Q(N,q,a);if(c>=best&&found<5){printf("N=%d rival q=%ld a=%ld Q=%d (24:%d)\n",N,q,a,c,best);found++;}}}}
  printf("N=%d done best=%d rivals=%d\n",N,best,found);fflush(stdout);}}
