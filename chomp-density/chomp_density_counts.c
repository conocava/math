/* Exact counts of Chomp P-positions among nonempty Ferrers diagrams in an n x n box (independent of repository code).
   For row i let A_i(l)=1 if l is P or l has a winning bite in row i. All row-i bites of l other than the one at its last
   cell are row-i bites of nu=bite(l,i,l_i); hence "l has a winning bite in row i" = A_i(nu). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int n, r[16]; static uint16_t *A; static uint64_t C[40][40], boards, P, wins, mx;
static uint64_t rnk(const int*x){ uint64_t s=0; for(int i=0;i<n;i++) if(x[i]) s+=C[n-1-i+x[i]][n-i]; return s; } /* # of diagrams lexicographically before */
static void visit(void){
  if(!r[0]) return; boards++;
  unsigned m=0; int y[16];
  for(int i=0;i<n&&r[i];i++){ if(i==0&&r[0]==1) continue;
    memcpy(y,r,sizeof y); for(int k=i;k<n&&y[k];k++) if(y[k]>r[i]-1) y[k]=r[i]-1;
    if(A[rnk(y)]>>i&1) m|=1u<<i; }
  unsigned c=__builtin_popcount(m); wins+=c; if(c>mx) mx=c;
  if(!m){ P++; m=(1u<<n)-1; }
  A[rnk(r)]=m;
}
static void rec(int i,int cap){ if(i==n){visit();return;} for(int v=0;v<=cap;v++){ r[i]=v; if(!v){ for(int k=i;k<n;k++) r[k]=0; visit(); } else rec(i+1,v);} r[i]=0; }
int main(int c,char**v){ int hi=atoi(v[1]);
  for(int i=0;i<40;i++){C[i][0]=1; for(int j=1;j<40;j++) C[i][j]=i?C[i-1][j-1]+C[i-1][j]:0;}
  for(n=1;n<=hi;n++){ boards=P=wins=mx=0; memset(r,0,sizeof r); A=calloc(C[2*n][n]+1,2); rec(0,n);
    if(boards!=C[2*n][n]-1){puts("rank error");return 1;}
    printf("n=%2d boards=%9llu P=%6llu density=%.6f n^2*density=%.3f avg winning bites=%.4f max=%llu\n",n,(unsigned long long)boards,(unsigned long long)P,(double)P/boards,(double)P/boards*n*n,(double)wins/boards,(unsigned long long)mx); fflush(stdout); free(A);} }
