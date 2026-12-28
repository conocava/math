"""Independent check (written from the published definitions, no repo code).
1. All P-positions with N <= NMAX cells: test the 11 open JAIR-2020 conjectures,
   list the smallest counterexamples.   2. Random Chomp: P(B) exactly, all boards
   with n <= NR cells; hook formula.     3. (101,100) via the two-row P-positions."""
import sys, math, time
from fractions import Fraction as F
from functools import lru_cache
t0=time.time(); NMAX=int(sys.argv[1]); NR=int(sys.argv[2])
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def moves(b):
    for i in range(len(b)):
        for j in range(b[i]):
            if i==0 and j==0: continue
            yield tuple(x for x in (b[:i]+tuple(min(x,j) for x in b[i:])) if x)
P=set()
def conj(b):
    N=sum(b);R=len(b);C=b[0];sq=abs(R-C);D=len(set(b));rp=math.prod(b)
    col=[sum(1 for x in b if x>j) for j in range(C)];cp=math.prod(col)
    ins=F(N-(R+C-1),N)
    return {24:N<=2*C+2*sq, 29:R*C<=rp**2, 33:10**D>=C, 36:D<=F(N,R)+1, 38:sq>=ins,
     47:rp>=R, 48:rp*D>=R*b[-1]**R, 55:rp<=R**N, 64:cp>=(sq+1)*R,
     87:F(N,C)<=F(2*sq,C)+2, 90:F(N,R)>=F(-(R-D),2)+F(C,2)}, N>=2*max(R,C)-1
first={}; cnt=0; bound=True; fails={}
for n in range(1,NMAX+1):
    new=[b for b in parts(n) if not any(m in P for m in moves(b))]
    P.update(new); cnt+=len(new)
    for b in new:
        d,ok=conj(b); bound&=ok
        for k,v in d.items():
            if not v:
                fails[k]=fails.get(k,0)+1
                if k not in first or sum(first[k][0])==n: first.setdefault(k,[]).append(b)
print(f"P-positions with N<={NMAX}: {cnt}; N>=2max(R,C)-1 holds for all: {bound}")
for k in (24,29,33,36,38,47,48,55,64,87,90):
    print(k, "no counterexample" if k not in first else f"fails {fails[k]} times; smallest N={sum(first[k][0])}: {first[k][:4]}")
W=[(5,3,3,2),(4,2,1,1,1),(8,4,2,1,1,1),(5,5,5,5,5,5,4,4)]
for w in W: print(w,"P" if sum(w)<=NMAX and w in P else "not checked/N", [k for k,v in conj(w)[0].items() if not v])
b=(101,100); print(b,[k for k,v in conj(b)[0].items() if not v])
# random chomp
pr={():F(1)}; worst=None; bad=0; eq=0
for n in range(1,NR+1):
    for b in parts(n):
        pr[b]=1-sum((pr[m] for m in moves(b)),F(1))/n if n>0 else 1
        if len(b)>1 and b[0]>1:
            if not pr[b]<F(1,2): bad+=1
            if not pr[b]>=F(1,2)-F(1,2*n): eq+=1
        if b[0]>1 and len(b)>1 and all(x==1 for x in b[1:]):
            a,c=b[0],len(b); assert pr[b]==F(1,2)-F((a-1)*(c-1),n*(n-1)*(n-2)),b
print(f"Random Chomp n<={NR}: violations of P<1/2: {bad}; of P>=1/2-1/(2n): {eq}; hook formula ok; P(2,2)={pr[(2,2)]}")
print("seconds",round(time.time()-t0,1))
