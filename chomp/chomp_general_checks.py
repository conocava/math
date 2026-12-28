"""Independent checks of the general two-dimensional Chomp statements (no repository code used).
A. equality case of n >= 2max(R,C)-1, and n >= 2max(R,C) for lambda containing (3,3,2)
B. shadow formula, double count and antichain property of winning bites, inside M x N boxes
C. the constants used in the zero-density proof
"""
import sys, math
from fractions import Fraction
from math import comb
sys.setrecursionlimit(10000)

def bite(l,i,j):                       # 1-based cell (i,j)
    return tuple(x for x in (l[:i-1]+tuple(min(x,j-1) for x in l[i-1:])) if x)
def tr(l): return tuple(sum(1 for x in l if x>=j) for j in range(1,(l[0] if l else 0)+1))
def parts(n,m):
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r

# --- A: all P-positions with n <= NMAX, by increasing n, using options
def A(NMAX):
    P=set(); bad=0; ext=0; bad2=0; tot=0
    def extremal(l):
        for m in (l,tr(l)):
            c=m[0]
            if m==(c,)+(1,)*(c-1): return True
            if len(m)==2 and m[0]==m[1]+1: return True
            if c%2==0 and c>=2 and m==(c,2)+(1,)*(c-1): return True
        return False
    for n in range(1,NMAX+1):
        for l in parts(n,n):
            isP = l==(1,) or not any(bite(l,i,j) in P for i in range(1,len(l)+1) for j in range(1,l[i-1]+1) if (i,j)!=(1,1))
            if not isP: continue
            P.add(l); tot+=1
            m=2*max(len(l),l[0])-1
            assert n>=m
            if (n==m)!=extremal(l): bad+=1
            ext+= n==m
            if len(l)>=3 and l[1]>=3 and l[2]>=2 and n<m+1: bad2+=1
    print(f"A: n<={NMAX}: {tot} P-positions, {ext} extremal, classification errors {bad}, sharper-bound errors {bad2}")

# --- B: boxes
def box(M,N):
    def rec(m,c):
        yield ()
        if m:
            for k in range(1,c+1):
                for r in rec(m-1,k): yield (k,)+r
    return [l for l in rec(M,N) if l]
def shadow(l,M,N):
    r=list(l)+[0]*(M-len(l)); s=0
    # outer corners: rows i starting a block of equal length v, with previous row longer (or i=1)
    i=0
    while i<M:
        j=i
        while j<M and r[j]==r[i]: j+=1
        a=(r[i-1] if i else N)-r[i]
        if a: s+=comb(a+(j-i),a)-1
        i=j
    return s
def B(M,N):
    I=box(M,N); assert len(I)==comb(M+N,M)-1
    I.sort(key=sum); P=set(); cnt={l:0 for l in I}; W=0; mx=0
    for l in I:
        w=[]
        for i in range(1,len(l)+1):
            for j in range(1,l[i-1]+1):
                if (i,j)==(1,1): continue
                b=bite(l,i,j); cnt[b]+=1
                if b in P: w.append((i,j))
        if not w: P.add(l)
        W+=len(w); assert len(w)<=min(len(l),l[0])
        for x in range(len(w)):
            for y in range(x): assert (w[x][0]-w[y][0])*(w[x][1]-w[y][1])<0
        if len(l)==l[0]>=2 and set(l)=={l[0]}: assert w==[(2,2)]
    err=sum(cnt[l]!=shadow(l,M,N) for l in I)
    assert sum(cnt[l] for l in P)==W<=min(M,N)*len(I)
    print(f"B: {M}x{N}: {len(I)} boards, {len(P)} P, density {len(P)/len(I):.4f}, shadow errors {err}, avg winning bites {W/len(I):.3f}")

# --- C: constants (M<=N, N>=2^20, M>6N/log2 N)
def C():
    for e in range(20,400,3):
        N=2**e; lo=6*N//e+1
        for M in {lo,2*lo,N//2,N}:
            if not lo<=M<=N: continue
            L=0
            while 2**(3*(L+1))<=M: L+=1
            assert L>=6 and 5*L>=e
            q=Fraction(M,M+N); p=1-q; assert q*e>6 or M==lo
            assert float(q)*math.ceil(L/2)>=0.3 # recorded below
            S=sum((2*L-s-1) for s in range(-(-L//2),L+1))
            for s in range(-(-L//2),L+1):
                assert 1-float(p)**s-float(q)**s>0.25,(e,M,s)
            assert Fraction(2,3)*S*Fraction(1,4)>=Fraction(L*L,15)
            K=(M+N)//(2*L)
            assert K*p*q*Fraction(L*L,15)>=Fraction(M*L,90)
    print("C: all constants verified for N=2^20..2^398 on a grid of M")
A(int(sys.argv[1]) if len(sys.argv)>1 else 34)
for m,n in ((4,4),(5,5),(6,6),(7,7),(3,9),(9,3),(5,8),(8,8)): B(m,n)
C()
