"""Exact rational order enumeration and a separate max-flow certificate check."""
from fractions import Fraction as F
from math import lcm
from random import Random
import cycle

def certify_flow(g):
    # The constructor gives each original arc a distinct zero-capacity reverse.
    original=[(i,j,*a) for i,row in enumerate(g) for j,a in enumerate(row) if a[1]>0]
    value,S=original_cut(g)
    assert 0 in S and 1 not in S
    balance=[0]*len(g)
    cut=0
    for i,j,v,cap,k in original:
        f=g[v][k][1]
        assert 0<=f<=cap and g[i][j][1]+f==cap and g[v][k][::2]==[i,j]
        balance[i]+=f
        balance[v]-=f
        if i in S and v not in S: cut+=cap
    assert balance==[value,-value]+[0]*(len(g)-2)
    assert cut==value
    return value,S

original_cut=cycle.cut

def orders(c,W,w):
    # Enumerate feasible prefixes of all permutations in rational arithmetic.
    n=len(c)
    def visit(i,t,left):
        best=0
        for j in left:
            d=sum((c+c)[i:i+(j-i)%n])
            u=max(t+d,W[j][0])
            if u<=W[j][1]:
                best=max(best,w[j]+visit(j,u,left-{j}))
        return best
    return visit(0,F(0),set(range(n)))

def check(c,W,w):
    T=lcm(*(x.denominator for x in c+[z for p in W for z in p]))
    P=lcm(*(x.denominator for x in w))
    v,seen,walk=cycle.solve([int(T*x) for x in c],
        [(int(T*r),int(T*d)) for r,d in W],[int(P*x) for x in w])
    assert F(v,P)==orders(c,W,w)
    assert sum(w[j] for j in seen)==F(v,P)
    prev=F(0)
    got=set()
    for k,(j,a,b) in enumerate(walk):
        assert j==k%len(c) and prev==F(a,T)<=F(b,T)<=max(d for _,d in W)
        prev=F(b,T)+c[j]
        if W[j][0]<=F(b,T) and F(a,T)<=W[j][1]: got.add(j)
    assert sorted(got)==seen

def run():
    rng=Random(571902)
    for i in range(1500):
        n=1+i%7
        c=[F(rng.randrange(7),rng.randint(1,9)) for _ in range(n)]
        if i%19==0: c=[F(0)]*n
        W=[]
        for _ in c:
            r=F(rng.randrange(41),rng.randint(1,8))
            W.append((r,r+F(rng.choice([0,1,6,29]),rng.randint(1,7))))
        w=[F(rng.randrange(9),rng.randint(1,11)) for _ in c]
        check(c,W,w)
    print('Rational service orders, walk and flow certificates: 1500')
    for n in range(3,9):
        W=[(0,0)]*n
        for j in range(1,n+1):
            t=j*(n-1)
            W[n-j]=(t,t)
        value,_,walk=cycle.solve([1]*n,W,[1]*n)
        assert value==n and len(walk)-1==n*(n-1)
    print('Sharp traversal bound witnesses: 6')

if __name__=='__main__':
    cycle.cut=certify_flow
    try: run()
    finally: cycle.cut=original_cut
