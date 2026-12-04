from cycle import solve
from itertools import product
from random import Random

def oracle(c,W,w):
    # Earliest completion for every ordered-service subset and last vertex.
    n=len(c)
    dist=[[sum((c+c)[i:i+(j-i)%n]) for j in range(n)] for i in range(n)]
    dp=[{} for _ in range(1<<n)]
    dp[0][0]=0
    best=0
    for mask,row in enumerate(dp):
        if not row: continue
        best=max(best,sum(p for j,p in enumerate(w) if mask>>j&1))
        for i,t in row.items():
            for j,(r,d) in enumerate(W):
                if mask>>j&1: continue
                a=max(r,t+dist[i][j])
                if a<=d:
                    nxt=dp[mask|1<<j]
                    nxt[j]=min(nxt.get(j,d+1),a)
    return best

def ticks(c,W,w):
    # Direct time-stepping enumeration for small positive edge costs.
    B=max(d for r,d in W)
    Q=[set() for _ in range(B+1)]
    Q[0].add((0,0))
    best=0
    for t,row in enumerate(Q):
        for i,m in row:
            if W[i][0]<=t<=W[i][1]: m|=1<<i
            best=max(best,sum(p for j,p in enumerate(w) if m>>j&1))
            if t<B: Q[t+1].add((i,m))
            if t+c[i]<=B: Q[t+c[i]].add(((i+1)%len(c),m))
    return best

def check(c,W,w,direct=False):
    value,seen,walk=solve(c,W,w)
    assert walk[0][:2]==(0,0)
    got=set()
    for j,(i,a,b) in enumerate(walk):
        assert a<=b<=max(d for r,d in W)
        if j:
            k,_,t=walk[j-1]
            assert i==(k+1)%len(c) and a==t+c[k]
        if max(a,W[i][0])<=min(b,W[i][1]): got.add(i)
    assert sorted(got)==seen and sum(w[i] for i in got)==value
    assert value==oracle(c,W,w),(c,W,w,value)
    if direct: assert value==ticks(c,W,w)
if __name__=='__main__':
    intervals=[(a,b) for b in range(5) for a in range(b+1)]
    count=0
    for c in product((1,2),repeat=3):
        for W in product(intervals,repeat=3):
            check(c,W,(2,3,4),True)
            count+=1
    print('Exhaustive, n=3, subset DP + time steps + witness:',count,flush=True)
    rng=Random(20261205)
    for trial in range(8000):
        n=rng.randint(2,9)
        scale=10**30 if trial%4==0 else 1
        c=[rng.randint(0,5)*scale for _ in range(n)]
        if trial%37==0: c=[0]*n
        W=[]
        for _ in c:
            a=rng.randint(0,45)*scale
            W.append((a,a+rng.choice([0,1,5,20,60])*scale+rng.randrange(2)))
        check(c,W,[rng.randint(0,99) for _ in c])
    print('Random seed 20261205, subset DP + witness: 8000',flush=True)
    print('Example:',solve([1,1,1],[(3,6),(4,4),(2,2)],[5,6,7]))
