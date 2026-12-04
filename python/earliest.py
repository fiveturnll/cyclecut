"""Exhaust all padded waits in a small family and compare the least optimum."""
from itertools import combinations_with_replacement,product,accumulate
from cycle import solve

def run():
    n=3
    B=4
    windows=[(a,b) for b in range(B+1) for a in range(b+1)]
    weights=(2,3,4)
    count=0
    for c in [(1,1,1),(0,1,1),(1,0,0),(0,0,0)]:
        D=list(accumulate(c*n,initial=0))
        # All cumulative waits in [0,B]. Larger waits can be capped at B
        # without losing any reward. Group witnesses by hit mask for each window.
        X=list(combinations_with_replacement(range(B+1),len(D)))
        hits=[]
        for v in range(n):
            hits.append({W:{i for i,x in enumerate(X) if any(
                D[j]+(x[j-1] if j else 0)<=W[1] and D[j]+x[j]>=W[0]
                for j in range(v,len(D),n))} for W in windows})
        for W in product(windows,repeat=n):
            if max(d for r,d in W)!=B: continue
            scores=[0]*len(X)
            for v in range(n):
                for i in hits[v][W[v]]: scores[i]+=weights[v]
            opt=max(scores)
            least=tuple(map(min,zip(*(X[i] for i,s in enumerate(scores) if s==opt))))
            assert scores[X.index(least)]==opt
            value,_,walk=solve(c,W,weights)
            assert value==opt
            visible=[]
            for j,t in enumerate(D):
                a=t+(least[j-1] if j else 0)
                if a>B: break
                visible.append((j%n,a,min(B,t+least[j])))
            assert visible==walk,(c,W,least,walk)
            count+=1
    print('Least optimum exists and its visible prefix agrees:',count)
    print('Padded schedules per instance:',len(X))
if __name__=='__main__': run()
