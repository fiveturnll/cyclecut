"""Two equal closed windows on a unit cycle. All arithmetic is scaled integer.
A scale of k means one edge takes k ticks. Window width h is in [1,k].
Vertex order within a clause is A,C,B, corresponding to literal slots 0,1,2.
"""
from itertools import product, combinations_with_replacement as multisets
from random import Random

def encode(C,k=1,h=1,mixed=False):
    assert C and all(len(c)==3 and all(c) for c in C) and 1<=h<=k
    vs=sorted({abs(l) for c in C for l in c})
    n=len(vs)+3*len(C)
    L=n*k
    T={v:4*(i+1)*L for i,v in enumerate(vs)}
    W=[]
    for v in vs:
        t=T[v]+len(W)*k
        W.append(((t,t+(0 if mixed else h)),(t+L-h-(0 if mixed else h),t+L-h)))
    for j,c in enumerate(C):
        S=4*(len(vs)+j+1)*L
        for slot,l in enumerate(c):
            q=len(W)*k
            target=T[abs(l)]+q-(h if l<0 else 0)
            u=0 if mixed else h
            first=(target-u,target) if l<0 else (target,target+u)
            t=S+q
            second=((t,t+u),(t+L-h-u,t+L-h),(t-h,t))[slot]
            W.append((first,second))
    assert len(W)==n and all(0<=a<=b<c<=d for (a,b),(c,d) in W)
    return W

def truth(C):
    vs=sorted({abs(l) for c in C for l in c})
    for bits in product((False,True),repeat=len(vs)):
        z=dict(zip(vs,bits))
        if all(any(z[abs(l)]==(l>0) for l in c) for c in C): return True
    return False

def certify(W,k,times):
    n=len(W)
    p=t=0
    assert len(times)==n
    for u,q in sorted((u,q) for q,u in enumerate(times)):
        assert any(a<=u<=b for a,b in W[q])
        assert t+k*((q-p)%n)<=u
        p,t=q,u

def csp(W,k):
    # Enumerate integer times. A continuous feasible order admits earliest grid times.
    n=len(W)
    domains=[[t for a,b in S for t in range(a,b+1) if t>=i*k] for i,S in enumerate(W)]
    def compatible(i,t,j,u):
        return t+k*((j-i)%n)<=u or u+k*((i-j)%n)<=t
    def search(D):
        if any(not s for s in D): return None
        while True:
            changed=False
            for i in range(n):
                for j in range(n):
                    if i==j: continue
                    s=[t for t in D[i] if any(compatible(i,t,j,u) for u in D[j])]
                    if not s: return None
                    if len(s)<len(D[i]): D[i]=s; changed=True
            if not changed: break
        choices=[(len(s),i) for i,s in enumerate(D) if len(s)>1]
        if not choices: return [s[0] for s in D]
        i=min(choices)[1]
        for t in D[i]:
            E=D.copy(); E[i]=[t]
            ans=search(E)
            if ans is not None: return ans
        return None
    ans=search(domains)
    if ans is not None: certify(W,k,ans)
    return ans is not None

def path_dp(W,k):
    # Independent route-order DP. One earliest completion per (served set,last).
    # It uses closed intervals directly without enumerating ticks.
    n=len(W)
    states={(0,0):0}
    for _ in W:
        nxt={}
        for (mask,i),t in states.items():
            for j,S in enumerate(W):
                if mask>>j&1: continue
                arrival=t+k*((j-i)%n)
                for a,b in S:
                    if arrival>b: continue
                    end=max(a,arrival)
                    key=(mask|1<<j,j)
                    if key not in nxt or end<nxt[key]: nxt[key]=end
                    break
        states=nxt
    return bool(states)

def main():
    counts={}
    def test(C,settings,direct=True):
        target=truth(C)
        for k,h,mix in settings:
            W=encode(C,k,h,mix)
            assert csp(W,k)==target,(C,k,h,mix)
            if direct: assert path_dp(W,k)==target,(C,k,h,mix)
            key=(k,h,mix,direct,target)
            counts[key]=counts.get(key,0)+1
    settings=[(1,1,False),(1000,1,False),(3,2,False),(1,1,True)]
    clauses=list(multisets([-2,-1,1,2],3))
    for m in (1,2,3):
        for C in multisets(clauses,m): test(C,[(1,1,False)])
    rng=Random(20261205)
    for _ in range(180):
        C=[tuple(rng.choice([-3,-2,-1,1,2,3]) for _ in range(3)) for _ in range(rng.randint(1,3))]
        test(C,settings)
    # All 8 signs on three distinct variables give an unsatisfiable instance.
    cube=list(product((-1,1),(-2,2),(-3,3)))
    test(cube,settings,False)
    for i in range(8): test(cube[:i]+cube[i+1:],settings,False)
    for _ in range(50):
        pair=[(1,1,1),(-1,-1,-1)]
        C=pair+[tuple(rng.choice([-2,-1,1,2]) for _ in range(3))]
        rng.shuffle(C)
        test(C,settings)
    print('Keys: ticks per edge, width, mixed, route DP used, SAT truth')
    for key in sorted(counts): print(key,counts[key])
    print('Total',sum(counts.values()),'route DP',sum(v for k,v in counts.items() if k[3]),
          'UNSAT',sum(v for k,v in counts.items() if not k[4]))
if __name__=='__main__': main()
