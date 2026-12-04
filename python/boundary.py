"""Independent checks for two point windows. No external dependencies."""
from itertools import combinations_with_replacement as multisets, product
from random import Random

def reduce_formula(clauses,compact):
    ids=sorted({abs(l) for c in clauses for l in c})
    occ=[l for c in clauses for l in c]
    count={v:(min(occ.count(v),occ.count(-v)) if compact else
              occ.count(v)+occ.count(-v)) for v in ids}
    N=len(clauses)+sum(count.values())
    slots={v:3*(i+1)*N for i,v in enumerate(ids)}
    windows=[]
    for v in ids:
        for _ in range(count[v]):
            t=slots[v]+len(windows)
            windows.append((t,t+N-1))
    for clause in clauses:
        q=len(windows)
        windows.append(tuple(sorted({slots[abs(l)]+q-int(l<0) for l in clause})))
    assert len(windows)==N
    return windows

def sat_value(clauses):
    return max(sum(any(bits[abs(l)-1]==(l>0) for l in c) for c in clauses)
               for bits in product((False,True),repeat=max(abs(l) for c in clauses for l in c)))

def route_value(W):
    # All feasible sequences of service events, with subset masks. No guard logic.
    N=len(W)
    states=[(0,0,{0})]
    ans=0
    for t,v in sorted((t,v) for v,S in enumerate(W) for t in S):
        masks={s|(1<<v) for u,p,prior in states if u+(v-p)%N<=t for s in prior}
        if masks:
            states.append((t,v,masks))
            ans=max(ans,max(s.bit_count() for s in masks))
    return ans

def cover(W):
    # Implication graph for two choices, reachability test for complementary literals.
    N=len(W)
    edges=[[] for _ in range(2*N)]
    for i,S in enumerate(W):
        for a,t in enumerate((S[0],S[-1])):
            x=2*i+a
            if t<i: edges[x].append(x^1)
            for j in range(i):
                for b,u in enumerate((W[j][0],W[j][-1])):
                    y=2*j+b
                    if t+(j-i)%N>u and u+(i-j)%N>t:
                        edges[x].append(y^1)
                        edges[y].append(x^1)
    def reach(x):
        seen={x}
        todo=[x]
        while todo:
            for j in edges[todo.pop()]:
                if j not in seen: seen.add(j); todo.append(j)
        return seen
    return all(i+1 not in reach(i) or i not in reach(i+1) for i in range(0,2*N,2))

def check(C):
    for compact in (False,True):
        W=reduce_formula(C,compact)
        val=route_value(W)
        assert val==len(W)-len(C)+sat_value(C),(C,W,val)
        assert cover(W)==(val==len(W))

if __name__=='__main__':
    count=0
    for m in range(1,4):
        for C in multisets(list(multisets([-2,-1,1,2],2)),m):
            check(C); count+=1
    print('Exhaustive two-variable clause multisets:',count,flush=True)
    rng=Random(20261205)
    for _ in range(250):
        n=rng.randint(1,5)
        check([tuple(rng.choice([-1,1])*rng.randint(1,n) for _ in range(2))
               for _ in range(rng.randint(1,5))])
    print('Seeded random formulas: 250',flush=True)
    c=0
    for W in product(list(multisets(range(6),2)),repeat=3):
        assert cover(W)==(route_value(W)==3),W
        c+=1
    print('Exhaustive three-vertex two-point coverage instances:',c)
