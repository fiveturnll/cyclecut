"""Exact directed-cycle OP-1TW. Python 3, integer time, no dependencies.
Vertex 0 is the start. c[i] leads to (i+1)%n. Windows clipped to horizon.
Returns optimum, covered vertices and a timed prefix (vertex, arrival, last presence).
"""
from collections import deque
from itertools import accumulate

def cut(g):
    # Edmonds-Karp. Source 0, sink 1. Each edge has its own reverse.
    total=0
    while True:
        parent={0:None}
        q=deque([0])
        while q and 1 not in parent:
            u=q.popleft()
            for j,(v,cap,k) in enumerate(g[u]):
                if cap and v not in parent:
                    parent[v]=(u,j)
                    q.append(v)
        if 1 not in parent:
            return total,set(parent)
        v=1
        path=[]
        while v:
            u,j=parent[v]
            path.append((u,j))
            v=u
        f=min(g[u][j][1] for u,j in path)
        for u,j in path:
            v,_,k=g[u][j]
            g[u][j][1]-=f
            g[v][k][1]+=f
        total+=f

def solve(c,windows,w):
    n=len(c)
    assert n and len(windows)==len(w)==n and min(c)>=0 and min(w)>=0
    assert all(0<=r<=d for r,d in windows)
    B=max(d for r,d in windows)
    M=sum(w)+1
    D=list(accumulate(c*n,initial=0))
    g=[[],[]]
    def node():
        g.append([])
        return len(g)-1
    def arc(u,v,b=M):
        if u!=v and b:
            i,j=len(g[u]),len(g[v])
            g[u].append([v,b,j])
            g[v].append([u,0,i])
    tests={}
    def ge(i,h):
        if h<=0: return 0
        if i<0: return 1
        if (i,h) not in tests: tests[i,h]=node()
        return tests[i,h]
    for v,(r,d) in enumerate(windows):
        prev=1  # fictitious previous departure is always too early
        for j in range(v,len(D),n):
            late=ge(j-1,d+1-D[j])
            arc(late,prev,w[v])
            prev=ge(j,r-D[j])
        arc(0,prev,w[v]) # fictitious next arrival is always late

    # Impose (i,h) -> (j,k) when i<=j and h>=k.
    # In (i,-h) order the antecedent always precedes the consequent.
    def link(a):
        if len(a)<2: return
        m=len(a)//2
        left,right=a[:m],a[m:]
        link(left)
        link(right)
        L=sorted(left,key=lambda p:p[1])
        last=None
        for p in sorted(right,key=lambda p:-p[1]):
            while L and L[-1][1]>=p[1]:
                t=node()
                arc(tests[L.pop()],t)
                if last is not None: arc(last,t)
                last=t
            if last is not None: arc(last,tests[p])
    link(sorted(tests,key=lambda p:(p[0],-p[1])))
    loss,S=cut(g)
    x=[0]*len(D)
    for (i,h),u in tests.items():
        if u in S: x[i]=max(x[i],h)
    x=list(accumulate(x,max))
    assert all((x[i]>=h)==(u in S) for (i,h),u in tests.items())
    seen=set()
    walk=[]
    for j,t in enumerate(D):
        a=t+(x[j-1] if j else 0)
        if a>B: break
        b=min(B,t+x[j])
        v=j%n
        walk.append((v,a,b))
        r,d=windows[v]
        if a<=d and b>=r: seen.add(v)
    assert sum(w[v] for v in seen)==sum(w)-loss
    return sum(w)-loss,sorted(seen),walk
