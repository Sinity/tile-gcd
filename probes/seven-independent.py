"""Independent seven-tile geometry cross-check. No other local imports."""
from collections import defaultdict,Counter
from itertools import combinations,product
from math import comb

def graphs(k,r):
    # place all edges incident to successive leftmost remaining vertices
    for n in range(3,k+1+r):
        req=[2-r]+[2]*(n-2)+[2-r]
        def add(i,es):
            left=k-len(es)
            if sum(max(0,x) for x in req[i:])>2*left: return
            if i==n-1:
                if left==0: yield es
                return
            for d in range(max(0,req[i]),min(left,n-1-i)+1):
                for ns in combinations(range(i+1,n-int(r and i==0)),d):
                    for j in ns: req[j]-=1
                    yield from add(i+1,es+tuple((i,j) for j in ns))
                    for j in ns: req[j]+=1
        yield from add(0,())

def voltage(A,p,r):
    n=max(v for u,v in A)+1
    adj=[[] for _ in range(n)]
    for a,b in A: adj[a].append(b); adj[b].append(a)
    load=[-r]+[0]*(n-2)+[r]
    start=[0]+[None]*(n-2)+[r]
    def solve(x):
        while True:
            best=n+1; nexti=None
            for i,N in enumerate(adj):
                vars=[j for j in N if x[j] is None]
                if x[i] is None and len(N)%p: vars.append(i)
                if len(vars)>=best: continue
                if len(vars)>1:
                    nexti=vars[0]; best=len(vars)
                    continue
                rhs=load[i]+sum(x[j] or 0 for j in N)-len(N)*(x[i] or 0)
                if not vars:
                    if rhs%p: return
                else:
                    j=vars[0]
                    x[j]=rhs*(pow(len(N),-1,p) if i==j else -1)%p
                    if x[j] in [x[t] for t in adj[j]]: return
                    break
            else:
                if nexti is None:
                    assert None not in x
                    if all(x[i]!=x[j] for i,j in A): yield tuple(x)
                else:
                    for a in range(p):
                        if any(x[j]==a for j in adj[nexti]):continue
                        y=x[:]; y[nexti]=a
                        yield from solve(y)
                return
    yield from solve(start)

def axis(k,r):
    groups=defaultdict(list)
    count=0
    for A in graphs(k,r):
        count+=1
        for p in [2,3,5,7,11,13,17,19,23,29,31]:
            if p>comb(k,k//2): continue
            if p==2 and k%4!=r: continue
            for x in voltage(A,p,r):
                v=tuple((x[b]-x[a])%p for a,b in A)
                groups[(p,tuple(sorted(v)))].append((A,x,v))
    print('axis',k,r,count,sum(map(len,groups.values())),len(groups),sum(len(v)**2 for v in groups.values()),max(map(len,groups.values()),default=0),flush=True)
    return groups

class Profile:
    def __init__(self,data):
        self.edges,self.vol,self.col=data
        n=len(self.vol)
        self.cuts=set(frozenset(i for i,(a,b) in enumerate(self.edges) if a<=j<b) for j in range(n-1))
        self.lines=set()
        k=len(self.col)
        for d in range(1,k+1):
            for t in combinations(range(k),d):
                left=0
                for i in t:
                    a,b=self.edges[i]
                    if a<left or self.vol[a]!=self.vol[left]:break
                    left=b
                else:
                    if self.vol[left]==self.vol[-1]: self.lines.add(frozenset(t))
        self.req=[self.signature(self.cuts,i) for i in range(k)]
        self.perm=[self.signature(self.lines,i) for i in range(k)]
        self.clash=[set().union(*(t for t in self.cuts if i in t)) for i in range(k)]
        self.cuts.discard(frozenset())
    def signature(self,F,i):
        return frozenset(tuple(sorted(self.col[j] for j in t)) for t in F if i in t)

def correspondences(X,Y):
    domains=[]
    for i,(c,req,perm) in enumerate(zip(X.col,X.req,X.perm)):
        choices=[j for j,d in enumerate(Y.col) if c==d and req<=Y.perm[j] and Y.req[j]<=perm]
        if not choices: return
        domains.append(choices)
    order=sorted(range(len(X.col)),key=lambda i:(len(domains[i]),-len(X.clash[i])))
    ix={};iy={}
    def extend(t):
        if t==len(order):
            yield tuple(iy[j] for j in range(t))
            return
        i=order[t]
        for j in domains[i]:
            if j in iy:continue
            if any(ix[u] in Y.clash[j] for u in X.clash[i] if u in ix):continue
            ix[i]=j;iy[j]=i
            if (all(frozenset(map(ix.get,s)) in Y.lines for s in X.cuts if i in s and s<=ix.keys())
                and all(frozenset(map(iy.get,s)) in X.lines for s in Y.cuts if j in s and s<=iy.keys())):
                yield from extend(t+1)
            del ix[i];del iy[j]
    yield from extend(0)

def signed_relations(E,r):
    n=max(v for u,v in E)
    cols=[tuple(s for s,(a,b) in enumerate(E) if a<=u<b) for u in range(n)]
    Z=set();P=set()
    for w in product((-1,0,1),repeat=len(E)+r):
        b=w[-1] if r else 0
        a=[b+sum(w[i] for i in col) for col in cols]
        if min(a)>=0:
            if max(a)>0:P.add(w)
            else: Z.add(w)
    return Z,P

def transport(F,order):
    out=set()
    for w in F:
        z=list(w)
        for i,j in enumerate(order):z[j]=w[i]
        out.add(tuple(-i for i in z))
    return out

def impossible(X,Y,order,r):
    for A in (X,Y):
        if not hasattr(A,'rel'): A.rel=signed_relations(A.edges,r)
    Z,P=X.rel
    Z2,P2=(transport(F,order) for F in Y.rel)
    if Z&P2 or Z2&P or P&P2: return 'strict'
    Z={tuple(a+b for a,b in zip(v,w)) for v,w in product(Z,repeat=2)}
    Z2={tuple(a+b for a,b in zip(v,w)) for v,w in product(Z2,repeat=2)}
    for w in Z:
        for t in Z2:
            q=tuple(a+b for a,b in zip(w,t))
            if r and q[-1]:continue
            if sum(q)==0 and sum(a!=0 for a in q)==2: return 'duplicate'
    return 'unresolved'

def control():
    pieces=[(60,50,23),(83,50,27),(60,73,7),(95,77,15),(54,80,13),(71,89,21),(92,89,3),(54,93,17)]
    def project(u):
        pos=sorted({t[u]+h for t in pieces for h in (0,t[2])})
        intervals=sorted((pos.index(t[u]),pos.index(t[u]+t[2]),t[2]) for t in pieces)
        A=tuple((a,b) for a,b,_ in intervals)
        x=tuple(q%2 for q in pos)
        assert x in voltage(A,2,0)
        return Profile((A,x,(1,)*8)),[s for a,b,s in intervals]
    X,v=project(0);Y,w=project(1)
    order=tuple(v.index(s) for s in w)
    assert order in correspondences(X,Y)
    assert impossible(X,Y,order,0)=='unresolved'
    print('Known positive case passed.',flush=True)

if __name__=='__main__':
    control()
    for k,r in product(range(2,8),(0,1)):
        stats=Counter()
        for (p,V),items in axis(k,r).items():
            profiles=list(map(Profile,items))
            for X,Y in product(profiles,repeat=2):
                for order in correspondences(X,Y):
                    res=impossible(X,Y,order,r)
                    stats[p,res]+=1
                    if res=='unresolved': raise AssertionError((X.edges,Y.edges,order))
        print('pairs',k,r,stats,flush=True)
