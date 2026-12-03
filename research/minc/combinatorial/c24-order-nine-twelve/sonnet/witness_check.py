# Independent exact permanent via Glynn's formula (integers only), reads matrices from a log.
import sys, itertools
def glynn(A):
    n=len(A); tot=0
    for bits in range(1<<(n-1)):
        d=[1]+[(-1 if bits>>i&1 else 1) for i in range(n-1)]
        sgn=1
        for x in d: sgn*=x
        p=1
        for j in range(n):
            p*=sum(d[i]*A[i][j] for i in range(n))
        tot+=sgn*p
    assert tot % (1<<(n-1))==0
    return tot>>(n-1)
def parse(path):
    L=open(path).read().split('\n'); out=[]; i=0
    while i<len(L):
        w=L[i].split()
        if w and w[0] in('binary','nonbinary') and 'minimum' in w and w[1]=='count':
            n=int(open(path).read().split()[1])
            M=[list(map(int,L[i+1+r].split())) for r in range(n)]
            out.append((w[0],int(w[w.index('count')+1]),int(w[w.index('minimum')+1]),M)); i+=n
        i+=1
    return out
for path in sys.argv[1:]:
    for cls,cnt,mn,M in parse(path):
        n=len(M); k=sum(M[0])
        ok=all(sum(r)==k for r in M) and all(sum(M[i][j] for i in range(n))==k for j in range(n))
        isbin=all(x in(0,1) for r in M for x in r)
        print(path,cls,'n',n,'k',k,'orbits',cnt,'claimed',mn,'glynn',glynn(M),'sums_ok',ok,'class_ok',isbin==(cls=='binary'))
