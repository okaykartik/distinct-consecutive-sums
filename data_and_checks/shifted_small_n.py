import itertools, sys
def cnt(a):
    s=set(); n=len(a)
    for i in range(n):
        t=0
        for j in range(i,n):
            t+=a[j]; s.add(t)
    return len(s)
for n in range(2,10):
    out=[]
    for B in (0,1,2):
        best=0; arg=None; least=10**9
        for p in itertools.permutations(range(1,n+1)):
            c=cnt([x+B for x in p])
            if c>best: best=c; arg=p
            if c<least: least=c
        out.append((best,least,[x+B for x in arg]))
    print(n, 'max/min for pi, pi+1, pi+2:', [(o[0],o[1]) for o in out], ' e.g.', out[1][2] if n<=5 else '')
