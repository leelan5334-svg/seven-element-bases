"""Finite adversarial tests for delicate steps. No part of the proof uses this script.
Use Python 3.11 or later. The tests run deterministically and need only the standard library.
"""
from itertools import combinations, combinations_with_replacement, product
from collections import defaultdict
from math import comb, gcd, prod
from random import Random

def check(ok,where):
    if not ok:raise AssertionError(where)

def sets(h,k):
    for p in combinations_with_replacement(range(k),h):
        yield tuple(p.count(i) for i in range(k))

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))

def signed():
    # Find apparent counterexamples by relaxing global optimality. If there is
    # a choice of representations with a constant block count, explicitly move
    # the denominations to cover the next integer. Values may be negative.
    inspected=cases=offcenter=collisions=0
    for h in range(2,6):
        for k in range(2,6):
            rows=list(sets(h,k))
            blocks=[b for b in product((0,1),repeat=k) if b[0]==0 and any(b)]
            by_block=[(b,[dot(b,x) for x in rows]) for b in blocks]
            for A in combinations(range(-4,6),k):
                vals=[dot(A,x) for x in rows]
                seen=set(vals)
                M=0
                while M in seen:M+=1
                inspected+=1
                if M<h:continue
                for b,tags in by_block:
                    avail=defaultdict(set)
                    for t,v in zip(tags,vals,strict=True):avail[t].add(v)
                    for c,old in list(avail.items()):
                        if not all(j in old for j in range(M)):continue
                        cases+=1
                        if c not in (0,h):offcenter+=1
                        shifts=[(M-w)//(h*e) for e in (-1,1) for w in avail.get(c+e,()) if (M-w)%h==0]
                        check(bool(shifts),(h,A,b,M,c,'no exchange'))
                        D=tuple(a+shifts[0]*(h*i-c) for a,i in zip(A,b,strict=True))
                        collisions+=len(set(D))<k
                        now={dot(D,x) for x in rows}
                        check(all(j in now for j in range(M+1)),(h,A,b,M,c,D))
    print(f'PASS fixed counts: {inspected} signed-set/order pairs, {cases} explicit extensions, {offcenter} with both parts used, {collisions} with collisions.')

def residues():
    # Direct layer recursion, independent of the paper's paired-block argument.
    trials=full=0
    for h in range(2,7):
        masks=range(1,1<<h)
        G=(1<<h)-1
        add=[[0]*(G+1) for _ in range(G+1)]
        for x in masks:
            for y in masks:
                z=0
                for i in range(h):
                    if x>>i&1:z|=((y<<i)|(y>>(h-i)))&G
                add[x][y]=z
        for X,Y,Z in product(masks,repeat=3):
            trials+=1
            layers=[1]+[0]*(2*h)
            for n in range(1,h+1):
                layers=[add[x][X]|(add[layers[j-1]][Y] if j else 0)|
                        (add[layers[j-2]][Z] if j>=2 else 0) for j,x in enumerate(layers)]
            for j in range(1,2*h):
                if j==h or layers[j]!=G:continue
                full+=1
                check(layers[j-1]==G or layers[j+1]==G,(h,X,Y,Z,j,layers))
    print(f'PASS ternary exchange: {trials} nonempty labelled residue triples modulo 2..6, {full} full noncentral interior layers. Arbitrary overlaps included.')

def packing():
    # Include repeated heights and offsets. Test the general affine counting
    # statement, including the height-dependent denominator D.
    rng=Random(8895)
    tests=groups=tagged=spaced=0
    for k in range(3,8):
        for h in range(2,10):
            rows=list(sets(h,k))
            for _ in range(12):
                a,b,c=sorted(rng.sample(range(-7,9),3))
                u=[a,b,c]+[rng.randrange(a,c+1) for _ in range(k-3)]
                D=(c-a)//gcd(c-a,b-a)
                bound=sum(comb(h-i*D+k-3,k-3) for i in range(h//D+1))
                heights=defaultdict(list)
                for x in rows:heights[dot(x,u)].append(x)
                tests+=1
                for val,xs in heights.items():
                    groups+=1
                    images=set()
                    quotients=set()
                    for x in xs:
                        for t in range(min(x[1],1)+1):
                            packed=(x[1]-t,x[2]+x[0]+t,*x[3:])
                            check(packed not in images and sum(packed)==h,(h,u,val,x,t))
                            images.add(packed)
                            tagged+=1
                        q=(*x[3:],x[1]//D)
                        check(q not in quotients,(h,u,val,x,D))
                        quotients.add(q)
                    check(2*len(xs)<=comb(h+k-2,k-2)+comb(h+k-3,k-3),(h,u,val,'tags'))
                    check(len(xs)<=bound,(h,u,val,'period'))
                    if a+c!=2*b:
                        check(D>=3 and len(xs)<=sum(comb(h-3*i+k-3,k-3)
                         for i in range(h//3+1)),(h,u,val,'sharp'))
                        spaced+=1
    print(f'PASS affine slices: {tests} profiles, {groups} nonempty fibers, {tagged} tagged images, {spaced} non-midpoint fibers.')

def det(A):
    # Fraction-free elimination, with row pivoting. No determinant expansion.
    A=list(map(list,A))
    if not A:return 1
    n=len(A)
    sg=p=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:return 0
        if j!=i:A[i],A[j]=A[j],A[i];sg=-sg
        for j in range(i+1,n):
            for l in range(i+1,n):
                t=A[j][l]*A[i][i]-A[j][i]*A[i][l]
                check(t%p==0,'Bareiss division')
                A[j][l]=t//p
        p=A[i][i]
    return sg*A[-1][-1]

def determinants():
    rng=Random(20261227)
    matrices=sharp=mixed=0
    for n in range(1,9):
        for t in range(500):
            r=t%n
            h=rng.randrange(1,10)
            ds=[rng.randrange(1,12) for i in range(r)]+[h]*(n-r)
            A=[]
            for i,d in enumerate(ds):
                def row():
                    f=[0]*(n+1)
                    for _ in range(d):f[rng.randrange(n+1)]+=1
                    return f
                v=tuple(a-b for a,b in zip(row(),row(),strict=True))[:n]
                if t%17==0:v=tuple(d*int(i==j) for j in range(n))
                A.append(v)
            z=abs(det(A))
            matrices+=1
            sharp+=z==prod(ds)
            check(z<=prod(ds),(ds,A,z))
            for j in {0,n-1,t%n}:
                N=[(*x[:j],int(i>=r),*x[j+1:]) for i,x in enumerate(A)]
                check(abs(det(N))<=(n-r)*h**(n-r-1)*prod(ds[:r]),(A,ds,r,j))
                mixed+=1
    print(f'PASS determinant bound: {matrices} matrices up to 8 by 8, {sharp} saturations, {mixed} mixed Cramer numerators.')

if __name__=="__main__":
    signed()
    residues()
    packing()
    determinants()
    print("Finite stress tests only. The universal claims use separate proofs.")
