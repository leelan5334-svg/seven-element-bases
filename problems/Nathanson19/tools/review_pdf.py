"""Independent audit of the table extracted from the actual PDF (pypdfium2).
The numerical engine enumerates multiplicities and merges intervals. It does
not import the project's scripts or use bitsets, Lean evaluation, or coin DP.
Use --pdf PATH and --csv PATH if files are not in the documented layout.
"""
import argparse, csv, hashlib, re
from math import comb,prod
from pathlib import Path
import pypdfium2 as pdfium

def check(ok, detail):
    if not ok: raise ArithmeticError(detail)

def table(src):
    doc=pdfium.PdfDocument(src)
    rows=[]
    pat=re.compile(r'^(\d+)(?:[–-](\d+))?\s+(\d+)\s+(\d+)\s+'
                   r'(\d+(?:,\s*\d+)*)\s+(−|-|A|U|V\d+)\s+(\d+)\s+(\d+)$')
    for no in range(len(doc)):
        page=doc[no]
        text=page.get_textpage().get_text_range().replace('\r','\n')
        for ln in text.splitlines():
            m=pat.fullmatch(ln.strip())
            if not m:continue
            lo,hi,t,L,av,kind,margin,where=m.groups()
            first=tuple([0,1]+[int(n) for n in av.split(',')])
            rows.append((no+1,int(lo),int(hi or lo),int(t),int(L),first,kind,int(margin),int(where)))
    check(len(rows)==22 and len({r[0] for r in rows})==1,('table',len(rows)))
    return rows

def intervals(A,n):
    """For each number of terms beyond 0 and 1, enumerate all multiplicities.
    A sum b using j such terms supplies the entire run [b,b+n-j]. Unused
    places can be either 0 or 1. Coalesce runs starting at the same b first.
    """
    if A==(0,): return 1,1
    check(A[:2]==(0,1) and tuple(sorted(set(A)))==A,(A,n))
    starts={}
    leaves=0
    def visit(i,b,room):
        nonlocal leaves
        if i==len(A):
            leaves+=1
            if room>starts.get(b,-1):starts[b]=room
            return
        for x in range(room+1):visit(i+1,b+x*A[i],room-x)
    visit(2,0,n)
    check(leaves==comb(n+len(A)-2,len(A)-2),('multiplicity count',A,n))
    frontier=0
    for left in sorted(starts):
        if left>frontier:break
        frontier=max(frontier,left+starts[left]+1)
    return frontier,leaves

def R(k,h):return comb(h+k-4,k-2)+comb(h+k-3,k-3)
def B(k,h):return (comb(h+k-2,k-2)+comb(h+k-3,k-3))//2
def S(k,h):return sum(comb(k-3+i,k-3) for i in range(h,-1,-3))

def main():
    root=Path(__file__).resolve().parents[1]
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--pdf',type=Path,default=root/'output/pdf/seven-bases.pdf')
    p.add_argument('--csv',type=Path,default=root/'experiments/construction/witnesses.csv')
    p.add_argument('--cr',type=Path,default=root/'data/challis_robinson.csv')
    p.add_argument('--emit',type=Path)
    args=p.parse_args()
    print("PDF SHA256",hashlib.sha256(args.pdf.read_bytes()).hexdigest())
    rows=table(args.pdf)
    with args.csv.open(encoding="utf8",newline="") as f:
        computed=[tuple(map(int,x)) for x in list(csv.reader(f))[1:]]
    seeds=set()
    cache={}
    leaves=0
    def gap(A,n):
        nonlocal leaves
        if (A,n) not in cache:
            g,l=intervals(A,n)
            leaves+=l
            cache[A,n]=g
        return cache[A,n]
    def verify(A,t,L):
        seeds.add((A,t,L))
        check(A[-1]<=L and gap(A,t)==L,('seed',A,t,L,gap(A,t)))
    recovered=[]
    margins=[]
    report=[]
    for pn,lo,hi,t,L,A,kind,delta,hstar in rows:
        if kind in ('−','-'): C,u,K=(0,),0,1
        elif kind=='A': C,u,K=A,t,L
        elif kind=='U': C,u,K=(0,1),1,2
        else:
            d=int(kind[1:])
            C,u,K=(0,1,d),d-1,2*d-1
        verify(A,t,L)
        verify(C,u,K)
        local=[]
        for h in range(lo,hi+1):
            p=h if kind in ('−','-') else h//2 if kind=='A' else t
            q=h-p
            check(t<=p<=h and u<=q,(h,p,q,t,u))
            P=L+(p-t)*max(A)
            Q=K+(q-u)*max(C)
            g1,g2=gap(A,p),gap(C,q)
            check(g1>=P and g2>=Q,(h,g1,g2,P,Q))
            base=sorted(set(A)|{P*c for c in C})
            check(len(base)==7 and base[0]==0,(h,base))
            old,cap,sharp=R(7,h),B(7,h),S(7,h)
            check(cap==prod(h+i for i in (1,2,3,4,10))//240,h)
            margin=P*Q-cap
            check(margin>0 and P*Q>=h,(h,margin))
            recovered.append((h,p,q,P,Q,P*Q,cap,margin,old,*base))
            local.append((margin,h))
            report.append([h,p,q,P,g1,Q,g2,P*Q,cap,sharp,old,margin])
        check(min(local)[0]==delta and (delta,hstar) in local,(lo,hi,delta,hstar,local))
        margins.extend(local)
    check([h for _,h in margins]==list(range(2,204)), 'partition')
    check(len(seeds)==26 and recovered==computed, 'printed data differ from witnesses.csv')
    print(f'PASS all 22 PDF rows on page {rows[0][0]}, all {len(seeds)} distinct seeds, 202 orders, 16 CSV fields per order.')
    print(f'PASS extended factors checked by complete interval enumeration: {len(cache)} distinct (set,order) pairs, {leaves} multiplicity vectors.')
    print('Minimum margin (value, order):', min(margins), min(m for m in margins if 26<=m[1]<=172))
    check(min(margins)==(3,2) and min(m for m in margins if 26<=m[1]<=172)==(3784,60),'margin')
    check(recovered[58][3:8]==(31348,142,4451416,4447632,3784),'order 60 narrative')
    if args.emit:
        with args.emit.open('w',encoding='utf8',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow('h p q P gap_left Q gap_right product B S3 R margin'.split())
            writer.writerows(report)
    A=(0,1,19,157,896,5656,19313)
    values=[gap(A,n) for n in (25,26,27)]
    check(values==[129784,149097,168410],values)
    check((B(7,26),R(7,26),R(7,27),S(7,26))==(98658,146160,173971,66627),'case checks')
    check(gap((0,1,13,34),13)==260,'small factor')
    direct=gap((0,1,13,34,260,3380,8840),26)
    check(direct>=67600>66627,'small product')
    print('PASS first gaps for the separate 25/26/27 example:',*values)
    print('PASS independent seven-element product at order 26. Direct first gap',direct,'claimed lower bound 67600.')
    with args.cr.open(encoding='utf8',newline='') as f:
        cr=list(csv.DictReader(f))
    check([int(x['h']) for x in cr]==list(range(8,26)),'CR ranges')
    for row in cr:
        h=int(row['h'])
        A=(0,)+tuple(int(row[f'a{j}']) for j in range(1,7))
        check(gap(A,h)==int(row['n_paper'])+1>R(7,h),('CR',h))
    print('PASS all 18 historical order-8-to-25 examples by separate multiplicity enumeration.')
    # Compare the recurrence independently with its closed form and the two bounds.
    count=0
    for h in range(2,257):
        curr=[1]
        for k in range(3,31):
            j=k-2
            rr=comb(k-1,2)+1 if h==2 else prev[j]+curr[j-1]
            curr.append(rr)
            check(rr==R(k,h) and ((B(k,h)<rr)==(k<=h)),(h,k,'recurrence/tags'))
            check(S(k,h)+comb(h+k-5,k-3)<=rr and S(k,h)<rr,(h,k,'quotient'))
            count+=1
        prev=curr
    print(f'PASS threshold cross-check for {count} parameter pairs (illustrative, not the general proof).')
    # Direct polynomial identity after translating r=35+x; uses exact integers.
    co=[240*35**(6-i)*comb(6,i) for i in range(7)]
    fac=[1]
    for c in (210,211,212,213,219):
        fac=[a*c+6*b for a,b in zip(fac+[0],[0]+fac)]
    diff=[v-w for v,w in zip(co,fac+[0])]
    check(diff==[2994893160,13901378076,1923928020,107808360,3029760,42624,240],diff)
    check(all(x>0 for x in diff),'tail positivity')
    print('PASS radix-tail polynomial coefficients (increasing powers):',*diff)
    print('PASS checks used no bitset or minimum-coin recurrence. Large products verified via both factors.')
if __name__=='__main__':main()
