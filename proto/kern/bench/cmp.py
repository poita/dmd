import sys
ref={l.split()[0]:l.split()[1:] for l in open('/tmp/val_ref.txt')}
k={}
for l in open(sys.argv[1]):
    p=l.split()
    if p: k[p[0]]=p[1:]
ok=0;bad=[]
for n,v in k.items():
    if n in ref and ref[n]==v: ok+=1
    else: bad.append(n)
print("match",ok,"of",len(k),"ref",len(ref)); print("bad",bad[:40])
