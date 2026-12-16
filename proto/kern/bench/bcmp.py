import math,sys
def rd(f): return {l.split()[0]:int(l.split()[1]) for l in open(f) if len(l.split())==2}
k=rd('/tmp/b_k.txt')
for nm in sys.argv[1:]:
    o=rd('/tmp/b_%s.txt'%nm)
    c=[n for n in k if n in o]
    g=math.exp(sum(math.log(o[n]/k[n]) for n in c)/len(c))
    print(nm, "funcs",len(c),"total",sum(o[n] for n in c)/1e6,"ms; kernel",sum(k[n] for n in c)/1e6,"ms; geomean time ratio other/kernel %.3f"%g)
    for suf in ['FiiZi','FAiiZi','FAxhmZm','FAxffZf','FAfAxfQdfZv']:
        cc=[n for n in c if n.endswith(suf) and (suf!='FiiZi' or not n.endswith('FAiiZi'))]
        if cc: print("   ",suf,len(cc),"%.3f"%math.exp(sum(math.log(o[n]/k[n]) for n in cc)/len(cc)))
