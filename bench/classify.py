import sys,re,collections
cat=collections.Counter()
def cls(dso,sym):
    if '[k]' in sym or 'kernel' in dso: return 'kernel (page faults etc)'
    s=sym
    if re.search(r'malloc|free|memmove|memcpy|memset|memcmp|calloc|realloc|_int_',s) and 'D3dmd' not in s: return 'malloc/mem*'
    m=re.search(r'_D3dmd7backend(\d+)([a-z0-9A-Z_]+)',s)
    if m:
        rest=s.split('_D3dmd7backend')[1]
        # parse module name
        mm=re.match(r'(\d+)',rest); n=int(mm.group(1)); mod=rest[len(mm.group(1)):][:n]
        if mod in('x86','arm'):
            r2=rest[len(mm.group(1))+n:]; m2=re.match(r'(\d+)',r2); n2=int(m2.group(1)); sub=r2[len(m2.group(1)):][:n2]
            if sub.startswith('lir'): return 'be: LIR'
            return 'be: codegen (x86 cg*/cod*)'
        if mod in('gflow','gother','gdag','go','gloop','glocal','gsroa','grange','blockopt','cgelem','evalu8','inliner','dvec','gcse','vecloop','vecop'): return 'be: optimiser'
        if mod in('cgcs','cgsched','codebuilder','cgreg','cod1','cod2','cod3','cod4','cod5','nteh','eh','cgxmm','cg87','ptrntab','disasm86'): return 'be: codegen (x86 cg*/cod*)'
        if mod in('elfobj','machobj','mscoffobj','dwarf','dwarfdbginf','dwarfeh','dt','dout','cgobj','cv8','cgcv','melf','mach'): return 'be: object/data out'
        if mod in('el','symbol','type','ty','barray','mem','aarray','dlist','cc','oper','var','global','util2','debugprint','drtlsym','backconfig','elpicpie','elem'): return 'be: el/symbol/util'
        return 'be: other '+mod
    if re.search(r'_D3dmd(4glue|3e2ir|3s2ir|6toobj|5toctype|6tocsym|5todt|9toir|4toir|7objc|6iasm|8parallel|10inlinecost|6inline|3lib|5tocvdebug|9eh)',s) or 'ToElemVisitor' in s or 'S2irVisitor' in s: return 'glue (AST->elem)'
    if re.search(r'_D3dmd(5lexer|5parse|6tokens|10identifier|4root11stringtable|7astbase)',s) or 'Lexer' in s or 'Parser' in s: return 'fe: lex/parse'
    if 'dinterpret' in s or 'Interpret' in s or 'ctfe' in s.lower(): return 'fe: CTFE'
    if re.search(r'templat|Template',s): return 'fe: templates'
    if re.search(r'mangle|Mangle',s): return 'fe: mangling'
    if 'D3dmd' in s or 'dmd' in dso: return 'fe: semantic/other'
    return 'other '+dso
for l in open(sys.argv[1]):
    m=re.match(r'\s*([\d.]+)%\s+(\S+)\s+(.*)',l)
    if not m: continue
    p=float(m.group(1)); dso=m.group(2); sym=m.group(3).strip()
    cat[cls(dso,sym)]+=p
tot=sum(cat.values())
for k,v in cat.most_common(): print(f"{v:6.2f}%  {k}")
print(f"{tot:6.2f}% total")
