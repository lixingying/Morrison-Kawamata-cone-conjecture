"""Read a frozen manuscript and inventory citations and cross-references.
Uses only the Python standard library. Source line numbers start at one.
"""
from pathlib import Path
from collections import Counter,defaultdict
import re, json, sys, os, hashlib, csv
BASE=Path(__file__).resolve().parent
os.chdir(BASE)
R=Path(os.environ.get("ROOT",BASE.parents[2])).resolve()
IX=json.loads(Path('statements.json').read_text(encoding='utf-8'))
def text(p):
 return Path(p).read_text(encoding='utf-8')
def write(p,t):
 p=Path(p)
 if not p.exists() or text(p)!=t:p.write_text(t,encoding='utf-8')
def tsv(name,header,body):
 rows=[header.split('|')]+list(body)
 for a in rows:
  assert len(a)==len(rows[0]) and not any(('\t'in str(v)or'\n'in str(v)or'\r'in str(v))for v in a),(name,a)
 write('results/'+name+'.tsv',''.join('\t'.join(map(str,row))+'\n' for row in rows))
def entries(p,limit=None):
 for i,l in enumerate(text(p).splitlines(),1):
  if not l.strip() or l.lstrip().startswith('#'):continue
  a=[s.strip() for s in l.split('|')]
  if limit:
   assert len(a)<=limit,(p,i,l)
   a.extend(['']*(limit-len(a)))
  yield a
FILES={};lines={};srcs={};refs=[];ext=[];bib={};lab={};lt={};cites=Counter()
for s in text('INPUTS.sha256').splitlines():
 h,f=s.split('  ',1)
 if f.endswith('.tex'):
  p=R/f
  assert p.is_file()and hashlib.sha256(p.read_bytes()).hexdigest()==h,('changed or missing source',p)
  FILES[f]=text(p)
names=re.findall(r'\\input\{chapters/(\w+)\.tex\}',FILES['Smooth-Case/order.tex'])
assert len(names)==25
srcs={'F':'Smooth-Case/main.tex','C':'Smooth-Case/cover.tex','O':'Smooth-Case/order.tex'}
srcs.update({str(j):'Smooth-Case/chapters/'+s+'.tex' for j,s in enumerate(names,1)})
srcs.update({'B':'Smooth-Case/refs.tex','R':'Review/Reduction-to-the-Smooth-Case.tex','S':'Review/Specialization-of-Movable-Cones.tex','Q':'Review/Smooth-Log-Canonical-Targets-in-Dimension-Three.tex'})
assert set(srcs.values())==set(FILES),(set(FILES)-set(srcs.values()))
def volume(c):return c if c in {'R','S','Q'}else'M'
def doc(k):
 if k[0] in 'RSQ':return k[0]
 return k.split('.')[0]
def locus(c,i):return f'{c}.{i}'
for k,v in IX.items():
 c=doc(k);local=FILES[srcs[c]].splitlines()
 assert '\n'.join(local[v['start']-1:v['end']])==v['statement'],k
 for a in v['labels']:lt[volume(c),a]=k
for c,f in srcs.items():
 v=volume(c);src=FILES[f]
 ls=src.splitlines(); lines[c]=ls; internal=external=0
 for i,t in enumerate(ls,1):
  t=re.split(r'(?<!\\)%',t)[0]
  for a in re.findall(r'\\label\{([^}]+)\}',t):
   assert (v,a) not in lab,(v,a)
   lab[v,a]=(c,i)
  for j,m in enumerate(re.finditer(r'\\(eqref|ref|pageref|autoref)\{([^}]+)\}',t),1):
   internal+=1
   key=locus(c,i)+f'.r{j}'
   refs.append(dict(key=key,c=c,v=v,i=i,pos=m.start(),kind=m.group(1),ref=m.group(2)))
  for j,m in enumerate(re.finditer(r'\\cite(?:\[([^\]]*)\])?\{([^}]+)\}',t),1):
   external+=1
   for q,a in enumerate(m.group(2).split(','),1):
    a=a.strip();cites[v,a]+=1
    ext.append(dict(key=locus(c,i)+f'.c{j}.{q}',c=c,v=v,i=i,pos=m.start(),detail=m.group(1)or'',ref=a))
  for a,u in re.findall(r'\\bibitem\{([^}]+)\}\s*(.*)',t):
   assert(v,a)not in bib
   links=re.findall(r'\\href\{([^}]+)\}',u)
   bib[v,a]=dict(key=v+'/'+a,c=c,v=v,i=i,ref=a,entry=u,url=links[0]if links else'')
 assert internal==len(re.findall(r'\\(?:ref|eqref|pageref|autoref)\b',src)),f
 assert external==len(re.findall(r'\\cite\b',src)),f
 assert len([a for a in bib if bib[a]['c']==c])==len(re.findall(r'\\bibitem\b',src)),f
for e in refs:
 a=e['v'],e['ref'];e['to_c'],e['to_i']=lab[a];e['number']=lt.get(a,'')
for e in ext:assert(e['v'],e['ref'])in bib,e
assert len(set(e['key']for e in refs+ext))==len(refs)+len(ext)
def count():
 print(len(srcs),'sources',sum(len(a)for a in lines.values()),'lines',len(IX),'statements',len(lab),'labels')
 print('Internal',len(refs),'by type',Counter(e['kind']for e in refs),'across files',sum(e['c']!=e['to_c'] for e in refs))
 print('Citation commands',len(set((e['c'],e['i'],e['pos'])for e in ext)),'individual',len(ext),'bibliography',len(bib),'distinct keys',len(set(a for v,a in bib)))
 print('Unused bibliography',set(bib)-set(cites))
 for v in ('M','R','S','Q'):print(v,sum(e['v']==v for e in refs),'internal',sum(e['v']==v for e in ext),'external',sum(x==v for x,_ in bib),'bib')
def brief(c):
 ls=lines[c]
 for i,s in enumerate(ls,1):
  if re.search(r'\\(?:begin\{(?:lemma|theorem|proposition|corollary|definition|remark|proof)|end\{proof\}|(?:sub)*section|paragraph|begin\{thebibliography\})',s):
   print('%4d'%i,s[:92])
def skim(c,a=1,b=None,l=102):
 for i,s in enumerate(lines[c],1):
  if s and i>=a and (b is None or i<=b) and not s.startswith('\\newcommand'):print(f'{i:4}',s[:l] if l else s)
def xref(c):
 for e in refs:
  if e['c']!=c:continue
  print(e['key'],e['kind'],e['number'] or e['ref'],e['to_c'],e['to_i'])
def citations(c):
 for e in ext:
  if c!='*' and e['c']!=c:continue
  print(e['key'],e['ref'],e['detail'])
if __name__=='__main__':
 job=sys.argv[1]if sys.argv[1:]else'count'
 if job=='count':count()
 elif job=='skim':skim(sys.argv[2],*map(int,sys.argv[3:]))
 elif job=='bib':
  for k,b in bib.items():
   if sys.argv[2:] and not set(sys.argv[2:])&{k[0],k[1]}:continue
   print(b['key'],cites[k],b['entry'])
 elif job in ('brief','xref','citations'):
  for c in sys.argv[2:]:globals()[job](c)
