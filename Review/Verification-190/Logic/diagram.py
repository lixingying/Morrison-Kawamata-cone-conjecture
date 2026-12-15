"""Rebuild the offline project reader from the graph, the checks and the frozen TeX."""
from pathlib import Path
import os, json, sys
if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--root',help='absolute path to Threefold-Cone-Argument')
 parser.add_argument('--output',help='write Graph.html to a new location')
 parser.add_argument('--check',action='store_true',help='check exact reproducibility')
 options=parser.parse_args()
 if options.root:os.environ['ROOT']=str(Path(options.root).resolve())
 target=Path(options.output).resolve() if options.output else Path(__file__).resolve().parent.parent/'Graph.html'
from audit import *
def snapshot():
 from access import access,usedworks,limited
 from obligations import scope,original,rules_at,provider_rows,phases,horder
 item={}
 def ordered(steps):return ids(steps).split()
 def opens(k):return original(k)[0].split()
 def closes(k):return original(k)[1].split()
 hypotheses={h:dict(text=s.statement,role=s.explanation,origins=ordered(s.origin),n=horder[h],
        retained=[k for k in order if h in opens(k)],closed={})for h,s in sorted(scope.items())}
 examples=defaultdict(list)
 for h,k,n,w,dist,number,total,base,alt,path,site in provider_rows():
  if base:examples[h,k].append(path.split(' > '))
 for k in order:
  for h in closes(k):
   rule=rules_at[k][h]
   n,=[n for (j,v,n),r in phases.items() if j==h and v==k and r&1]
   hypotheses[h]['closed'][k]=dict(mode=rule.kind,lines=rule.site,why=rule.reason,
     paths=examples[h,k],inherits=list(rule.stronger),round=n)
   assert len(examples[h,k])==len(rule.proofs)
 for k in order:
  ch=reg[k]
  first=location(k)
  item[k]=dict(title=titles[k],c=ch,n=ind[k],type=roles[k],page=IX[k]['page']if k in IX else 0,
    src=srcs[ch],lines=first,retains=opens(k),closes=closes(k),spans=sorted([x,y]for c,x,y,t in span[k]),note=notes[k],
    local=printed(k),second=check(k)[0],evidence=check(k)[2],site=check(k)[1],
    a=global_status(k),b=global_status(k,True),needs=ids(data[k]).split(),users=ids(out[k]).split(),
    causes=ids(problems[k]).split(),remains=ids(fixed[k]).split(),
    own=ids(direct[k][0]).split(),missing=len(outstanding[k]),issues=len(srcIssues[k]),
    up=len(prior[k]),down=len(later[k]))
 use={t[0]:dict(scope=t[5],refs=t[6],lines=t[7],fit=t[8],why=t[9])for t in arguments()}
 extlinks=[dict(id=k,step=u,line=l,ref=a,printat=b,role=c,rating=d,fit=e,loc=f,why=g,href=h,book=i,
    access=access(k)[0],basis=access(k)[1],qualified=access(k)[0] in limited,works=sorted(usedworks[k]))
    for k,u,l,_,a,b,c,d,e,f,g,h,i in exts()]
 books={k:dict(edition=bi(k)[2],memo=bi(k)[3],match=bi(k)[0],at=v["entry"],url=bi(k)[1]) for k,v in bitems.items()}
 intern=[list(t) for t in record_table()]
 rootset={f:stems(f)for f in group(set().union(*problems.values()),None)}
 return dict(nodes=item,hypotheses=hypotheses,uses=use,ext=extlinks,books=books,refs=intern,lines=lines,roots=rootset,
     stats=dict(steps=len(data),claims=len(IX),checked=len(nodes),applied=len(edges),cited=len(cit_log),allcites=len(ext)))
def page():
 d=snapshot()
 raw=json.dumps(d,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
 assert json.loads(raw)==d
 p=text("reader.txt")
 assert p.count('DATA_IN_JSON')==1
 return p.replace('DATA_IN_JSON',raw)
if __name__=='__main__':
 doc=page().encode('utf-8')
 if options.check:
  assert target.read_bytes()==doc,'stale Graph.html'
  print('Offline reader matches the frozen passages and proof records.')
 else:
  if target.exists() and not options.output:raise SystemExit('Pass --output Graph.html explicitly to replace a working copy.')
  target.write_bytes(doc)
  print('Wrote',target,len(doc))
