from audit import *
from branches import groups
def report_stats():
 c=dict(steps=len(data),extras=len(data)-len(IX),arcs=sum(map(len,data.values())),local=len(nodes),uses=len(edges),bibs=len(bib_log),pubs=len(bib),external=len(ext),citations=len(cit_log),added=len(implicit),issues=len(groups(set().union(*problems.values()))),pending=len(set().union(*outstanding.values())))
 from obligations import scope,flow,at,gates,certificate,provider_rows,phases,whole,withdrawal
 providers=list(provider_rows())
 c.update(assumptions=len(scope),assumed=sum(bool(b)for b in at.values()),
          assumeuses=len(flow),closings=len(gates),secondround=sum(n>1 for h,k,n in phases),
          conditional=sum(v[0]=='conditional'for v in nodes.values()),
          conditionaluses=sum(nodes[u][0]=='conditional' for k in whole for u in whole[k]),
          conditionedges=len(certificate),witnesses=len(providers),immediate=sum(r[4]==1 for r in providers),
          fieldnorm=len(withdrawal('FieldNorm','23.Divergence')),
          genericcone=len(withdrawal('GenericCone','R.Terminal')))
 s=''.join(r'\newcommand{\dg'+k+'}{'+str(v)+'}\n' for k,v in c.items())
 s+=r'\newcommand{\dgtable}{'+'\n'
 for k in ['1.1','10.4','24.2','25.Cone','25.7','R1','S3','Pair.R','Pair.S','Q1','Q2','Target']:
  s+=r'\texttt{'+k+'} & '+str(len(prior[k]))+' & '+str(len(later[k]))+' & '+str(len(groups(problems[k])))+' & '+str(len(outstanding[k]))+r' \\'+'\n'
 from exposure import popcount,Route,names,need,universe,remaining,obstructions,literal
 q=Route(names)
 s+='}\n'
 n=impact('7.459.c1.1');v=impact('10.4')
 for nm,m in dict(nar=len(n),narnum=len(n&set(IX)),ten=len(v),tennum=len(v&set(IX)),joint=len(v&n),shared=len((prior['Pair.S']&prior['Pair.R'])-prior['25.Cone']-{'25.Cone'})).items():
  s+=r'\newcommand{\dg'+nm+'}{'+str(m)+'}\n'
 s+=r'\newcommand{\dgroutes}{'+'\n'
 for k in ('25.Cone','Pair.R','Pair.S','Target'):
  a=len(prior[k]);b=sum(need(k,j)==universe for j in data)-1;d=len(q.prerequisites(k))
  s+=r'\texttt{'+k+'} & '+str(a)+' & '+str(b)+' & '+str(d)+r' \\'+'\n'
  assert popcount(remaining(obstructions(k,literal)))==(1<<(len(names)-2))
 return s+'}\n'
if __name__=='__main__':print(report_stats(),end='')
