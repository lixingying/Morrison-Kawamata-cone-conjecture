#!/usr/bin/env python3
"""Compare selected derivations without editing the frozen graph or its source inventory."""
import sys, os
from pathlib import Path
if __name__ == '__main__':
 import argparse
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--root',help='path to the Threefold-Cone-Argument directory')
 parser.add_argument('--route',default='original',help='original, all, or a comma-separated list of names')
 parser.add_argument('--choices',action='store_true',help='test every selection of alternative proof groups')
 parser.add_argument('--list',action='store_true',help='describe the available changes')
 parser.add_argument('--goal',default='Target',help='one step ID to test')
 parser.add_argument('--drop',action='append',default=[],help='simulate removing a step, edge, citation or entry, repeatable')
 parser.add_argument('--drop-access',action='append',default=[],help='withdraw proof uses in an access category, repeatable')
 parser.add_argument('--drop-work',action='append',default=[],help='withdraw a work across all volumes and additional uses, repeatable')
 parser.add_argument('--literal',action='store_true',help='withdraw every wrongly located or unverified proof citation as well')
 parser.add_argument('--repairs',action='store_true',help='allow assessed repairs retained in this graph')
 parser.add_argument('--require-clear',action='store_true',help='return a failure code on a registered mathematical blocker')
 parser.add_argument('--test',action='store_true',help='test the combined routes')
 params=parser.parse_args()
 if params.root:os.environ['ROOT']=str(Path(params.root).resolve())
from audit import *
from branches import evidence as stripevidence
from alternates import substitutions
from typing import NamedTuple

class Change(NamedTuple):
 route: str
 caller: str
 remove: tuple
 add: str
 line: str
 reason: str

changes=[
 Change('flag','2.Flag',('2.49.c1.1',),'2.EqualDegree','49',
  'Choose the two equal multiples on the ray of the ample class. The threefold cotangent bundle is stable by the degree-one test, and restriction on a nodal member plus properness gives an open set of smooth flags of that degree with semistable restriction. Tensor and finite-pullback arguments on the curve are retained.'),
 Change('sobolev','4.Sobolev',('4.46.c1.2',),'4.DirectSobolev','46',
  'On the scaled smooth balls use radial Jacobian comparison, the uniform volume lower bound and the direct potential estimate in dimension greater than two. This gives the full critical exponent and the lower order term used for the cutoff scalar length.'),
 Change('fixed','1.Dual',('1.186.c1.1','1.Fixed>1.Dual'),'1.PrimeTest','186',
  'The minimizer has positive prescribed volume and the functional is strictly positive on all nonzero effective classes. Apply the single prime subtraction to this class. The proof of 1.Fixed is still required. The general result about the negative part is omitted.'),
 Change('sign','1.Graph',('X.1.Negativity',),'1.SurfaceSign','92-97',
  'On the normal projective graph take D equal to p*H minus q*H⁺. The first summand is nef and the second is relatively trivial over q. The divisor pushes to zero by smallness, so its negative is effective.'),
 Change('sign','2.Conductor',('X.2.Negativity',),'1.SurfaceSign','242',
  'Over the normalization the difference of the resolved canonical class plus the strict conductor and the pullback from the Cartier surface has pushforward zero and is relatively nef by minimality. This proves the conductor inequality.'),
 Change('sign','2.7',('X.2.Signed',),'1.SurfaceSign','246',
  'Use the signed exceptional divisor on the common projective resolution over the end of the threefold program. The pullback of the nef class supplies the required relative nefness by numerical equivalence.'),
 Change('sign','2.Curves',('X.2.Antiample',),'1.SurfaceSign','320',
  'The difference of the very ample divisor and the pullback of its rational Cartier direct image is relatively ample, hence relatively nef, and pushes to zero. Its negative is the desired effective sum.'),
 Change('sign','Q.Small',('X.Q.Small',),'1.SurfaceSign','107',
  'The canonical pullback from the minimal source less the one from the target is nef over the target. The contraction extracts no divisors, so the pushforward is zero. This proves the required nonpositivity.'),
 Change('sign','Q.Error',('X.Q.Negative',),'1.SurfaceSign','160',
  'The smooth projective surface W maps birationally to smooth Y. The difference L minus the pullback of its direct image is nef over the target and has zero pushforward. It equals minus N.'),
 Change('sign','Q.Minimal',('X.Q.Minimal',),'1.SurfaceSign','218',
  'The two maps of the common smooth surface resolution are over the same base. The first canonical pullback less the second is relatively nef over the second, with nonpositive pushforward by smoothness. Interchange projections as well.'),
 Change('cofactor','7.Extension',('7.137.c1.1',),'7.Bootstrap','137',
  'The second argument proves the same extension for a continuous potential in complex dimension three, with a locally finite two-measure exception, bounded first derivatives on the complement, two-sided Hermitian bounds and smooth positive density. Both original applications are retained.'),
 Change('band','7.5',('7.Triangulation>7.5',),'7.Comparison','190',
  'The space is a good metric limit. Local contractions and the constant-sheaf comparison apply to each open set in the argument. The proof of the higher direct image statement is unchanged.'),
 Change('band','7.11',('7.Triangulation>7.11','7.441.c1.2'),'7.MoveSupport','431-441',
  'Retain goodness, ordinary H₄ vanishing, an open band with compact upper sublevel and a finite regular two-cycle in the interior. The support argument supplies precisely an ordinary second homology class on the regular band with the prescribed image.'),
 Change('criterion','7.Stein',('7.459.c1.1',),'7.Criterion','459',
  'Use the exhaustion criterion in Theorem II on p. 195 of the same article, with its historical ambient condition checked. This changes the locator only. Withdrawing the entire paper still removes the input.'),
 Change('strip','10.One',tuple(keyedge(j,'10.One')for j in data['10.One']),'10.Direct','250',stripevidence),
 *[Change('regularity',k,(r,),j,site,why) for k,r,j,site,why in substitutions],
 Change('trace','19.Normal',('18.6>19.Normal','19.Rank>19.Normal'),'19.ZeroTrace','258-262',
  'At zero speed the horizontal conclusion has already been supplied by 19.Horizontal. The two vertical traces now kill the remaining bracket. This does not remove the rank bound needed earlier to prove horizontality.'),
 Change('wall','25.Wall',('25.Home>25.Wall',),'25.Second','196',
  'The common limit is identified in 25.Identify. Integral scaling and the approximation conditions in 25.Approx provide the completion with the required extension of the regular embedding. Both charts use the same polarization. Retain local smooth convergence.'),
 Change('residue','R.Moduli',('R.Inversion>R.Moduli',),'R.Residue','186',
  'The two algebraic families are Gorenstein over the comparison curve with normal canonical Cartier special fibre. Residue lifting proves the required strict positivity over it. A valuation dominating the base is treated on the smooth generic fibre.'),
 Change('residue','R.Separate',('R.Inversion>R.Separate',),'R.Residue','192-194',
  'Each central valuation distinct from the other is exceptional over the other total space, with centre on its reduced Cartier fibre. Residue lifting gives positive order of the canonical generator, all that the comparison of signs requires.'),
 Change('residue','S.Valuation',('R.Inversion>S.Valuation','S.121.c1.1'),'R.Residue','121-122',
  'Use the argument on the algebraic comparison curve with Gorenstein total spaces and reduced normal terminal fibres. Strict positivity over the other fibre suffices. No vanishing theorem on an arbitrary formal base is invoked.'),
 Change('density','R.Kernel',('R.Connected>R.Kernel',),'R.Density','316',
  'The abelian variety conclusion is obtained on the projective complex klt variety with numerically trivial K. Its complex points form a complex torus, hence admit division by any positive integer.'),
 Change('density','R.Lifts',('R.Connected>R.Lifts',),'R.Density','320',
  'The same connected group is an abelian variety under the klt hypotheses on W. Multiplication by the order of H on its period torus is onto with finite kernel. These are the two group facts used for lifting.'),
 Change('density','S.Kernel',('R.Connected>S.Kernel',),'R.Density','368',
  'The complex klt projective W with numerically trivial canonical class has an abelian identity component. The period torus supplies roots and finite torsion of bounded order.'),
 Change('density','Q.Geometric',('X.Q.Connected',),'R.Density','128',
  'After the same abstract identification of algebraically closed fields the smooth projective surface has torsion K and is klt. This proof of the abelian identity component is dimension independent. The finite component kernel is still checked by graphs.'),
 Change('density','Q.Rigidity',('Q.214.c1.1',),'R.Density','214',
  'The geometric generic smooth projective surface has torsion canonical bundle. The abelian identity component so obtained is proper, which descends to the perfect field of definition. Rigidity itself remains a separate input.'),
 Change('cut','S2',('S.Chambers>S2',),'S.CutCover','348',
  'On the projective terminal threefold with trivial canonical class, cut the effective rational polyhedral covering itself by the closed movable cone. This gives the same two inputs, membership in the actual effective movable cone and coverage of its interior under the specified image subgroup.'),
 Change('field','Q3',('Q.SurfaceCone>Q3',),'Q.Galois','128',
  'The direct proof supplies a rational polyhedral covering for automorphisms over k on the smooth geometric K-torsion surface descended to k. This controls the rays of the actual pencils. It does not require lifting every Galois-invariant isometry.'),
 Change('duality','Q.Translate',('Q.Nonvanish>Q.Translate',),'Q.Dual','214-216',
  'For the geometric smooth torsion-K surface the volume-form pairing on a finite étale cover gives a nonzero differential of the same difference homomorphism to the elliptic curve. Geometric surjectivity suffices before Poincaré reducibility over k.')]
names=tuple(dict.fromkeys(c.route for c in changes))
# A source locator can be wrong even if the intended theorem implies the application.
literal={u for u,e in useids.items() if ci(e)[1]=='proof' and (ci(e)[2] in {'wrong','unverified'} or bi(byuse[u][-1])[0] in {'wrong','unverified'})}
def select(s):
 if s=='all':return set(names)
 if s=='original':return set()
 a=set(s.split(','))
 if not a<=set(names):raise ValueError('Unknown route(s) '+', '.join(sorted(a-set(names))))
 return a

class Route:
 def __init__(self,routes):
  self.names=tuple(n for n in names if n in routes)
  self.g={k:tuple(v) for k,v in data.items()}
  self.calls={k:tuple(active[k])for k in order}
  self.omit=defaultdict(set)
  self.replacements=[]
  for c in changes:
   if c.route not in routes:continue
   self.replacements.append(c)
   k=c.caller
   for u in c.remove:
    self.omit[k].add(u)
    if '>'in u:
     j,t=u.split('>')
     assert k==t and j in self.g[k],c
     self.g[k]=tuple(x for x in self.g[k] if x!=j)
    else:
     assert u in self.calls[k],c
     self.calls[k]=tuple(x for x in self.calls[k] if x!=u)
   assert c.add in data and c.add not in self.g[k] and c.reason,c
   self.g[k]+=(c.add,)
  self.o=kahn(self.g)
  assert len(self.o)==len(data) and not scc(self.g)
  TopologicalSorter(self.g).prepare()
  self.idx={k:i+1 for i,k in enumerate(self.o)}
  self.r=reverse(self.g)
  self.broken={};self.unfixed={};self.pending={}
  for k in self.o:
   for store,original in ((self.broken,direct[k][0]),(self.unfixed,newissues[k]),(self.pending,direct[k][1])):
    store[k]=set.union(original-self.omit[k],*(store[x] for x in self.g[k]))
 def prerequisites(self,k):
  seen={k}
  for u in reversed(self.o):
   if u in seen:seen.update(self.g[u])
  return seen-{k}
 def starts(self,key):
  if key in data:return {key}
  if key in byuse:
   v=byuse[key][0]
   return {v}if key in self.calls.get(v,())else set()
  if key in bitems:return set().union(*(self.starts(u) for u in bybook[key]))
  if '>' in key:
   j,k=key.split('>',1)
   if j in self.g.get(k,()):return {k}
   if j in data.get(k,()) or any(c.caller==k and j==c.add for c in changes):return set()
  raise ValueError('Unknown withdrawal '+key)
 def impacted(self,key):
  seen=self.starts(key)
  for k in self.o:
   if k in seen:seen.update(self.r[k])
  return seen
 def walk(self,key,k):
  a=[v for x in sorted(self.starts(key), key=self.idx.get) if (v:=chain(self.r,x,k))]
  return ([] if key in data else [key])+min(a,key=len) if a else []
 def why(self,k,drop=(),repaired=False):
  return (self.unfixed if repaired else self.broken)[k]|self.pending[k]|{key for key in drop if self.walk(key,k)}
 def here(self,k):
  return [c for c in self.replacements if c.caller in self.prerequisites(k)|{k}]

def test_routes():
 # If the union of every possible edge is acyclic, every subset is acyclic.
 big={k:list(qq)for k,qq in data.items()}
 for c in changes:
  big[c.caller].append(c.add)
  refnumber(c.caller,c.line)
  assert check(c.add)[0] in ('holds','detail','conditional')
  assert c.add not in data[c.caller]
 assert all(len(q)==len(set(q))for q in big.values())
 assert not scc(big) and len(kahn(big))==len(big)
 TopologicalSorter(big).prepare()
 empty=Route(set())
 assert empty.broken==problems and empty.unfixed==fixed and empty.pending==outstanding
 assert empty.o==order
 assert not any(empty.pending.values())
 assert all(empty.impacted(k)==impact(k) for k in set.union(*fixed.values())|set(literal))
 for name in names:
  only=Route({name})
  for c in only.replacements:
   assert c.caller in only.impacted(c.add)
   assert not set(c.remove)&set(only.calls[c.caller])
   for u in c.remove:assert not only.starts(u)
 combined=Route(names)
 assert len(combined.replacements)==len(changes)
 assert not any(combined.pending.values())
 for c in changes:
  assert c.caller in combined.impacted(keyedge(c.add,c.caller))
  assert all(not combined.starts(u) for u in c.remove)
 for k in ('25.Cone','Pair.R','Pair.S','Target'):
  up=combined.prerequisites(k)
  assert {'10.Direct','10.Balls','10.Strip','14.DirectSign','14.TraceForms','14.Seed','14.Holes','14.Elliptic','25.Second','25.Identify','25.Approx','19.ZeroTrace','19.Rank','18.6'}<=up
  assert not {'10.4','10.Support','14.SourceChart','25.Home'}&up
  assert not combined.why(k)
  assert not combined.walk('M/arXiv-2412.19288',k) and not combined.walk('M/ACMnotes',k)
  assert combined.walk('10.Strip',k)
  assert {'7.MoveSupport','7.Comparison','7.Bootstrap','1.SurfaceSign','1.PrimeTest','1.Fixed'}<=up
  assert not up&{'7.Triangulation'}
  assert {'2.EqualDegree','4.DirectSobolev','2.1','2.Tensor'}<=up
  assert not combined.walk('M/Fle',k) and not combined.walk('M/SC',k)
  assert all(not combined.walk(u,k)for u in ('M/CCaf','M/Tri','M/Bred','M/Nak','R/KM','S/KM','Q/KM'))
 assert (combined.impacted('10.4')=={'10.4'})
 assert '7.459.c1.1' in literal and '9.154.c3.1' in literal
 assert '7.459.c1.1' in empty.why('Target',literal) and '7.459.c1.1' not in empty.why('Q1',literal)
 assert combined.walk('M/Nar','Target') and combined.walk('X.7.Criterion','25.Cone')
 assert not combined.walk('7.459.c1.1','Target')
 assert not combined.why('Target',literal)
 assert not combined.why('Pair.R',literal) and not combined.why('Pair.S',literal)
 for k in ('Pair.R','Pair.S'):
  assert not {'R.Inversion','R.Connected'}&combined.prerequisites(k)
  assert {'R.Residue','R.Density'}<=combined.prerequisites(k)
 assert 'S.CutCover' in combined.prerequisites('Pair.S') and 'S.Chambers' not in combined.prerequisites('Pair.S')
 assert 'S2' not in combined.prerequisites('Pair.R')
 for k in ('Q1','Target'):
  assert {'Q.Galois','Q.Dual','Q.Obstruction','Q.Centralizer','R.Density'}<=combined.prerequisites(k)
  assert not {'Q.Nonvanish','Q.SurfaceCone','R.Connected'}&combined.prerequisites(k)
  assert not combined.walk('Q.128.c1.1',k) and not combined.walk('Q.214.c2.1',k)
 assert combined.walk('Q.113.c1.1','Q1') # same Kawamata paper, unrelated use
 assert not combined.walk('10.Strip','Q2') and not combined.walk('25.Cone','Q2')
 for u in set.union(*combined.broken.values()):assert combined.impacted(u)=={k for k in order if u in combined.broken[k]}
 for k in combined.o:
  assert all(combined.idx[j]<combined.idx[k] for j in combined.g[k])
  r={k}
  for v in combined.o:
   if r.intersection(combined.g[v]):r.add(v)
  assert r==combined.impacted(k)
 print('Compared original, each single choice and all choices. The union graph is acyclic, covering',2**len(names),'possible combinations.')

goals=['7.12','10.1','14.1','19.1','24.2','25.Cone','25.7','R1','S2','S3','Q1','Q2','Q.UnconditionalReal','Pair.R','Pair.S','Target']
def export_routes():
 tsv('RouteChanges','Choice|Caller|Withdrawn uses|Replacement|New application|Application lines|Reason',
     ((c.route,c.caller,' '.join(c.remove),c.add,keyedge(c.add,c.caller),refnumber(c.caller,c.line),c.reason)for c in changes))
 def chart():
  for name in ['original',*names,'all']:
   a=Route(select(name))
   for k in goals:
    up=a.prerequisites(k)
    applied=[c for c in a.replacements if c.caller in up|{k}]
    yield name,k,len(up),len(applied),' '.join(keyedge(c.add,c.caller) for c in applied),ids(a.broken[k]),ids(a.unfixed[k]),ids(a.pending[k]),ids(a.why(k,literal)-a.broken[k]-a.pending[k]),ids(up-prior[k]),ids(prior[k]-up)
 tsv('RouteChecks','Choice|Step|Prerequisites|Changes in proof|Replacements|Mathematical defects|Defects after repairs|Outstanding records|Additional wrong locator uses|New prerequisites|Removed prerequisites',chart())
 obj=Route(names)
 tsv('CombinedOrder','New index|Step|Direct prerequisites|Retained external inputs|Withheld uses|Mathematical defects|Remaining after repairs|Outstanding checks',
     ((obj.idx[k],k,ids(obj.g[k]),ids(obj.calls[k]),ids(obj.omit[k]),ids(obj.broken[k]),ids(obj.unfixed[k]),ids(obj.pending[k]))for k in obj.o))

if __name__=='__main__':
 if params.list:
  for c in changes:print(c.route,', '.join(c.remove),'->',keyedge(c.add,c.caller),c.reason)
 if params.test:test_routes()
 if params.goal not in data:sys.exit('Unknown step '+params.goal)
 k=params.goal
 if params.drop_access or params.drop_work:
  from access import by_access,by_work
  try:params.drop.extend(sorted(by_access(params.drop_access)|by_work(params.drop_work),key=natural))
  except ValueError as exc:sys.exit(str(exc))
 if params.choices:
  if params.route!='original':sys.exit('Use --choices without --route.')
  from exposure import show
  try:free=show(k,params.drop,params.repairs,params.literal)
  except ValueError as exc:sys.exit(str(exc))
  if params.require_clear and not free:sys.exit(1)
  sys.exit(0)
 try:
  obj=Route(select(params.route))
  dropped=set(params.drop)|(literal if params.literal else set())
  issues=obj.why(k,dropped,params.repairs)
 except ValueError as exc:sys.exit(str(exc))
 print('Route',', '.join(obj.names)or'original','for',k,'under its stated hypotheses.')
 print(len(obj.prerequisites(k)),'transitive prerequisites.',len(obj.here(k)),'substitutions on this proof.')
 for c in obj.here(k):print('  ',c.route,'=>',keyedge(c.add,c.caller))
 for u in sorted(dropped,key=natural):print('Withdraw',u,'affects',len(obj.impacted(u)),'steps and',('reaches'if obj.walk(u,k)else 'does not reach'),k)
 for u in sorted(issues,key=natural):print('Blocker',' -> '.join(obj.walk(u,k)))
 if not issues:print('No registered mathematical blocker under these choices. This is not a proof certificate.')
 if params.require_clear and issues:sys.exit(1)
