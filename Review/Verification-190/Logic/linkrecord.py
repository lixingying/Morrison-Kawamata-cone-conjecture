"""Offline record of the HTTP check. The application audit does not rely on HTTP status."""
from audit import *
probe={}
for url,status,mime,dest,code in json.loads(text(BASE/'printed-addresses.json')):
 assert url.startswith('https://') and url not in probe
 assert not any('?' in u or '#' in u for u in (url,dest))
 assert len(status)==3 and status.isdigit() and type(code) is int
 probe[url]=(status,mime,dest,code)
assert set(probe)=={b['url'] for b in bitems.values() if b['url']}
follow={}
for keys,kind,where,note in entries(BASE/'observations.txt',4):
 assert kind and note
 for key in keys.split():
  url=bitems[key]['url']
  assert url in probe and url not in follow,(key,url)
  follow[url]=(kind,where,note)
assert set(follow)=={u for u,(s,m,d,c) in probe.items() if s!='200' or c}
def observations():
 for key,b in bitems.items():
  url=b['url']
  status,mime,dest,code=probe.get(url,('','','',''))
  if not url:
   kind,where,note='no printed URL','','See the edition and source records for this entry.'
  else:
   kind,where,note=follow.get(url,('responded','','The address answered a HEAD request. Use the separate edition and application checks for its contents.'))
  yield key,locus(b['c'],b['i']),url,status,mime,dest,code,kind,where,note,bi(key)[1],ids(bybook[key])
def export_links():
 tsv('LinkChecks','Work|Location|Printed URL|HTTPS HEAD|Media type|Last address or redirect|Client status|Finding|Second source or locator|Separate observation|Source used for identity|Uses',observations())
def test_links():
 rows=list(observations())
 assert len({a[0] for a in rows})==len(bitems)==len(rows)
 assert all((bool(a[2])==bool(a[3])) and (a[7]!='responded' or (a[3]=='200' and a[6]==0)) for a in rows)
 assert follow[bitems['M/ACMnotes']['url']][0]==follow[bitems['M/SC']['url']][0]=='not found'
 assert follow[bitems['M/GK']['url']][0]=='method refused'
 print('Printed bibliography addresses',len(probe),'for',sum(bool(a[2])for a in rows),'entries. Separate observations',len(follow))
if __name__=='__main__':test_links()
