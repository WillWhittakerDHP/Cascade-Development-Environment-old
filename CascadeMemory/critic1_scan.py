import os, re, sys
root = os.path.dirname(os.path.abspath(__file__))
dev = {}
for d, _, fs in os.walk(root):
    for f in fs:
        if f.endswith('.lean'):
            p = os.path.join(d, f)
            r = os.path.relpath(p, root)
            t = open(p, encoding='utf8').read()
            imps = re.findall(r'^(?:public )?import (\S+)', t, re.M)
            body = re.sub(r'/-.*?-/', '', t, flags=re.S)
            dev[r] = (imps, body)
def tag(m):
    m = m.replace('CascadeMemory.', '')
    m = m.replace('Cascade.', '')
    return m.split('.')[0]
want = {'Inquiry', 'Organization', 'State'}
print('files whose home+imports touch at least two of the three:')
for r, (imps, body) in sorted(dev.items()):
    home = r.split(os.sep)[0].replace('.lean', '')
    s = ({home} | {tag(i) for i in imps}) & want
    if len(s) >= 2:
        print(home, '|', r, '|', [i for i in imps if tag(i) in want])
print()
for pat in sys.argv[1:]:
    print('==', pat)
    for r, (imps, body) in sorted(dev.items()):
        n = len(re.findall(pat, body))
        if n:
            print(n, r)
