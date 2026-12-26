"""Steane [[7,1,3]] logical |0> via the Lean-compiled circuit, checked independently."""
import os
os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ.get('PATH', '')
import subprocess, itertools
HX = ["1010101","0110011","0001111"]          # Hamming [7,4] check rows (X and Z checks)
basis = ";".join(",".join(r) for r in HX)
out = subprocess.run(['lake','env','lean','--run','Main.lean','1',basis],capture_output=True,text=True,check=True).stdout.splitlines()
print("compiled circuit:"); print("\n".join("  "+l for l in out))
had=[tuple(map(int,l.split()[1].split('.'))) for l in out if l[0]=='H']
gat=[(l.split()[1],l.split()[2]) for l in out if l[0]=='M']
qb=lambda s: tuple(map(int,s.split('.')))
states=set()
for bits in itertools.product((0,1),repeat=len(had)):
    on={h for h,b in zip(had,bits) if b}
    for c,t in gat:
        cs=[qb(x) for x in c.split(',') if x]
        if all(x in on for x in cs): on^={qb(t)}
    states.add(tuple(int((i,0) in on) for i in range(7)))
xs=[tuple(map(int,r)) for r in HX]
add=lambda a,b: tuple((x+y)%2 for x,y in zip(a,b))
print("support size:",len(states),"(expected 8)")
print("X-stabilizers preserve state:",all({add(s,x) for s in states}==states for x in xs))
print("Z-stabilizers all +1 (even overlap):",all(sum(a*b for a,b in zip(s,z))%2==0 for s in states for z in xs))
print("logical Z=ZZZZZZZ is +1 (all weights even):",all(sum(s)%2==0 for s in states))
print("is logical |0>, not |1>: distinct from all-ones shift:",tuple([1]*7) not in states)
print("gates:",len(had),"H +",len(gat),"MCX; max controls:",max([len([x for x in c.split(',') if x]) for c,_ in gat],default=0))
