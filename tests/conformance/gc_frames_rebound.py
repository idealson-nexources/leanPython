# A variable that has another value from one collection to the next: what only the old one led to is garbage, though the collector knew it to be alive.
import gc, weakref
class N: pass
ended = []
refs = []
def node(name, next=None):
    n = N()
    n.me, n.next, n.name = n, next, name  # a cycle: only the collector ends it
    refs.append(weakref.ref(n, lambda r: ended.append(name)))
    return n
def collect(what):
    ended.clear(); gc.collect()
    print(what, sorted(ended))

def rebound():
    many = [[i] for i in range(6000)]  # enough for the collector to remember what does not change
    x = node("a", node("b", node("c")))
    collect("first"); collect("again")
    x = x.next; collect("one step on")
    x = x.next; collect("and another")
    y = x; x = None; collect("in another variable")
    y.next = node("d"); collect("one more"); collect("kept")
    y.next.next = y; y = y.next; collect("the new one, which leads back")
    del y; collect("deleted")
    return len(many)
rebound()

def walk():
    head = None
    for i in range(6000): head = node(i, head)
    gc.collect(); gc.collect()
    at = head; del head
    for i in range(4):
        for j in range(1000): at = at.next
        ended.clear(); gc.collect(); print("walked", at.name, len(ended), min(ended), max(ended))
    left = 0
    while at: left += 1; at = at.next
    del at
    ended.clear(); gc.collect(); print("the end", left, len(ended))
walk()

def closed():
    many = [[i] for i in range(6000)]
    x = node("in a closure", node("next"))
    def turn():
        nonlocal x
        x = x.next
    collect("closure"); collect("closure again")
    turn(); collect("turned")
    turn(); collect("turned again")
    return many
closed()

names = {"node": node, "collect": collect}
exec("""
many = [[i] for i in range(6000)]
x = node("named", node("next"))
collect("exec"); collect("exec again")
x = x.next; collect("one step on")
del x; collect("deleted")
""", names)

def swapped():
    # two variables that change places: each leads to what the other one did
    many = [[i] for i in range(6000)]
    a, b = node("a", node("a2")), node("b", node("b2"))
    collect("two"); a, b = b, a; collect("swapped")
    a.next, b.next = b.next, a.next; collect("parts swapped")
    a = None; collect("without b")
    print(b.next.name, len(many))
swapped(); collect("all")
