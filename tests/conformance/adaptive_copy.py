# A copy that the program makes of a function's code shows the forms that its instructions take, for a function of the library too.
import dis, importlib._bootstrap, opcode, textwrap

def forms(f):
    return [i.opname for i in dis.get_instructions(f, adaptive=True) if i.opname in opcode._specialized_instructions and "__" not in i.opname]

func = importlib._bootstrap._handle_fromlist
func.__code__ = func.__code__.replace()
print(forms(func))
for i in range(8):
    func(importlib._bootstrap, ["x"], lambda *args: None)
print(forms(func))

textwrap.indent.__code__ = textwrap.indent.__code__.replace(co_name="other")
print(forms(textwrap.indent))
for i in range(8):
    textwrap.indent("a\nb", "> ")
print(textwrap.indent.__code__.co_name, forms(textwrap.indent))
