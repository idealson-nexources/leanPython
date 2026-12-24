"""What the replacement of pydantic (`PythonLib/src/pydantic`, `pydantic_core`) has, compared with pydantic itself: validation of the usual types in lax and
strict mode and from JSON, errors, constraints, serialization, models and their configuration, validators, unions. `pydantic_subset.out` is what CPython 3.12
prints with pydantic 2.14.4 from PyPI: for the table of types and values a digest of 12 results (all of them with `-v`), and a line for each case written
below it. Between the two, which type of a union takes a value.

The replacement may refuse what pydantic accepts, but only with NotImplementedError: `tests/replacements.sh` counts these lines and compares all others."""
import collections
import datetime as D
import decimal
import enum
import functools
import hashlib
import re
import sys
import typing
import uuid
import warnings
from collections.abc import Callable, Iterable, Mapping, Sequence
from typing import Annotated, Any, ClassVar, Final, Generic, Literal, NamedTuple, NotRequired, Optional, TypedDict, TypeVar, Union
import annotated_types as at
import pydantic
from pydantic import *
from pydantic import alias_generators
import pydantic.dataclasses
import dataclasses
from pydantic_core import PydanticCustomError, PydanticKnownError, PydanticUndefined, core_schema

warnings.simplefilter("ignore")
Dec = decimal.Decimal


class Color(enum.Enum):
    RED = "red"
    BLUE = "blue"


class Num(enum.IntEnum):
    ONE = 1
    TWO = 2


class MyInt(int):
    pass


class MyStr(str):
    pass


class Plain:
    x = 1

    def __repr__(self):
        return "Plain()"


class Point(BaseModel):
    x: int
    y: int = 0


class TD(TypedDict):
    a: int
    b: NotRequired[str]


class NT(NamedTuple):
    a: int
    b: str = "z"


@dataclasses.dataclass
class DC:
    a: int
    b: str = "z"


def show(v):
    if isinstance(v, (list, tuple, set, frozenset, collections.deque)) and not hasattr(v, "_fields"):
        s = [show(x) for x in v]
        return f"{type(v).__name__}({', '.join(sorted(s) if isinstance(v, (set, frozenset)) else s)})"
    if isinstance(v, dict):
        return f"{type(v).__name__}({', '.join(show(k) + ': ' + show(x) for k, x in v.items())})"
    if isinstance(v, (int, float, str, bytes, bytearray)) and type(v) is not bool and not isinstance(v, enum.Enum):
        return f"{type(v).__name__}:{v!r}"
    return re.sub(" at 0x[0-9a-f]+", "", repr(v))


def errors(e):
    out = []
    for x in e.errors(include_url=False):
        ctx = {k: v for k, v in x.get("ctx", {}).items() if k != "error"}
        said = x["msg"] if x["type"] != "json_invalid" else ""  # the replacement reads JSON with the module json
        if not said:
            ctx = {}
        out.append(f"{'.'.join(map(str, x['loc']))}: {x['type']}: {said}{' ' + show(ctx) if ctx else ''}")
    return "; ".join(out)


def result(f, short=False):
    try:
        return show(f()).replace("\n", "\\n")
    except ValidationError as e:
        if short:
            return "INVALID " + "; ".join(f"{'.'.join(map(str, x['loc']))}: {x['type']}" for x in e.errors(include_url=False))
        name = re.sub(r"functools.partial\(<function (\w+) at 0x\w+>, [^)]*\)", r"\1", e.title)
        return f"INVALID {name}: {errors(e)}".replace("\n", "\\n")
    except NotImplementedError as e:
        return f"not implemented: {e}"
    except Exception as e:
        return f"{type(e).__name__} {getattr(e, 'code', None) or ''}".rstrip()


TYPES = """int float bool str bytes None Any Dec Color Num D.date D.datetime D.time D.timedelta uuid.UUID list[int] tuple[int,str] tuple[int,...] set[int] frozenset[str]
dict[str,int] Optional[int] Union[int,str] Union[str,int] Union[int,float,bool] int|list[int] Literal["a",1] Literal[Num.ONE] Point TD NT DC list dict tuple set
collections.deque[int] Sequence[int] Mapping[str,int] Iterable[int] type type[int] Callable collections.OrderedDict[str,int] bytearray object MyInt Plain
StrictInt StrictStr StrictBool StrictFloat PositiveInt NonNegativeInt constr(min_length=2) conint(gt=1,lt=5)""".split()
VALUES = """0 1 -1 2 2**70 1.0 1.5 float("nan") float("inf") True False None "" "1" "1.0" "1.5" "abc" "red" "true" "yes" "2024-01-02" "2024-01-02T03:04:05"
"2024-01-02T03:04:05Z" "03:04" "P1DT2H" "12345678-1234-5678-1234-567812345678" "1e3" "\\t7\\t" "1_000" "a" b"" b"1" b"abc" b"\\xff" bytearray(b"ab") [] [1] [1,2] ["1","x"]
(1,"a") () {1} frozenset({"a"}) {} {"a":1} {"a":"1"} {"x":1} {"x":"q"} {"a":1,"c":2} {1:2} Dec("1") Dec("1.5") Color.RED Num.ONE MyInt(1) MyStr("a") Plain() Plain int
D.date(2024,1,2) D.datetime(2024,1,2) D.datetime(2024,1,2,3) D.time(1,2) D.timedelta(1) uuid.UUID(int=5) Point(x=1) NT(1) DC(1) range(2) collections.deque([1]) len
iter([1,"2"]) {"a":1}.keys() 1700000000 1700000000.5""".split()
JSON = """0 1 -1 1.0 1.5 true null "" "1" "1.5" "abc" "red" "2024-01-02" "2024-01-02T03:04:05" "03:04:05" "P1D" "12345678-1234-5678-1234-567812345678" [] [1] [1,"a"] ["1"]
{} {"a":1} {"x":"1"} {"x":1,"y":2} {"1":2} [1 NaN 123456789012345678901234567890""".split()
verbose = "-v" in sys.argv


def table(t):
    try:
        a = TypeAdapter(eval(t))
    except Exception as e:
        said = f"not implemented: {e}" if isinstance(e, NotImplementedError) else type(e).__name__
        yield from [said] * (2 * len(VALUES) + 2 * len(JSON))
        return
    for v in VALUES:
        yield f"{v} => {result(lambda: a.validate_python(eval(v)), True)}"
        yield f"{v} strict => {result(lambda: a.validate_python(eval(v), strict=True), True)}"
    for v in JSON:
        yield f"json {v} => {result(lambda: a.validate_json(v), True)}"
        yield f"json {v} strict => {result(lambda: a.validate_json(v, strict=True), True)}"


for t in TYPES:
    lines = list(table(t))
    if verbose:
        for l in lines:
            print(t, "<-", l)
        continue
    for i in range(0, len(lines), 12):
        part = lines[i:i + 12]
        refused = [l for l in part if "not implemented" in l]
        print(f"{t}, from {i}:", refused[0] if refused else hashlib.sha256("\n".join(part).encode()).hexdigest()[:16])

UNION = """int float bool str bytes Dec D.date D.datetime D.timedelta uuid.UUID Color Num list[int] tuple[int,...] set[int] dict[str,int] Point DC TD
RootModel[int] Any list[Any] dict Literal["a",1]""".split()
for v, js in [(v, False) for v in """1 1.0 True "1" "1.5" "a" "red" "2024-01-02" "PT5S" b"1" [1] (1,) {1} {"a":1} {"x":1} {"x":"1"} Dec("1") Num.ONE D.date(2024,1,2)
D.datetime(2024,1,2) DC(1)""".split()] + [(v, True) for v in '''1 1.0 1.5 "1" "a" "red" "2024-01-02" "2024-01-02T03:04:05" "PT5S"
"12345678-1234-5678-1234-567812345678" [1] {"a":1} {"x":1}'''.split()]:
    # which type of a union takes the value, for each pair of types: `<` the first, `>` the second, `=` both would do the same, `-` none, `R` refused
    def take(t):
        a = TypeAdapter(t)
        return result(lambda: a.validate_json(v) if js else a.validate_python(eval(v)), True)
    alone = [(t, take(t)) for t in map(eval, UNION)]
    for x, (t, a) in zip(UNION, alone):
        row = ""
        for u, b in alone:
            r = take(Union[t, u])
            row += "R" if "not implemented" in r else "-" if r.startswith("INVALID") else "=" if r == a == b else "<" if r == a else ">" if r == b else "?"
        print("json" * js, v, "in a union of", x, "and each other =>", row if "R" not in row else "not implemented: " + row)

CASES = r'''
class A(BaseModel):
    a: int = 1
    b: int = 2
    @field_validator("a", "b")
    @classmethod
    def f(cls, v, info: ValidationInfo): return v + (10 if info.field_name == "a" else 20)
    @field_validator("a", mode="before")
    @classmethod
    def g(cls, v): return int(v) * 2
class M(A):
    @field_validator("a", "b")
    @classmethod
    def f(cls, v): return v + 100
    @field_validator("a", mode="before")
    @classmethod
    def h(cls, v): return int(v) * 3
A(a=1, b=1) ; M(a=1, b=1) ; M(a="1") ; M() ; M(b="x")
class A(BaseModel):
    a: int = 1
    @model_validator(mode="after")
    def f(self):
        object.__setattr__(self, "a", self.a + 1)
        return self
class M(A):
    @model_validator(mode="after")
    def g(self):
        object.__setattr__(self, "a", self.a * 10)
        return self
A(a=1) ; M(a=1) ; M() ; TypeAdapter(list[M]).validate_python([{"a": 3}]) ; TypeAdapter(M).validate_python(M(a=1))
class M(A):
    @model_validator(mode="after")
    def f(self): return self
M(a=1)
class M(BaseModel):
    a: int
    b: int = 0
    log: list = []
    @field_validator("b")
    @classmethod
    def f(cls, v, info):
        return v + info.data.get("a", 1000)
M(a=1, b=2) ; M(a="x", b=2) ; M(a=5)
class M(BaseModel):
    a: Any
    @field_validator("a", mode="wrap")
    @classmethod
    def f(cls, v, h, info): return [h(v), info.mode, info.context, info.field_name, info.config and info.config.get("title"), sorted(info.data)]
M(a=1) ; M.model_validate({"a": 1}, context={"k": 1}) ; M.model_validate_json('{"a": 1}', context=5)
class M(BaseModel):
    a: int = 0
    b: int = 0
    @field_validator("a")
    @classmethod
    def f(cls, v):
        raise PydanticCustomError("mine", "it is {what}, {n}", {"what": "bad", "n": v})
    @field_validator("b")
    @classmethod
    def g(cls, v):
        raise PydanticKnownError("greater_than", {"gt": 5})
M(a=1) ; M(b=1) ; M(a=1, b=2)
class M(BaseModel):
    a: int = 0
    @field_validator("a")
    def f(cls, v): return v + 1
    @field_validator("a", check_fields=False)
    @staticmethod
    def g(v): return v * 2
M(a=1) ; M(a=2)
class M(BaseModel):
    a: int = 1
    b: list[int] = [1]
    @field_validator("a", mode="plain")
    @classmethod
    def f(cls, v): return ("plain", v)
M(a="q") ; M(a="q").model_dump() ; M().b is M().b
class M(BaseModel):
    a: int = Field("5", validate_default=True)
    b: int = "5"
    c: Annotated[int, Field(ge=3)] = 1
M() ; M(b="7")
class M(BaseModel):
    a: int = Field("z", validate_default=True)
M()
class A(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True, frozen=True)
    a: int = 1
class M(BaseModel):
    n: A
    m: dict[str, A] = {}
M(n={"a": "1"}) ; M(n={"a": 1, "z": 2}) ; M(n={"a": 1}, m={"k": {"a": True}}) ; M(n=A()) ; M.model_validate_json('{"n": {"a": 1}}') ; M(n={}).n.a ; hash(M(n={}).n) == hash(A())
class M(A):
    b: str = "x"
M(a="1") ; M(b=1) ; M(z=1) ; M.model_config == {"extra": "forbid", "strict": True, "frozen": True} ; sorted(M.model_config)
class M(BaseModel):
    a: int = 1
    b: list[Point] = [Point(x=1)]
__import__("copy").copy(M()) == M() ; __import__("copy").copy(m := M()).b is m.b ; __import__("copy").deepcopy(m).b is m.b ; m.model_copy().b is m.b ; m.model_copy(deep=True).b is m.b ; m.model_copy(update={"a": "x"}).model_fields_set ; M().b[0] is M().b[0]
__import__("pickle").loads(__import__("pickle").dumps(Point(x=1))) ; __import__("pickle").loads(__import__("pickle").dumps(Point(x=1))).model_fields_set ; Point(x=1).__getstate__() ; Point.model_construct(x=1).__dict__
class M(BaseModel):
    p: Point
    l: list[Point] = []
class B(Point):
    z: int = 9
M(p=B(x=1)) ; M(p=B(x=1)).model_dump() ; M(p=B(x=1)).model_dump(serialize_as_any=True) ; M(p=B(x=1), l=[B(x=2)]).model_dump_json() ; M(p=B(x=1)) == M(p=Point(x=1)) ; M(p=Point(x=1)).p is M(p=Point(x=1)).p ; M(p=(q := B(x=1))).p is q
class M(BaseModel):
    a: SerializeAsAny[Point]
M(a=B(x=1)).model_dump() ; M(a=B(x=1)).model_dump_json()
class M(BaseModel):
    a: int
    def __init__(self, a, **kw): super().__init__(a=a * 2, **kw)
M(1) ; M(a=2) ; M.model_validate({"a": 3}) ; TypeAdapter(M).validate_python({"a": 3}) ; M(a="1") ; M(None)
class M(BaseModel):
    a: int = 1
    @property
    def twice(self): return self.a * 2
    @classmethod
    def make(cls): return cls(a=5)
    @staticmethod
    def st(): return 7
    def __len__(self): return 3
    def __eq__(self, o): return isinstance(o, M)
M().twice ; M.make() ; M.st() ; len(M()) ; M(a=1) == M(a=2) ; hash(M()) ; M.model_construct(a=4).twice ; setattr(M(), "twice", 1)
class M(BaseModel):
    a: dict[int, int] = {}
    b: dict[Color, int] = {}
    c: dict[tuple[int, int], str] = {}
    d: set[int] = set()
    e: dict[str, list[Point]] = {}
M(a={"1": "2"}, b={"red": 1}, c={(1, 2): "x"}) ; M(a={"1": "2"}, b={"red": 1}, c={(1, 2): "x"}).model_dump_json() ; M(a={"x": 1, 2: "y"}) ; M(c={(1, "z"): "x"}) ; M(d=[1, "1", 2]) ; M(d=["x"]) ; M(e={"k": [{"x": 1}, {"y": 1}]}) ; M(b={"red": 1}).model_dump(mode="json") ; M(e={"k": [{"x": 1}]}).model_dump(exclude={"e": {"k": {0: {"y"}}}})
M(e={"k": [{"x": 1}, {"x": 2}]}).model_dump(include={"e": {"k": {"__all__": {"x"}}}}) ; M(e={"k": [{"x": 1}, {"x": 2}]}).model_dump(exclude={"e": {"k": {-1}}}) ; M().model_dump(exclude={"a": True, "b": ..., "c": False}) ; M(a={1: 2, 3: 4}).model_dump(include={"a": {1}})
class M(BaseModel):
    a: int = Field(alias="A")
    b: list[int] = Field([], validation_alias=AliasChoices("B", "bb"))
    c: int = Field(0, validation_alias=AliasPath("p", "q", 1))
M(A=1, bb=[1]) ; M(A="x", bb=["y"]) ; M(A=1, B=[1], bb=[2]) ; M(A=1, p={"q": [1, 2]}) ; M(A=1, p={"q": [1]}) ; M(A=1, p=5) ; M.model_validate({"A": 1, "p": {"q": [0, "z"]}}) ; M.model_construct(A=1, bb=3) ; M.model_construct(a=1)
class M(BaseModel):
    model_config = ConfigDict(alias_generator=AliasGenerator(validation_alias=lambda n: n.upper(), serialization_alias=lambda n: n + "_"), populate_by_name=True)
    a: int = 1
    b: int = Field(2, alias="own")
    c: int = Field(3, alias="low", alias_priority=1)
    @computed_field
    @property
    def d(self) -> int: return 4
M(A=5) ; M(a=5) ; M().model_dump(by_alias=True) ; M(own=3) ; M(B=3) ; M(C=9) ; M(low=9) ; M.model_json_schema() ; M.model_json_schema(mode="serialization")
class M(BaseModel):
    a: int = 1
    @computed_field(alias="Z", repr=False)
    @property
    def z(self) -> str: return "z"
    @computed_field
    @functools.cached_property
    def y(self) -> list[int]: return [self.a]
M() ; M().model_dump() ; M().model_dump(by_alias=True) ; M().model_dump_json(by_alias=True) ; (m := M()).y is m.y ; m.model_dump(include={"y"}) ; M().model_dump(exclude_none=True) ; M().model_dump(round_trip=True)
class M(BaseModel):
    a: int = 1
    b: int = 2
    c: Point = Point(x=1)
    @field_serializer("a", "b")
    def s(self, v, info): return f"{info.field_name}{v}{info.mode}"
    @field_serializer("c")
    def t(self, v: Point) -> dict: return v
M().model_dump() ; M().model_dump_json() ; M().model_dump(exclude={"a"})
class M(BaseModel):
    a: int = 1
    b: Any = None
    @field_serializer("a", return_type=str)
    def s(self, v): return str(v)
    @field_serializer("b", when_used="json-unless-none")
    def t(self, v): return "J"
M().model_dump() ; M().model_dump(mode="json") ; M(b=1).model_dump(mode="json") ; M(b=1).model_dump()
class M(BaseModel):
    a: int = 1
    @field_serializer("*")
    def s(self, v): return -v
M().model_dump() ; M(a=3).model_dump_json()
class M(BaseModel):
    a: int = 1
    @field_serializer("a")
    def s(self, v): raise ValueError("no")
M().model_dump() ; M().model_dump_json()
class M(BaseModel):
    a: list["Point"] = []
    b: Optional["Later"] = None
class Later(BaseModel):
    q: int = 1
M(b={"q": "2"}) ; M.model_rebuild() ; M(b={"q": "2"}) ; M(b={"q": "x"})
T = TypeVar("T")
K = TypeVar("K", bound=int)
V = TypeVar("V", int, str)
class G(BaseModel, Generic[K, V]):
    k: K
    v: V
G(k="1", v="1") ; G(k="x", v=1) ; G[int, str](k=1, v=1) ; G[MyInt, int].__name__ ; G[int, int](k=1, v="x") ; G[int, str](k=1, v="a") == G(k=1, v="a") ; G[int]
class H(G[int, T], Generic[T]):
    t: T
H[str](k=1, v="a", t="b") ; H[int](k=1, v="a", t="b") ; H[int].__mro__[1].__name__ ; H(k=1, v=1, t=[1])
class N(BaseModel, Generic[T]):
    x: T
class M(BaseModel):
    n: N[int]
    o: N[list[T]] | None = None
M(n={"x": "1"}) ; M(n=N(x="1")) ; M(n=N[int](x=1)) ; M(n=N[str](x="1")) ; M(n=N[str](x="z")) ; M(n={"x": "z"}) ; repr(M(n={"x": 1}))
Al = typing.TypeAliasType("Al", list[int])
TypeAdapter(Al).validate_python(["1"]) ; TypeAdapter(Al).validate_python(["x"]) ; TypeAdapter(typing.NewType("NI", int)).validate_python("1") ; TypeAdapter(Annotated[Union[int, str], Field(union_mode="left_to_right")]).validate_python("1") ; TypeAdapter(Optional[Annotated[int, Field(gt=3)]]).validate_python(2) ; TypeAdapter(Annotated[Optional[int], Field(gt=3)]).validate_python(2) ; TypeAdapter(Annotated[Optional[int], Field(gt=3)]).validate_python(None) ; TypeAdapter(list[Annotated[str, Field(max_length=1)]]).validate_python(["ab", "c", ""])
TypeAdapter(Annotated[list[int], AfterValidator(sorted)]).validate_python([3, "1"]) ; TypeAdapter(Annotated[str, BeforeValidator(str.strip), Field(min_length=1)]).validate_python("  ") ; TypeAdapter(Annotated[str, AfterValidator(str.strip), Field(min_length=1)]).validate_python("  ") ; TypeAdapter(Annotated[int, WrapValidator(lambda v, h: h(v) if v != "z" else 0)]).validate_python("z") ; TypeAdapter(dict[str, Any]).validate_python({"a": 1, 2: 3}) ; TypeAdapter(tuple[int, *tuple[str, ...]]).validate_python((1, "a", "b"))
TypeAdapter(Point).validate_python({"x": 1}).model_fields_set ; TypeAdapter(Point).dump_json(Point(x=1)) ; TypeAdapter(list[Point]).dump_python([Point(x=1)], mode="json") ; TypeAdapter(TD).validate_python({"a": "1", "z": 2}) ; TypeAdapter(TD).validate_python({"b": 1}) ; TypeAdapter(NT).validate_python(["1"]) ; TypeAdapter(NT).validate_python({"a": "1", "b": "c"}) ; TypeAdapter(NT).validate_python([]) ; TypeAdapter(NT).validate_python([1, "b", 3]) ; TypeAdapter(TD).dump_python({"a": 1, "b": "x"}) ; TypeAdapter(NT).dump_json(NT(1)) ; TypeAdapter(TD).json_schema() ; TypeAdapter(NT).json_schema()
class TD2(TD, total=False):
    c: Point
    d: typing.Required[int]
TypeAdapter(TD2).validate_python({"a": 1, "d": 2, "c": {"x": "4"}}) ; TypeAdapter(TD2).validate_python({"a": 1, "c": {}}) ; TypeAdapter(TD2).dump_json({"a": 1, "d": 2, "c": Point(x=1)}) ; sorted(TD2.__required_keys__)
class M(BaseModel):
    a: int
    b: Point | None = None
def err(f, k=None):
    try: f()
    except ValidationError as e: return k(e) if k else e
err(lambda: M(a="x")).errors() ; err(lambda: M(a="x", b={"x": "q"})).errors(include_url=False, include_input=False, include_context=False) ; err(lambda: M(a="x")).error_count() ; str(err(lambda: M(a="x"))) ; str(err(lambda: M(a="x", b=[1] * 40))) ; err(lambda: M()).json() ; err(lambda: M(a=[1, {"k": "v" * 60}])).title ; str(err(lambda: M(b={}))) ; repr(err(lambda: M(a=None)))
str(err(lambda: M.model_validate_json('{"a": "x"}'))) ; str(err(lambda: M(a="é" * 70))) ; str(err(lambda: M(a=Plain()))) ; str(err(lambda: M(a=b"\xff"))) ; isinstance(err(lambda: M()), ValueError) ; err(lambda: M()).args ; str(err(lambda: M(a={i: i for i in range(50)})))
class M(BaseModel):
    a: int
    @field_validator("a")
    @classmethod
    def f(cls, v): raise ValueError("boom")
str(err(lambda: M(a=1))) ; err(lambda: M(a=1)).errors()[0]["ctx"] ; err(lambda: M(a=1)).json(include_url=False) ; type(err(lambda: M(a=1)).errors()[0]["ctx"]["error"])
@validate_call
def fn(a: int, /, b: Annotated[int, Field(gt=1)] = 5, *args: int, c: str = "c", **kw: float): return a, b, args, c, kw
fn("1", "2", "3", 4, c="q", z="1.5") ; fn(1, 1) ; fn(1, 2, "x") ; fn(1, z="x") ; fn(a=1) ; fn() ; fn(1, b=3) ; fn(1, 2, b=3) ; fn.__name__ ; fn.__wrapped__("a")
@validate_call(validate_return=True)
def fn(a) -> int: return a
fn("1") ; fn("x") ; fn(a=5)
@validate_call(config=ConfigDict(strict=True))
def fn(a: int): return a
fn("1") ; fn(1)
class M(BaseModel):
    @validate_call
    def m(self, a: int): return a
    x: int = 1
M().m("4")
class M(BaseModel):
    a: Literal["x", "y"] = "x"
    b: Literal[1, "1", None, True] = 1
    c: Optional[Color] = None
    d: Union[Color, int] = 1
M(a="z") ; M(b="1") ; M(b=None) ; M(b=True) ; M(b=1.0) ; M(b="2") ; M(c="red") ; M(c="q") ; M(d="red") ; M(d="5") ; M(d="q") ; M(c="red").model_dump_json() ; M.model_json_schema()
class M(BaseModel):
    a: int = 1
    b: Annotated[int, Field(deprecated="old")] = 2
    c: Annotated[int, Field(description="see", json_schema_extra={"k": [1]}), Field(gt=0)] = 3
    d: list[Annotated[int, Field(gt=0, description="item")]] = []
M() ; M.model_json_schema() ; M(d=[0]) ; M.model_fields["c"].description ; M.model_fields["c"].metadata ; M.model_fields["d"].metadata ; M().b
class M(BaseModel):
    """Doc of M."""
    a: int = Field(..., description="the a")
    b: int = Field(description="the b", default=3)
M() ; M.model_json_schema() ; M.model_fields["a"].is_required() ; M.model_fields["b"].get_default() ; M.__doc__ ; repr(M.model_fields["b"])
class M(BaseModel):
    model_config = ConfigDict(use_attribute_docstrings=True)
    a: int = 1
    """doc of a"""
M.model_fields["a"].description
class M(BaseModel):
    a: collections.deque[int] = collections.deque(maxlen=2)
    b: collections.OrderedDict[str, int] = {}
    d: frozenset[Color] = frozenset()
    e: Sequence[Point] = ()
M(a=[1, 2, 3]).a ; M(b={"a": "1"}).b ; M(d=["red"]) ; M(d=["red"]).model_dump_json() ; M(e=({"x": 1},)).e ; M(e=[{"x": 1}]).model_dump()
class M(BaseModel):
    model_config = ConfigDict(frozen=True, arbitrary_types_allowed=True)
    a: tuple[int, ...] = ()
    b: Any = None
    _c: int = 0
M(a=[1]) == M(a=(1,)) ; hash(M(a=[1])) == hash(M(a=(1,))) ; setattr(M(), "_c", 5) ; hash(M(b=[])) ; M(a=[1]) in {M(a=[1])} ; M().model_copy(update={"a": [1]}).a
class M(BaseModel):
    _a: int
    _b: dict = {}
    __c: int = 1
    def seta(self): self._a = 1; return self
M()._a ; M().seta()._a ; M()._b is M()._b ; M() == M().seta() ; M().seta().model_copy()._a ; M().seta().__pydantic_private__ ; M()._M__c
class M(BaseModel):
    model_config = ConfigDict(extra="allow", validate_assignment=True)
    __pydantic_extra__: dict[str, int]
    a: int = 1
M(z="1") ; M(z="x") ; M(z=1).__pydantic_extra__
class M(BaseModel):
    model_config = ConfigDict(extra="allow", validate_assignment=True)
    a: int = 1
(lambda m: (setattr(m, "zz", 5), m, m.model_extra, m.model_dump(), m.model_fields_set)[1:])(M(q=1)) ; (lambda m: (delattr(m, "q"), m)[1])(M(q=1)) ; M(q=1).nope ; M(q=1).model_copy(update={"q": 2, "r": 3}) ; M(q=Point(x=1)).model_dump() ; M(q=1).model_dump(exclude={"q"}) ; repr(M(q=1))
class M(BaseModel):
    model_config = ConfigDict(validate_assignment=True)
    a: int = 1
    b: int = 2
    @model_validator(mode="after")
    def f(self):
        if self.a > self.b: raise ValueError("order")
        return self
    @field_validator("a")
    @classmethod
    def g(cls, v): return v + 0
(lambda m: (setattr(m, "a", "2"), m)[1])(M()) ; setattr(M(), "a", 5) ; setattr(M(), "zz", 5) ; M(a=3)
class R(RootModel[dict[str, int]]):
    def __getitem__(self, k): return self.root[k]
R({"a": "1"})["a"] ; R({"a": "x"}) ; R(root={"a": 1}) ; R({}) ; R.model_validate({"root": 1}) ; TypeAdapter(list[R]).validate_python([{"a": 1}]) ; R({"a": 1}).model_dump_json() ; R({"a": 1}) == RootModel[dict[str, int]]({"a": 1}) ; R() ; R(1, 2)
class R(RootModel):
    root: int = 5
R() ; R().model_dump() ; R("7") ; R.model_json_schema()
class M(BaseModel):
    r: R = R(1)
    s: RootModel[list[Point]] = RootModel[list[Point]]([])
M(r=3) ; M(r=3).model_dump() ; M(s=[{"x": 1}]).model_dump_json() ; M(s=[{}]) ; M(r=R(2)).model_dump(exclude_unset=True)
class M(BaseModel):
    a: int = Field(1, init=False)
    b: int = Field(2, kw_only=True)
M(a=2)
class M(BaseModel):
    a: float = 1
    b: complex | None = None
class M(BaseModel):
    a: float = 1
    b: Optional[float] = Field(None, ge=0, allow_inf_nan=False)
M(a=1).a ; M(a=float("nan")).model_dump_json() ; M(a="inf").a ; M(b=float("inf")) ; M(b=-1) ; M(a=1).model_dump_json() ; M().model_dump_json() ; M(a=1e22).model_dump_json() ; M(a=0.1).model_dump()
M = create_model("M", __base__=Point, z=(int, Field(gt=1)), w=(str | None, None))
M(x=1, z=2) ; M(x=1, z=1) ; M.__mro__[1].__name__ ; M.__module__
M = create_model("M", __config__=ConfigDict(extra="forbid"), __doc__="dd", __validators__={"v": field_validator("a")(lambda cls, v: v + 1)}, a=(int, 1))
M(a=1) ; M(b=1) ; M.__doc__
M = create_model("M", a=int, b=Annotated[int, 5])
M(a="1") ; M(a=1, b=2)
class M(BaseModel):
    @field_validator("a", mode="wrong")
    @classmethod
    def f(cls, v): return v
class M(BaseModel):
    json: int = 1
    b: int = Field(1, gt="a")
class M(BaseModel):
    a: int = Field(gt=1, lt=0)
class M(BaseModel):
    b: str = Field("x", max_length=-1)
class M(BaseModel):
    b: list[int] = Field("x", max_length=-1)
class M(BaseModel):
    a: float = Field(gt=1, le=1)
class M(BaseModel):
    a: float = Field(ge=1.5, le=1.5, multiple_of=0.5)
    b: float = Field(3, gt=1e20)
    c: float = Field(3, lt=1e-7)
M(a=1) ; M(a=1.5, b=1) ; M(a=1.5, c=1)
class M(BaseModel):
    a: D.date = Field(D.date(2024, 1, 1), gt=D.date(2024, 1, 1), lt=D.date(2025, 1, 1))
    b: D.timedelta = Field(D.timedelta(1), ge=D.timedelta(1))
M(a="2024-01-01") ; M(b="PT1S") ; M(a="2024-01-02").a
class M(int, BaseModel): pass
class M(BaseModel):
    _p = Field(1)
class M(BaseModel):
    a: int = PrivateAttr(1)
class M(BaseModel):
    model_config = {"nope": 1}
    a: int = 1
M(a="2")
N0 = 1
BaseModel() ; BaseModel.model_validate({}) ; isinstance(BaseModel, type) ; type(BaseModel).__name__ ; BaseModel().model_dump()
class M(BaseModel):
    a: int
    b: str = "z"
M(a="1") ; M(a=1) == M(a=1) ; M(a=1) == M(a=2) ; M(a=1).model_dump() ; M(a=1).model_dump_json() ; M(a=1).model_dump_json(indent=2) ; repr(M(a=1)) ; str(M(a=1)) ; M() ; M(a="x", b=1)
M(a=1).model_fields_set ; M(a=1).model_dump(exclude_unset=True) ; M(a=1, b="z").model_dump(exclude_defaults=True) ; M(a=1).model_dump(include={"a"}) ; M(a=1).model_dump(exclude={"a"}) ; M(a=1, c=3)
M.model_validate({"a": 1, "c": 3}).model_extra ; M.model_validate(M(a=1)) ; M.model_validate([1]) ; M.model_validate(Plain()) ; M.model_validate_json('{"a": 1, "b": "é"}') ; M.model_validate_json('{"a": 1')
M.model_validate_json(b'{"a": 1}') ; M.model_construct(a="no") ; M.model_construct().model_fields_set ; M(a=1).model_copy(update={"a": "u"}) ; M(a=1).model_copy(update={"q": 2}).model_dump() ; list(M(a=1)) ; dict(M(a=1))
hash(M(a=1)) ; M(1) ; list(M.model_fields) ; M.model_fields["a"].is_required() ; M.model_fields["b"].default ; M.model_fields["a"].annotation ; M.model_json_schema() ; M.__name__ ; M(a=1).__dict__
setattr(M(a=1), "a", "zz") ; setattr(M(a=1), "nope", 1) ; delattr(M(a=1), "a") ; M(a=1).nope ; M.model_validate({"a": 1}, strict=True) ; M.model_validate({"a": "1"}, strict=True) ; M.model_validate({1: 2, "a": 1})
str(M(a=1, b="é")) ; M(a=1) != 1 ; M.model_validate(M.model_construct(a="no")) ; M(**{"a": 1, "b": MyStr("s")}) ; M(a=MyInt(3)) ; M(a=1).model_dump(mode="json") ; M(a=1).model_dump(mode="other") ; M.__signature__
class M(BaseModel):
    model_config = ConfigDict(extra="allow")
    a: int
M(a=1, z=2) ; M(a=1, z=2).model_extra ; M(a=1, z=2).z ; M(a=1, z=2).model_dump() ; M(a=1, z=2) == M(a=1) ; M(a=1, z=2).model_fields_set ; M(a=1, z=2).model_dump_json()
class M(BaseModel):
    model_config = ConfigDict(extra="forbid")
    a: int
M(a=1, z=2) ; M(z=1) ; M.model_json_schema()
class M(BaseModel):
    model_config = ConfigDict(frozen=True)
    a: int = 1
    b: list = []
M().b.append(1) ; M().b ; setattr(M(), "a", 2) ; delattr(M(), "a") ; hash(M()) ; M().model_copy(update={"a": 5})
class M(BaseModel):
    model_config = ConfigDict(frozen=True)
    a: int = 1
    b: str = "q"
hash(M()) == hash(M()) ; len({M(), M(), M(a=2)}) ; {M(): 1}[M()]
class M(BaseModel):
    model_config = ConfigDict(strict=True)
    a: int
    b: tuple[int, ...] = ()
    c: float = 0
    d: bytes = b""
    e: Color = Color.RED
M(a="1") ; M(a=1, b=[1]) ; M(a=1, c=1) ; M.model_validate_json('{"a": 1, "b": [1], "d": "x", "e": "blue"}') ; M(a=True) ; M(a=1, d="x") ; M.model_validate({"a": "1"}, strict=False) ; M(a=1, e="blue") ; M(a=1).c
class M(BaseModel):
    model_config = ConfigDict(validate_assignment=True)
    a: int = 1
    b: str = "x"
setattr(M(), "a", "x") ; (lambda m: (setattr(m, "a", "5"), m)[1])(M()) ; (lambda m: (setattr(m, "a", "5"), m.model_fields_set)[1])(M())
class M(BaseModel):
    model_config = ConfigDict(validate_default=True)
    a: int = "x"
M()
class M(BaseModel):
    model_config = ConfigDict(str_strip_whitespace=True, str_to_lower=True, str_max_length=4, str_min_length=1)
    a: str
M(a="  AB ") ; M(a="abcdef") ; M(a="   ")
class M(BaseModel):
    model_config = ConfigDict(use_enum_values=True)
    a: Color = Color.RED
    b: Color
M(b="blue") ; M(b=Color.BLUE).b ; M(b="blue").a ; M(b="green") ; M(b="blue").model_dump()
class M(BaseModel):
    model_config = ConfigDict(from_attributes=True)
    x: int
M.model_validate(Plain()) ; M.model_validate(Point(x=4)) ; M.model_validate(5)
class M(BaseModel):
    model_config = ConfigDict(coerce_numbers_to_str=True)
    a: str
M(a=1) ; M(a=1.5) ; M(a=True) ; M(a=Dec("1.50"))
class M(BaseModel):
    model_config = ConfigDict(arbitrary_types_allowed=True)
    a: Plain
M(a=Plain()) ; M(a=1)
class M(BaseModel):
    a: Plain
class M(BaseModel):
    model_config = ConfigDict(populate_by_name=True)
    a: int = Field(alias="A")
M(a=1) ; M(A=1) ; M(A=1).model_dump() ; M(A=1).model_dump(by_alias=True) ; M(b=1) ; M(a="q") ; repr(M(A=1)) ; M.model_json_schema()
class M(BaseModel):
    a: int = Field(alias="A")
    b: int = Field(2, validation_alias="B", serialization_alias="bb")
M(a=1) ; M(A=1, B=3) ; M(A=1, B=3).model_dump(by_alias=True) ; M(A=1, b=3) ; M(A="x", B="y") ; M(A=1).model_dump_json(by_alias=True)
M.model_json_schema() ; M.model_json_schema(mode="serialization") ; M.model_json_schema(by_alias=False)
class M(BaseModel):
    a: int = Field(validation_alias=AliasChoices("x", AliasPath("y", 0)))
M(x=1) ; M(y=[7]) ; M(z=1)
class M(BaseModel):
    model_config = ConfigDict(alias_generator=alias_generators.to_camel)
    some_name: int
    other: str = "q"
M(someName=1) ; M(some_name=1) ; M(someName=1).model_dump(by_alias=True) ; M(someName=1).model_dump_json()
class M(BaseModel):
    a: int = Field(gt=0, le=10)
    b: str = Field("ab", min_length=2, max_length=3, pattern="^a")
    c: list[int] = Field([], max_length=2)
    d: float = Field(1, multiple_of=.5)
    e: Dec = Field(Dec(1), max_digits=3, decimal_places=1)
M(a=0) ; M(a=11) ; M(a=5, b="a") ; M(a=5, b="abcd") ; M(a=5, b="xx") ; M(a=5, c=[1, 2, 3]) ; M(a=5, d=.7) ; M(a=5, e="1.23") ; M(a=5, e="1234") ; M(a=5, e="12.3") ; M(a=-1, b="", c=["x", 1, 2]) ; M.model_json_schema()
class M(BaseModel):
    a: list[int] = Field(default_factory=list)
    b: dict[str, Point] = {}
    c: Point | None = None
    d: tuple[int, str] = (1, "a")
M().a is M().a ; M(b={"k": {"x": "1"}}) ; M(b={"k": {"x": "q"}}) ; M(c={"y": 1}) ; M(c={"x": 1}).model_dump() ; M(b={"k": Point(x=1)}).model_dump_json() ; M(d=(1,)) ; M(d=(1, "a", 2)) ; M.model_json_schema()
M(b={"k": {"x": 1}}).model_dump(include={"b": {"k": {"x"}}}) ; M(b={"k": {"x": 1}}).model_dump(exclude={"b": {"k": {"x"}}, "a": True}) ; M(a=[1, 2, 3]).model_dump(include={"a": {0, 2}}) ; M(c={"x": 1}).model_dump(exclude_unset=True)
class M(BaseModel):
    a: int = Field(exclude=True)
    b: int = Field(2, repr=False)
    c: int = Field(3, frozen=True)
    d: int = Field(4, description="dd", title="TT", examples=[1], json_schema_extra={"q": 1}, deprecated=True)
M(a=1).model_dump() ; repr(M(a=1)) ; setattr(M(a=1), "c", 5) ; M.model_json_schema() ; M.model_fields["d"].description ; M.model_fields["d"].title
class M(BaseModel):
    a: Annotated[int, Field(gt=1), Field(lt=5)]
    b: Annotated[str, StringConstraints(strip_whitespace=True, to_upper=True)] = "x"
    c: Annotated[list[Annotated[int, Field(ge=0)]], at.Len(1, 2)] = [1]
M(a=1) ; M(a=5) ; M(a=3, b=" q ") ; M(a=3, c=[]) ; M(a=3, c=[-1]) ; M(a=3, c=[1, 2, 3])
class M(BaseModel):
    a: Annotated[int, at.Predicate(lambda v: v % 2 == 0)] = 2
    b: Annotated[int, at.Interval(gt=1, le=3)] = 2
    c: Annotated[int, at.MultipleOf(3)] = 3
    d: Annotated[str, at.MinLen(1)] = "a"
M(a=3) ; M(b=1) ; M(b=4) ; M(c=4) ; M(d="")
class M(BaseModel):
    a: Annotated[int, BeforeValidator(lambda v: v + 1 if isinstance(v, int) else v), AfterValidator(lambda v: v * 2)]
    b: Annotated[int, PlainValidator(lambda v: [v])] = 0
    c: Annotated[int, WrapValidator(lambda v, h: h(v) + 100)] = 0
M(a=1) ; M(a="1") ; M(a=1, b="q") ; M(a=1, c="5") ; M(a=1, c="x") ; M(a=1).c
class M(BaseModel):
    a: Annotated[int, PlainSerializer(lambda v: f"<{v}>")] = 1
    b: Annotated[int, WrapSerializer(lambda v, h: [h(v)])] = 2
    c: Annotated[int, PlainSerializer(lambda v: v + 1, when_used="json")] = 3
    d: Annotated[int | None, PlainSerializer(str, when_used="unless-none")] = None
M().model_dump() ; M().model_dump(mode="json") ; M().model_dump_json() ; M(d=1).model_dump()
class M(BaseModel):
    a: SkipValidation[int] = 1
    b: InstanceOf[Plain] = None
M(a="x").a ; M(b=1) ; M(b=Plain())
class M(BaseModel):
    c: Json = "1"
    d: Json[list[int]] = "[1]"
M(c="{") ; M(c="[1]").c ; M(d='["x"]') ; M().c
class M(BaseModel):
    e: SecretStr = SecretStr("s")
M(e="q").e ; M(e="q").e.get_secret_value() ; M(e="q").model_dump_json() ; M(e="q").model_dump() ; str(M(e="q").e)
class M(BaseModel):
    a: int
    b: int = 0
    @field_validator("a")
    @classmethod
    def f(cls, v): return v + 1
    @field_validator("b", mode="before")
    @classmethod
    def g(cls, v, i): return (i.field_name, len(i.data))[1] + v
M(a=1) ; M(a=1, b=5) ; M(a="x", b=5) ; M(a=1, b="x") ; M.f(3)
class M(BaseModel):
    a: int = 5
    @field_validator("*")
    @classmethod
    def f(cls, v): return 1 // (v - 5)
M() ; M(a=5) ; M(a=6)
class M(BaseModel):
    a: int = 0
    b: int = 0
    c: int = 0
    @field_validator("a", "b")
    @classmethod
    def f(cls, v):
        if v == 1: raise ValueError("no", v)
        assert v != 2, "small"
        if v == 3: raise PydanticCustomError("my_type", "value {v} is bad", {"v": v})
        if v == 4: raise PydanticKnownError("greater_than", {"gt": 7})
        if v == 5: raise TypeError("t")
        assert v != 6
        return v
M(a=1) ; M(a=2) ; M(a=3) ; M(a=4) ; M(a=5) ; M(a=6) ; M(a=1, b=3, c="x")
class M(BaseModel):
    a: int
    @field_validator("nope")
    @classmethod
    def f(cls, v): return v
class M(BaseModel):
    a: int
    @model_validator(mode="before")
    @classmethod
    def f(cls, d): return {"a": d["b"]} if "b" in d else d
M(b=3) ; M(a=4) ; M(b="x")
class M(BaseModel):
    a: int
    @model_validator(mode="after")
    def f(self):
        if self.a > 3: raise ValueError("big")
        return self
M(a=1) ; M(a=4) ; M(a="x")
class M(BaseModel):
    a: int
    @model_validator(mode="wrap")
    @classmethod
    def f(cls, v, h): return h({"a": 9} if v == 9 else v)
M.model_validate(9) ; M.model_validate({"a": 1}) ; M(a="x")
class M(BaseModel):
    a: int = 1
    b: D.date = D.date(2024, 1, 2)
    @field_serializer("a")
    def s(self, v): return v * 10
    @field_serializer("b", when_used="json")
    def t(self, v, i): return i.mode
M().model_dump() ; M().model_dump(mode="json") ; M().model_dump_json()
class M(BaseModel):
    a: int = 1
    @field_serializer("a", mode="wrap")
    def s(self, v, h, i): return [h(v), i.field_name]
M().model_dump() ; M().model_dump_json()
class M(BaseModel):
    a: int = 1
    @model_serializer
    def s(self): return {"q": self.a}
M().model_dump() ; M().model_dump_json() ; TypeAdapter(list[M]).dump_python([M()])
class M(BaseModel):
    a: int = 1
    @model_serializer(mode="wrap")
    def s(self, h): return {**h(self), "z": 1}
M().model_dump() ; M().model_dump(exclude={"a"}) ; M().model_dump_json()
class M(BaseModel):
    a: int = 2
    @computed_field
    @property
    def b(self) -> int: return self.a * 2
M().model_dump() ; M().b ; repr(M()) ; M().model_dump_json() ; M().model_dump(exclude={"b"}) ; list(M.model_computed_fields) ; M.model_json_schema(mode="serialization") ; M.model_json_schema()
class M(BaseModel):
    a: int = 2
    _p: int = PrivateAttr(5)
    _q: list = PrivateAttr(default_factory=list)
    _r = 3
M()._p ; M()._q ; M()._r ; repr(M()) ; M().model_dump() ; M(_p=1)._p ; (lambda m: (setattr(m, "_p", "x"), m._p)[1])(M()) ; M() == (lambda m: (setattr(m, "_p", 7), m)[1])(M()) ; M()._zz ; list(M.__private_attributes__)
class M(BaseModel):
    a: int = 1
    def model_post_init(self, ctx): self.a += 10
M().a ; M(a=2).model_dump() ; M.model_validate({}, context=5).a
class M(BaseModel):
    a: ClassVar[int] = 5
    b: Final[int] = 6
    c: "int" = 7
M() ; M.a ; list(M.model_fields) ; M(c="8").c
class M(BaseModel):
    a: int
    s: "M | None" = None
    l: "list[M]" = []
M(a=1, s={"a": 2}) ; M(a=1, l=[{"a": 2, "l": [{"a": "x"}]}]) ; M(a=1, l=[{"a": 2}]).model_dump() ; M.model_json_schema()
class A(BaseModel):
    a: int = 1
class M(A):
    b: int = 2
    a: str = "x"
M() ; M(a=1) ; list(M.model_fields) ; isinstance(M(), A) ; TypeAdapter(A).validate_python(M()) ; TypeAdapter(A).dump_python(M()) ; TypeAdapter(A).dump_python(M(), serialize_as_any=True) ; M() == A()
class M(BaseModel):
    a = 1
class M(BaseModel):
    a: undefined_name
M(a=1) ; M.model_rebuild()
class M(BaseModel):
    model_x: int = 1
    copy_: int = 2
M()
class M(BaseModel):
    a: int = Field(default=1, default_factory=int)
class M(BaseModel, extra="forbid"):
    a: int = 1
M(b=1)
class M(BaseModel, extra="wrong"):
    a: int = 1
class M(BaseModel):
    a: int = 1
    b: int = Field(default_factory=lambda d: d["a"] + 1)
M() ; M(a=5).b ; M(a="x")
T = TypeVar("T")
class G(BaseModel, Generic[T]):
    a: list[T] = []
    b: T | None = None
G[int](a=["1"]) ; G[int](a=["x"]) ; G(a=["x"]) ; G[int].__name__ ; G[int] is G[int] ; repr(G[str](b="q")) ; isinstance(G[int](), G) ; G[int].model_json_schema() ; G[Point](b={"x": 1}).model_dump()
class R(RootModel[list[int]]):
    pass
R([1, "2"]) ; R(["x"]) ; R([1]).root ; R([1]).model_dump() ; R([1]).model_dump_json() ; R.model_validate_json("[1]") ; R([1]) == R([1]) ; R.model_json_schema() ; repr(R(root=[3]))
class Cat(BaseModel):
    kind: Literal["cat"]
    n: int = 1
class Dog(BaseModel):
    kind: Literal["dog", "hound"]
    w: float = 1
class M(BaseModel):
    p: Union[Cat, Dog] = Field(discriminator="kind")
M(p={"kind": "cat"}) ; M(p={"kind": "hound"}) ; M(p={"kind": "x"}) ; M(p={}) ; M(p={"kind": "dog", "w": "x"}) ; M(p=Cat(kind="cat")) ; M(p=5) ; M.model_json_schema()
class M(BaseModel):
    p: Union[Cat, Dog]
M(p={"kind": "cat"}) ; M(p={"kind": "x"}) ; M(p={"kind": "dog", "w": "3"}) ; M.model_json_schema()
class M(BaseModel):
    p: Annotated[Union[Annotated[int, Tag("i")], Annotated[str, Tag("s")]], Discriminator(lambda v: "i" if isinstance(v, int) else "s")]
M(p=1) ; M(p="q") ; M(p=[1])
class M(BaseModel):
    a: Union[int, str] = Field(union_mode="left_to_right")
    b: Union[float, int, str, None] = None
    c: Union[Point, dict[str, int]] = {}
M(a="1") ; M(a="x") ; M(a=1, b=1) ; M(a=1, b="1") ; M(a=1, b=True) ; M(a=1, b=[1]) ; M(a=1, c={"x": 1}) ; M(a=1, c={"z": 1}) ; M(a=1, c={"x": "1", "q": 1})
@dataclasses.dataclass
class W:
    a: int
    b: list[Point] = dataclasses.field(default_factory=list)
TypeAdapter(W).validate_python({"a": "1", "b": [{"x": 1}]}) ; TypeAdapter(W).validate_python(W(a="q")) ; TypeAdapter(W).dump_python(W(1, [Point(x=1)])) ; TypeAdapter(W).validate_python({"b": 1}) ; TypeAdapter(W).json_schema()
@pydantic.dataclasses.dataclass
class W:
    a: int
    b: str = "z"
W("1") ; W("x") ; W(1, 2) ; W() ; W(a=1) == W(1) ; repr(W(1)) ; W(1, c=5) ; TypeAdapter(W).dump_json(W(1))
@validate_call
def fn(a: int, *, b: str = "q"): return a, b
fn("1") ; fn("x") ; fn(1, b=2) ; fn() ; fn(1, 2) ; fn(1, c=3)
M = create_model("M", a=(int, ...), b=(str, "d"))
M(a=1) ; M() ; M.__name__ ; list(M.model_fields)
class M(BaseModel):
    a: Any = None
M(a=Plain()).model_dump() ; M(a=Plain()).model_dump_json() ; M(a={1}).model_dump_json() ; M(a=b"q").model_dump_json() ; M(a=b"\xff").model_dump_json() ; M(a=D.datetime(2024, 1, 2, 3, 4, 5, 60)).model_dump_json()
M(a=D.timedelta(1, 2, 3)).model_dump_json() ; M(a=Dec("1.10")).model_dump_json() ; M(a=Color.RED).model_dump(mode="json") ; M(a={1: 2, None: 3, 1.5: 4, False: 5}).model_dump_json() ; M(a=float("nan")).model_dump_json()
M(a=float("inf")).model_dump(mode="json") ; M(a=1e100).model_dump_json() ; M(a=1.0).model_dump_json() ; M(a=2**70).model_dump_json() ; M(a="é\u2028\x01\"/\x7f").model_dump_json() ; M(a=(1, [2], {"k": Point(x=1)})).model_dump()
M(a=(1, [2])).model_dump(mode="json") ; M(a=uuid.UUID(int=1)).model_dump(mode="json") ; M(a=re.compile("a")).model_dump(mode="json") ; M(a=1e-7).model_dump_json() ; M(a=1e16).model_dump_json() ; M(a=123456789.123).model_dump_json()
M(a=D.timedelta(0)).model_dump_json() ; M(a=D.time(1, 2)).model_dump_json() ; M(a=D.datetime(2024, 1, 2, tzinfo=D.timezone.utc)).model_dump_json() ; M(a=D.timedelta(-1, 5)).model_dump_json() ; M(a=DC(1)).model_dump()
M(a=[DC(1), NT(1)]).model_dump_json() ; M(a=MyInt(4)).model_dump() ; M(a=MyStr("q")).model_dump(mode="json") ; M(a=Num.ONE).model_dump_json() ; M(a=range(3)).model_dump_json() ; M(a=ValueError("x")).model_dump_json() ; M(a={(1, 2): 3}).model_dump_json()
class M(BaseModel):
    a: bytes = b"a"
    b: D.datetime = D.datetime(2024, 1, 2)
    c: set[int] = {1}
    d: tuple[Color, ...] = (Color.RED,)
    e: dict[int, str] = {1: "a"}
    f: Dec = Dec("1.0")
M().model_dump() ; M().model_dump(mode="json") ; M().model_dump_json() ; M.model_json_schema() ; M.model_validate_json(M().model_dump_json()) == M()
class M(BaseModel):
    model_config = ConfigDict(ser_json_bytes="base64", ser_json_timedelta="float", ser_json_inf_nan="constants")
    a: bytes = b"a\xff"
    b: D.timedelta = D.timedelta(1)
    c: float = float("inf")
M().model_dump_json() ; M().model_dump(mode="json")
class M(BaseModel):
    model_config = ConfigDict(val_json_bytes="hex")
    a: bytes = b""
M.model_validate_json('{"a": "6162"}').a
class M(BaseModel):
    model_config = ConfigDict(json_encoders={int: str})
    a: int = 1
M().model_dump_json()
class M(BaseModel):
    model_config = ConfigDict(revalidate_instances="always")
    a: int = 1
M.model_validate(M.model_construct(a="no"))
class M(BaseModel):
    model_config = ConfigDict(title="Other", json_schema_extra={"q": 1}, allow_inf_nan=False)
    a: float = 1
M(a="x") ; M(a=float("inf")) ; M.model_json_schema()
class M(BaseModel):
    model_config = ConfigDict(loc_by_alias=False, serialize_by_alias=True, validate_by_name=True)
    a: int = Field(1, alias="A")
M(a="x") ; M(A="x") ; M().model_dump()
class M(BaseModel):
    model_config = ConfigDict(hide_input_in_errors=True, regex_engine="python-re", protected_namespaces=())
    a: str = Field("ab", pattern=r"^(?=a)ab$")
M(a="q") ; M()
class M(BaseModel):
    a: int = 1
    b: str = "x"
M.model_construct(a="no").model_dump() ; M.model_construct(a="no").model_dump_json() ; M().model_dump(warnings="error") ; M.model_construct(a="no").model_dump(warnings="error") ; M().model_dump(round_trip=True) ; M(a=None)
M().model_dump(exclude_none=True) ; M().copy(update={"a": 3}) ; M().dict() ; M().json() ; M.parse_obj({"a": 1}) ; M.schema() ; M().model_dump(context=1) ; M().model_dump(include=set()) ; M().model_dump(nope=1) ; M().model_dump_json(ensure_ascii=True)
class M(BaseModel):
    a: int | None = None
    b: Optional[str] = "x"
M().model_dump(exclude_none=True) ; M().model_dump_json(exclude_none=True) ; M.model_json_schema()
Point.model_validate({}) ; TypeAdapter(list[Point]).validate_python([{"x": 1}, {"y": 2}]) ; TypeAdapter(int).json_schema() ; TypeAdapter(list[int]).dump_json([1]) ; TypeAdapter(D.date).dump_python(D.date(2024, 1, 2), mode="json")
TypeAdapter(Annotated[int, Field(gt=3)]).validate_python(1) ; TypeAdapter(int).validate_strings("5") ; TypeAdapter(bool).validate_strings("true") ; TypeAdapter(D.date).validate_strings("2024-01-02", strict=True) ; TypeAdapter(list[int]).validate_strings(["1"])
Field(1).default ; Field().is_required() ; repr(Field(gt=1, description="d")) ; TypeAdapter(Annotated[int, Field(nope=2)]) ; TypeAdapter(Annotated[Plain, Field(gt=2)]) ; TypeAdapter(Annotated[int, Field(min_length=2)]) ; TypeAdapter(Annotated[int, Field(pattern="a")]).validate_python(3)
TypeAdapter(HttpUrl).validate_python("http://a.b/c") ; TypeAdapter(AnyUrl).validate_python("x") ; TypeAdapter(IPvAnyAddress).validate_python("1.2.3.4") ; TypeAdapter(FilePath).validate_python("/nope")
TypeAdapter(PastDate).validate_python("2999-01-01") ; TypeAdapter(ByteSize).validate_python("1KB") ; TypeAdapter(Base64Bytes).validate_python("YQ==") ; TypeAdapter(AwareDatetime).validate_python("2024-01-01T00:00") ; TypeAdapter(ImportString).validate_python("math.pi")
TypeAdapter(conlist(int, min_length=1)).validate_python([]) ; TypeAdapter(condecimal(gt=1)).validate_python(1) ; TypeAdapter(UUID4).validate_python(uuid.UUID(int=1)) ; TypeAdapter(FiniteFloat).validate_python(float("inf")) ; TypeAdapter(conset(int, max_length=1)).validate_python({1, 2})
TypeAdapter(typing.Pattern).validate_python("a(") ; TypeAdapter(typing.Pattern).validate_python("a").pattern ; TypeAdapter(range).validate_python(range(1)) ; TypeAdapter(complex).validate_python("1+2j") ; TypeAdapter(collections.Counter[str]).validate_python({"a": 1})
alias_generators.to_camel("some_long_name") ; alias_generators.to_pascal("some_long_name") ; alias_generators.to_snake("SomeLongName") ; alias_generators.to_camel("a_1b") ; alias_generators.to_camel("_x_y") ; alias_generators.to_snake("HTTPServer2x")
at.Gt(1) ; at.Interval(gt=1) ; at.Len(1) ; at.Gt(1) == at.Gt(1) ; at.MinLen(2).min_length ; list(at.Len(1, 2)) ; at.Predicate(len) ; at.MultipleOf(2).multiple_of ; at.Unit("m") ; at.Ge(1) == at.Gt(1)
SchemaValidator = __import__("pydantic_core").SchemaValidator
SchemaValidator(core_schema.int_schema(gt=1)).validate_python("5") ; SchemaValidator(core_schema.int_schema(gt=1)).validate_python("1") ; SchemaValidator(core_schema.chain_schema([core_schema.str_schema(), core_schema.int_schema()])).validate_python("5")
SchemaValidator(core_schema.no_info_plain_validator_function(lambda v: v * 2)).validate_python(4) ; SchemaValidator(core_schema.is_instance_schema(int)).validate_python("a") ; SchemaValidator({"type": "nope"}) ; SchemaValidator(core_schema.list_schema(core_schema.int_schema())).validate_json("[1, 2]")
SchemaValidator(core_schema.typed_dict_schema({"a": core_schema.typed_dict_field(core_schema.int_schema())})).validate_python({"a": "1"}) ; SchemaValidator(core_schema.lax_or_strict_schema(core_schema.str_schema(), core_schema.int_schema())).validate_python("5")
SchemaValidator(core_schema.json_or_python_schema(core_schema.str_schema(), core_schema.int_schema())).validate_python("5") ; SchemaValidator(core_schema.with_default_schema(core_schema.int_schema(), default=5)).get_default_value()
'''
names, block, refused = globals(), [], None


def define():
    global refused
    code = "\n".join(block)
    block.clear()
    what = result(lambda: exec(code, names))
    refused = what if what != "None" else None  # what follows would test the class before
    print("#", code.replace("\n", " | ")[:200], "=>", what)


for line in CASES.strip().split("\n"):
    if line.startswith("    ") or block and block[-1].startswith("@"):
        block.append(line)
        continue
    if block:
        define()
    if re.match(r"class |def |@|\w+ = ", line):
        block.append(line)
        continue
    for case in line.split(" ; "):
        print(case.strip(), "=>", refused or result(lambda: eval(case.strip(), names)))
if block:
    define()
