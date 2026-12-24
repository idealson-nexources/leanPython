import warnings, pandas as pd
warnings.simplefilter("always")
def n(f):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always"); f(); return [x.category.__name__ for x in w]
class M: pass
m=M(); m.df=pd.DataFrame({"a":[1,2]}); l=[pd.DataFrame({"a":[1,2]})]; d={"k":pd.DataFrame({"a":[1,2]})}
g=pd.DataFrame({"a":[1,2]})
def attr(): m.df["b"]=1
def item(): l[0]["b"]=1
def dic(): d["k"]["b"]=1
def glob(): g["b"]=1
def local():
    x=pd.DataFrame({"a":[1,2]}); x["b"]=1
def chained(): g[["a"]]["a"]=1
def loc(): m.df.loc[0,"a"]=5
def inplace(): m.df["a"].fillna(0, inplace=True)
def attr_inplace(): m.df.fillna(0, inplace=True)
def attr_update(): m.df.update(g)
def ser():
    m.s=pd.Series([1,2]); m.s[0]=3
def ser_i():
    m.s=pd.Series([1,2]); m.s.iloc[0]=3
def ser_c():
    m.s=pd.Series([1.0,2]); m.s.replace(1.0,2.0,inplace=True)
for f in (attr,item,dic,glob,local,chained,loc,inplace,attr_inplace,attr_update,ser,ser_i,ser_c): print(f.__name__, n(f))
