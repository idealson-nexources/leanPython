// report DIR TYPES: what the blocks written by dump.c are, in megabytes (10^6).
//
// A block says only its shape: the tag of its constructor, the number of its fields, its size. Types spread from the blocks that can be recognized
// (functions, classes, instances, dicts, codes) along TYPES, the table of the structures of Lean; `from` remembers who led to a block.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint64_t u64;

// ---- types
struct Type { char kind = 'L'; int of = -1; map<int, vector<int>> ctors; string name; };  // L leaf, A array, R cell, T thunk, C constructors
static vector<Type> types;
static map<string, int> type_ids;
static int type(const string &name) {
  auto it = type_ids.find(name);
  if (it != type_ids.end()) return it->second;
  int id = types.size(); type_ids[name] = id; types.emplace_back(); types[id].name = name;
  size_t a = name.find('<');
  if (a == string::npos) return id;
  vector<string> args; string cur; int depth = 0;
  for (char c : name.substr(a + 1, name.size() - a - 2)) {
    if (c == ',' && !depth) { args.push_back(cur); cur.clear(); continue; }
    depth += (c == '<') - (c == '>'); cur += c;
  }
  args.push_back(cur); vector<int> ids; for (auto &x : args) ids.push_back(type(x));
  string k = name.substr(0, a); Type &t = types[id];
  if (k == "Opt") t.kind = 'C', t.ctors[1] = ids;
  else if (k == "Pair") t.kind = 'C', t.ctors[0] = ids;
  else t.kind = k == "Arr" ? 'A' : k == "Ref" ? 'R' : 'T', t.of = ids[0];
  return id;
}
static void read_types(const char *file) {
  ifstream f(file); string line;
  while (getline(f, line)) {
    if (line.empty() || line[0] == '#') continue;
    size_t e = line.find(" = ");
    if (e != string::npos) { int o = type(line.substr(e + 3)), id = type(line.substr(0, e)); types[id].kind = types[o].kind; types[id].of = types[o].of; continue; }
    size_t c = line.find(": "); int id = type(line.substr(0, c)); types[id].kind = 'C'; stringstream s(line.substr(c + 2)); string ctor;
    while (getline(s, ctor, ';')) { stringstream w(ctor); int tag; w >> tag; string x; vector<int> ids; while (w >> x) ids.push_back(type(x)); types[id].ctors[tag] = ids; }
  }
}

// ---- memory
struct Block { u64 at, size; };
struct Range { u64 at, size, offset; };
static vector<Block> blocks;
static vector<Range> ranges;
static vector<uint8_t> memory;
static vector<short> kind;     // type of a block, -1 unknown
static vector<uint32_t> from;  // who led to it
static const uint32_t NONE = 0xFFFFFFFF;
template <class T> static vector<T> load(const string &f) {
  FILE *p = fopen(f.c_str(), "rb"); if (!p) { perror(f.c_str()); exit(1); }
  fseeko(p, 0, SEEK_END); vector<T> v(ftello(p) / sizeof(T)); rewind(p);
  if (fread(v.data(), sizeof(T), v.size(), p) != v.size()) exit(1);
  fclose(p); return v;
}
template <class T> static long before(const vector<T> &v, u64 a) { return upper_bound(v.begin(), v.end(), a, [](u64 x, const T &y) { return x < y.at; }) - v.begin() - 1; }
static uint8_t *look(u64 a) { long i = before(ranges, a); return i >= 0 && a < ranges[i].at + ranges[i].size ? &memory[ranges[i].offset + (a - ranges[i].at)] : 0; }
/// The number of the block that begins at this address, -1 for a value without a block.
static long number(u64 a) { if (!a || a & 7) return -1; long i = before(blocks, a); return i >= 0 && blocks[i].at == a ? i : -1; }
enum { CLOSURE = 245, ARRAY = 246, BYTES = 248, TEXT = 249, THUNK = 251, CELL = 253, OUTER = 254 };
struct Object {
  uint8_t *p;
  int tag() const { return p[7]; }
  int fields() const { return p[6]; }
  int size() const { return *(uint16_t *)(p + 4); }
  u64 word(u64 i) const { return ((u64 *)p)[i]; }
  int fixed() const { return *(uint16_t *)(p + 18); }  // arguments that a closure holds
};
static Object object(long i) { return {look(blocks[i].at)}; }
static bool small(u64 w) { return w & 1; }
static string text(u64 a) { uint8_t *p = small(a) ? 0 : look(a); return p && p[7] == TEXT ? string((char *)p + 32, *(u64 *)(p + 8) - 1) : "?"; }
/// Calls f(field, block) for each block that this one refers to; the field is -1 in an array.
template <class F> static void children(long i, F f) {
  Object o = object(i); if (!o.p) return;
  int g = o.tag(); u64 a = 1, e = 0;
  // an owner (`mkOwner` in Value.lean) has a copy of the object for its finalizer; the word of a guard is only a key, and what a reference of C has is not in these blocks
  if (g == OUTER) {
    long k = number(o.word(2) & 0xFFFFFFFFFFFF); if (k < 0 || object(k).tag() != CELL) return;
    long v = number(object(k).word(1)); if (v >= 0 && (object(v).tag() == 21 || object(v).tag() == 27)) f(0, k);
    return;
  }
  if (g < 244) e = 1 + o.fields(); else if (g == ARRAY) a = 3, e = 3 + o.word(1); else if (g == CELL) e = 2; else if (g == THUNK) e = 3; else if (g == CLOSURE) a = 3, e = 3 + o.fixed();
  if (e * 8 > blocks[i].size) return;
  for (u64 j = a; j < e; j++) { long k = small(o.word(j)) ? -1 : number(o.word(j)); if (k >= 0) f(g == ARRAY ? -1 : (int)(j - a), k); }
}
static string shape_name(long i) {
  Object o = object(i); if (!o.p) return "not read";
  int g = o.tag(); char b[80];
  if (g < 244) snprintf(b, 80, "constructor %d, %d fields, %d bytes", g, o.fields(), o.size());
  else if (g == CELL) { long j = number(o.word(1)); if (j < 0) return "cell of a constant"; Object c = object(j); snprintf(b, 80, "cell of (tag %d, %d fields, %d bytes)", c.tag(), c.fields(), c.size()); }
  else return g == ARRAY ? "array" : g == BYTES ? "bytes" : g == TEXT ? "text" : g == CLOSURE ? "closure" : g == THUNK ? "thunk" : "tag " + to_string(g);
  return b;
}

// ---- spreading types
static vector<uint32_t> found;  // in the order of discovery: who led to a block comes before it
static size_t done;
static map<string, long> mismatches;
static void give(u64 a, int t, uint32_t who) { long i = small(a) ? -1 : number(a); if (i < 0 || kind[i] >= 0) return; kind[i] = t; from[i] = who; found.push_back(i); }
static bool is_dict(Object o) {
  if (o.tag() || o.fields() != 6 || o.size() != 56 || !small(o.word(3)) || small(o.word(4))) return false;
  long e = number(o.word(1)), x = number(o.word(2));
  if (e < 0 ? look(o.word(1)) != 0 : object(e).tag() != ARRAY) return false;
  return x < 0 || object(x).tag() == ARRAY || object(x).tag() == BYTES;
}
/// The structures that can be told by their number of fields and size. To be corrected with types.txt.
static const char *recognize(long i) {
  Object o = object(i); if (!o.p || o.tag()) return 0;
  int n = o.fields(), s = o.size();
  auto tag_of = [&](int w) { long k = number(o.word(w)); return k < 0 ? -1 : object(k).tag(); };
  if (is_dict(o)) return "DictPlain";
  if (n == 14 && s >= 120) return "ClassData";
  if (n == 16 && s == 144) return "FuncData";
  if (n == 6 && s == 64) return "NFn";
  if (n == 5 && s == 56 && tag_of(3) == CLOSURE) return "DescData";
  if (n == 5 && s == 48 && tag_of(1) == ARRAY && small(o.word(2)) && small(o.word(3))) return "PSet";
  if (n == 6 && s == 56) return "R";
  return 0;
}
static void visit(uint32_t i) {
  static int bytes = type("ModBytes"), closure = type("Closure"), cell = type("Pos"), reader = type("R");
  Object o = object(i); int g = o.tag(), k = kind[i]; const Type &t = types[k];
  auto wrong = [&](const string &what) { mismatches[t.name + ": " + what]++; };
  if (k == closure) {  // the body of a function not decoded yet: what its reader needs
    if (g == CLOSURE) children(i, [&](int, long j) {
      Object c = object(j); int h = c.tag(); u64 a = blocks[j].at;
      if (h == CLOSURE) give(a, closure, i); else if (h == BYTES) give(a, bytes, i); else if (h == CELL) give(a, cell, i); else if (!h && c.fields() == 6) give(a, reader, i);
      else if (h == ARRAY) {
        const char *n = "ValuesOfModule"; long f = c.word(1) ? number(c.word(3)) : -1;
        if (f >= 0) { Object e = object(f); if (e.tag() == TEXT) n = "TextsOfModule"; else if (!e.tag() && e.fields() == 1 && e.size() == 24) n = "NamesOfModule"; else if (!e.tag() && e.fields() == 3) n = "CodesOfModule"; }
        give(a, type(n), i);
      } });
  } else if (t.kind == 'L') { if (g == CELL) { long j = number(o.word(1)); const char *n = j >= 0 ? recognize(j) : 0; if (n) give(o.word(1), type(n), i); }
  } else if (t.kind == 'A') { if (g != ARRAY) return wrong("tag " + to_string(g)); for (u64 j = 0; j < o.word(1); j++) give(o.word(3 + j), t.of, i);
  } else if (t.kind == 'R') { if (g != CELL) return wrong("tag " + to_string(g)); give(o.word(1), t.of, i);
  } else if (t.kind == 'T') { if (g != THUNK) return wrong("tag " + to_string(g)); give(o.word(1), t.of, i); give(o.word(2), closure, i);
  } else {
    auto c = t.ctors.find(g); if (c == t.ctors.end()) return wrong("tag " + to_string(g));
    if ((int)c->second.size() != o.fields()) return wrong("constructor " + to_string(g) + " has " + to_string(o.fields()) + " fields");
    for (int j = 0; j < o.fields(); j++) give(o.word(1 + j), c->second[j], i);
  }
}
static void start(long i, const string &t) { give(blocks[i].at, type(t), NONE); while (done < found.size()) visit(found[done++]); }
static void spread() {
  for (auto n : {"ModBytes", "Closure", "Pos", "R", "DictPlain", "ClassData", "FuncData", "NFn", "DescData", "PSet", "Ref<DictPlain>", "Ref<DictMod>", "Ref<ClassData>", "Ref<FuncData>", "Ref<NFn>", "Ref<DescData>", "Ref<PSet>"}) type(n);
  // the surest first; dicts and sets that nothing led to at the end
  for (int pass = 0; pass < 5; pass++) for (size_t i = 0; i < blocks.size(); i++) {
    if (kind[i] >= 0) continue;
    Object o = object(i); if (!o.p) continue;
    int g = o.tag(); long in = g == CELL ? number(o.word(1)) : -1; const char *n = in >= 0 ? recognize(in) : 0; string t = n ? n : "";
    if (pass == 0 && t == "FuncData") start(i, "Ref<FuncData>");
    if (pass == 1 && t == "ClassData") start(i, "Ref<ClassData>");
    if (pass == 2 && g == 21 && o.fields() == 3 && o.size() == 32) {  // an instance: class, dict
      long c = number(o.word(1)), r = number(o.word(2)); if (c >= 0 && object(c).tag() == 20 && r >= 0 && object(r).tag() == CELL) start(i, "Value");
    }
    if (pass == 3 && (t == "DictPlain" || t == "NFn" || t == "DescData" || t == "PSet")) start(i, "Ref<" + t + ">");
    if (pass == 4 && !g && o.fields() == 20) start(i, "CodeInfo");
  }
}

// ---- tables
typedef array<u64, 4> Row;
static vector<pair<string, Row>> sorted(const map<string, Row> &m, size_t by) {
  vector<pair<string, Row>> l(m.begin(), m.end()); sort(l.begin(), l.end(), [&](auto &x, auto &y) { return x.second[by] > y.second[by]; }); return l;
}
static double mb(u64 x) { return x / 1e6; }
static string type_name(long i) { return kind[i] >= 0 ? types[kind[i]].name : "? " + shape_name(i); }
enum { UNKNOWN, CODE, FUNCTIONS, CLASSES, INSTANCES, DICTS, LISTS, TUPLES, SETS, TEXTS, BYTESTRINGS, NUMBERS, OTHERS, GROUPS };
static const char *group_names[] = {"not identified", "compiled code", "functions", "classes", "instances", "dicts, those of modules too", "lists", "tuples", "sets", "texts", "bytes", "numbers", "other Python objects"};
static vector<uint8_t> group;
static void groups() {
  group.assign(blocks.size(), UNKNOWN); map<int, int> of_type;
  map<int, int> of_value = {{4, NUMBERS}, {5, NUMBERS}, {6, NUMBERS}, {7, TEXTS}, {8, BYTESTRINGS}, {16, BYTESTRINGS}, {11, TUPLES}, {12, LISTS}, {13, DICTS}, {28, DICTS}, {14, SETS}, {15, SETS}, {20, CLASSES}, {21, INSTANCES}, {22, FUNCTIONS}};
  for (auto x : {"Code", "CodeInfo"}) of_type[type(x)] = CODE;
  for (auto x : {"FuncData", "Ref<FuncData>"}) of_type[type(x)] = FUNCTIONS;
  for (auto x : {"ClassData", "Ref<ClassData>"}) of_type[type(x)] = CLASSES;
  for (auto x : {"Ref<DictPlain>", "Ref<DictMod>"}) of_type[type(x)] = DICTS;
  int value = type("Value");
  for (uint32_t i : found) {  // a block belongs to what led to it, unless it is a Python object itself
    int c = from[i] == NONE ? UNKNOWN : group[from[i]];
    if (c != CODE) {
      if (of_type.count(kind[i])) c = of_type[kind[i]];
      else if (kind[i] == value) { auto v = of_value.find(object(i).tag()); c = v == of_value.end() ? OTHERS : v->second; }
    }
    group[i] = c == UNKNOWN ? OTHERS : c;
  }
  u64 n[GROUPS] = {}, s[GROUPS] = {}; for (size_t i = 0; i < blocks.size(); i++) n[group[i]]++, s[group[i]] += blocks[i].size;
  puts("\nWHAT BLOCKS BELONG TO"); for (int c = 0; c < GROUPS; c++) printf("%9.2f MB %9lu blocks  %s\n", mb(s[c]), n[c], group_names[c]);
}
static void code() {
  map<string, Row> t; static const char *tree[] = {"E", "S", "T", "P", "H", "G", "C", "Block"};
  for (size_t i = 0; i < blocks.size(); i++) if (group[i] == CODE) {
    string k = types[kind[i]].name, in = k.substr(0, 4) == "Arr<" ? k.substr(4, k.size() - 5) : k;
    if (any_of(begin(tree), end(tree), [&](const char *x) { return in == x; }) || in.substr(0, 4) == "Pair" || in.substr(0, 4) == "Opt<") k = "tree";
    if (k == "Str") k = "Str of " + (from[i] == NONE ? "?" : types[kind[from[i]]].name);
    auto &x = t[k]; x[0]++; x[1] += blocks[i].size;
  }
  puts("\nCOMPILED CODE (ModBytes: files of the cache not decoded to the end; SrcStr, PackedSrc: source texts)"); int n = 0;
  for (auto &x : sorted(t, 1)) if (n++ < 24) printf("%9.2f MB %9lu  %s\n", mb(x.second[1]), x.second[0], x.first.c_str());
}
static void texts() {
  map<string, Row> t; unordered_set<string> seen; int str = type("Str"), key = type("KStr");
  for (size_t i = 0; i < blocks.size(); i++) if ((kind[i] == str || kind[i] == key) && from[i] != NONE) {
    auto &x = t[types[kind[from[i]]].name + (group[i] == CODE ? " (code)" : "")]; x[0]++; x[1] += blocks[i].size;
    if (!seen.insert(text(blocks[i].at)).second) x[2]++, x[3] += blocks[i].size;
  }
  puts("\nTEXTS, by what refers to them; on the right, those that another block holds already"); int n = 0;
  for (auto &x : sorted(t, 1)) if (n++ < 12) printf("%9.2f MB %8lu, again %8.2f MB %8lu  %s\n", mb(x.second[1]), x.second[0], mb(x.second[3]), x.second[2], x.first.c_str());
}
/// What dicts would take if those with the same keys in the same order had them in common: an array of values each.
static void shapes() {
  static const char *names[] = {"DictInst", "DictPlain", "DictMod", "DictFn"};
  puts("\nDICTS WITH THE SAME KEYS: number, of which not empty, lists of keys, MB now (entries, their array, table), MB with common keys, of which the keys; MB with own keys as columns, with common ones as columns");
  for (auto nm : names) {
    int ty = type(nm); map<vector<u64>, long> seen; long n = 0, full = 0; u64 now = 0, then = 0, keys = 0, holes = 0, own = 0, col = 0;
    for (size_t i = 0; i < blocks.size(); i++) if (kind[i] == ty) {
      Object o = object(i); if (o.tag() || o.fields() != 6) continue;
      n++; long e = number(o.word(1)), x = number(o.word(2)); if (e < 0) continue; Object a = object(e); u64 l = a.word(1); if (!l) continue;
      vector<u64> ks; u64 z = blocks[e].size + (x >= 0 ? blocks[x].size : 0); bool ok = true, gone = false;
      for (u64 j = 0; j < l; j++) { long k = number(a.word(3 + j)); if (k < 0) { ok = false; break; } z += blocks[k].size; u64 key = object(k).word(1); if (small(key)) { gone = true; continue; }
        long kb = number(key); if (kb >= 0 && object(kb).tag() == 7) key = object(kb).word(1); ks.push_back(key); }
      if (!ok) continue; holes += gone; l = ks.size(); if (!l) { now += z; continue; } u64 kc = 48 + 16 * l + (l > 8 ? 24 + 4 * max<u64>(32, 1ull << (64 - __builtin_clzll(3 * l - 1))) : 0); own += 24 + 8 * l + kc;
      full++; now += z; u64 v = 24 + 8 * l; bool fresh = !seen[ks]++; u64 k = fresh ? 24 + 32 * l + (l > 8 ? 24 + 4 * max<u64>(32, 1ull << (64 - __builtin_clzll(3 * l - 1))) : 0) : 0;
      then += v + k; col += v + (fresh ? kc : 0); keys += k;
    }
    long once = 0; for (auto &x : seen) once += x.second == 1;
    printf("%-10s %8ld %8ld %7zu (%ld once) %8.2f MB %8.2f %8.2f; %8.2f %8.2f; %lu with an erased entry\n", nm, n, full, seen.size(), once, mb(now), mb(then), mb(keys), mb(own), mb(col), holes);
  }
}
/// The texts that several blocks hold: which ones, and through what.
static void repeated() {
  map<string, Row> t; map<string, Row> by; int str = type("Str"), key = type("KStr");
  for (size_t i = 0; i < blocks.size(); i++) if ((kind[i] == str || kind[i] == key) && from[i] != NONE && group[i] != CODE) {
    auto &x = t[text(blocks[i].at)]; x[0]++; if (x[0] == 1) continue; x[1] += blocks[i].size;
    string way; uint32_t j = from[i]; for (int d = 0; d < 6 && j != NONE; d++, j = from[j]) way += (d ? " <- " : "") + types[kind[j]].name;
    auto &y = by[way]; y[0]++; y[1] += blocks[i].size;
  }
  puts("\nTEXTS HELD SEVERAL TIMES outside of code: number, bytes of all but the first"); int n = 0;
  for (auto &x : sorted(t, 1)) if (n++ < 30) { string s = x.first.substr(0, 90); for (char &c : s) if (c < 32) c = '.'; printf("%9.2f MB %8lu  %lu bytes  %s\n", mb(x.second[1]), x.second[0], x.first.size(), s.c_str()); }
  puts("through:"); n = 0;
  for (auto &x : sorted(by, 1)) if (n++ < 16) printf("%9.2f MB %8lu  %s\n", mb(x.second[1]), x.second[0], x.first.c_str());
}
static void dicts() {
  puts("\nDICTS       number  entries      arrays, not filled         tables");
  for (string k : {"DictInst", "DictCls", "DictMod", "DictFn", "DictPlain"}) {
    u64 n = 0, len = 0, arr = 0, empty = 0, tab = 0; int t = type(k);
    for (size_t i = 0; i < blocks.size(); i++) if (kind[i] == t) {
      Object o = object(i); long e = number(o.word(1)), x = number(o.word(2)); n++;
      if (e >= 0) { u64 m = object(e).word(1); len += m; arr += blocks[e].size; empty += blocks[e].size - 24 - 8 * m; }
      if (x >= 0) tab += blocks[x].size;
    }
    printf("%-10s %7lu %8lu %8.2f MB %8.2f MB %11.2f MB\n", k.c_str(), n, len, mb(arr), mb(empty), mb(tab));
  }
}
static void arrays() {
  map<string, Row> t;
  for (size_t i = 0; i < blocks.size(); i++) { Object o = object(i); if (!o.p || o.tag() != ARRAY) continue; auto &x = t[kind[i] >= 0 ? types[kind[i]].name : "?"]; x[0]++; x[1] += blocks[i].size; x[2] += blocks[i].size - 24 - 8 * o.word(1); }
  puts("\nARRAYS: room that is not filled"); int n = 0;
  for (auto &x : sorted(t, 2)) if (n++ < 10) printf("%9.2f of %8.2f MB, %8lu  %s\n", mb(x.second[2]), mb(x.second[1]), x.second[0], x.first.c_str());
}
static void instances() {
  map<string, Row> t; unordered_set<long> once; int value = type("Value"); auto size = [](u64 a) -> u64 { long i = small(a) ? -1 : number(a); return i < 0 ? 0 : blocks[i].size; };
  for (size_t i = 0; i < blocks.size(); i++) if (kind[i] == value && object(i).tag() == 21) {
    Object o = object(i); long c = number(o.word(1)), r = number(o.word(2)); if (r < 0 || !once.insert(r).second) continue;
    string name = "?"; if (c >= 0 && object(c).tag() == 20) { long k = number(object(c).word(1)); uint8_t *d = k >= 0 ? look(object(k).word(1)) : 0; if (d) name = text(((u64 *)d)[1]); }
    auto &x = t[name]; x[0]++; u64 s = blocks[i].size + blocks[r].size; long d = number(object(r).word(1));
    if (d >= 0) {
      Object D = object(d); s += blocks[d].size + size(D.word(1)) + size(D.word(2)) + size(D.word(4)); long e = number(D.word(1));
      if (e >= 0) children(e, [&](int, long k) { x[2]++; s += blocks[k].size + size(object(k).word(1)); });
    }
    x[1] += s;
  }
  puts("\nINSTANCES, by class: the cell, the dict and its entries, not the values"); int n = 0;
  for (auto &x : sorted(t, 1)) if (n++ < 24) printf("%9.2f MB %8lu  %6lu bytes each, %4.1f attributes  %s\n", mb(x.second[1]), x.second[0], x.second[1] / x.second[0], (double)x.second[2] / x.second[0], x.first.c_str());
}
static void unknown() {
  map<string, Row> t;
  for (size_t i = 0; i < blocks.size(); i++) children(i, [&](int j, long k) {
    if (kind[k] >= 0 || from[k] != NONE || k == (long)i) return;
    from[k] = i; auto &x = t[shape_name(k) + "  <- " + type_name(i) + (j >= 0 ? ", field " + to_string(j) : "")]; x[0]++; x[1] += blocks[k].size; });
  puts("\nNOT IDENTIFIED, and what refers to it"); int n = 0;
  for (auto &x : sorted(t, 1)) if (n++ < 20) printf("%9.2f MB %8lu  %s\n", mb(x.second[1]), x.second[0], x.first.c_str());
  vector<pair<u64, long>> big; for (size_t i = 0; i < blocks.size(); i++) if (kind[i] < 0) big.push_back({blocks[i].size, i});
  sort(big.rbegin(), big.rend()); puts("the largest:");
  for (size_t k = 0; k < big.size() && k < 10; k++) {
    long i = big[k].second; Object o = object(i); string s;
    if (o.p && (o.tag() == TEXT || o.tag() == BYTES)) for (int j = 0; j < 40; j++) { char c = o.p[(o.tag() == TEXT ? 32 : 24) + j]; s += c >= 32 && c < 127 ? c : '.'; }
    printf("%9.2f MB  %s %s", mb(big[k].first), shape_name(i).c_str(), s.c_str());
    for (int d = 0; d < 6 && from[i] != NONE; d++) i = from[i], printf(" <- %s", type_name(i).c_str());
    puts("");
  }
  if (mismatches.size()) puts("\nMISMATCHES between the heap and types.txt: a few come from guesses, thousands from a structure that has changed");
  for (auto &x : mismatches) printf("%9ld  %s\n", x.second, x.first.c_str());
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "report DIR TYPES\n"); return 2; }
  string dir = argv[1]; read_types(argv[2]); blocks = load<Block>(dir + "/blocks.bin"); memory = load<uint8_t>(dir + "/mem.bin"); auto areas = load<array<u64, 6>>(dir + "/areas.bin");
  for (u64 o = 0; o + 16 <= memory.size();) { u64 *h = (u64 *)&memory[o]; ranges.push_back({h[0], h[1], o + 16}); o += 16 + h[1]; }
  auto less = [](auto &x, auto &y) { return x.at < y.at; }; sort(blocks.begin(), blocks.end(), less); sort(ranges.begin(), ranges.end(), less);
  kind.assign(blocks.size(), -1); from.assign(blocks.size(), NONE); spread();
  u64 all = 0, known = 0, pages = 0; for (size_t i = 0; i < blocks.size(); i++) { all += blocks[i].size; if (kind[i] >= 0) known += blocks[i].size; } for (auto &a : areas) pages += a[2];
  printf("%zu blocks of mimalloc, %.1f MB, of which %.1f identified; %.1f MB of room between them\n", blocks.size(), mb(all), mb(known), mb(pages - all));
  groups(); code(); texts(); shapes(); repeated(); dicts(); arrays(); instances(); unknown();
}
