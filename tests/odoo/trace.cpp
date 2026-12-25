// trace DIR TYPES CLASS...: blocks counted more often than they are referred to from the heap (held from outside, or a count never given back), the way from objects of CLASS up to them, and what the objects of the first CLASS that are held so keep alone
// report_part.h: sed 's/^int main(/int report_main(/' ../speed/census/report.cpp > report_part.h ; then g++ -O2 -std=c++17 trace.cpp -o trace
#include "report_part.h"
#include <unordered_map>
static vector<uint32_t> in, start_; static vector<uint32_t> refs;
static int32_t rc(long i) { return *(int32_t *)object(i).p; }
static string cls(long c) { string s = "?"; if (c >= 0 && object(c).tag() == 20) { long k = number(object(c).word(1)); uint8_t *d = k >= 0 ? look(object(k).word(1)) : 0; if (d) s = text(((u64 *)d)[1]); } return s; }
static string what(long i) { Object o = object(i); string s = type_name(i); if (!o.p) return s + " unreadable";
  if (o.tag() == 21 && o.fields() == 3 && kind[i] >= 0) s += " instance of " + cls(number(o.word(1)));
  else if (kind[i] >= 0 && (types[kind[i]].name == "Value" || types[kind[i]].name=="E")) s += " tag " + to_string(o.tag());
  if (types.size() && kind[i] >= 0 && types[kind[i]].name == "FuncData") for (int j = 1; j <= o.fields(); j++) { string t = text(o.word(j)); if (t != "?") { s += " " + t; break; } }
  for (int j = 1; o.tag() < 244 && j <= min(o.fields(), 3); j++) { string t = text(o.word(j)); if (t != "?") { s += " '" + t.substr(0, 40) + "'"; break; } }
  return s + " (" + to_string(rc(i)) + " counted, " + to_string(in[i]) + " found)"; }
int main(int argc, char **argv) {
  string dir = argv[1]; read_types(argv[2]); blocks = load<Block>(dir + "/blocks.bin"); memory = load<uint8_t>(dir + "/mem.bin");
  for (u64 o = 0; o + 16 <= memory.size();) { u64 *h = (u64 *)&memory[o]; ranges.push_back({h[0], h[1], o + 16}); o += 16 + h[1]; }
  auto less = [](auto &x, auto &y) { return x.at < y.at; }; sort(blocks.begin(), blocks.end(), less); sort(ranges.begin(), ranges.end(), less);
  size_t n = blocks.size(); kind.assign(n, -1); from.assign(n, NONE); spread(); in.assign(n, 0); start_.assign(n + 1, 0);
  for (size_t i = 0; i < n; i++) children(i, [&](int, long k) { in[k]++; });
  for (size_t i = 0; i < n; i++) start_[i + 1] = start_[i] + in[i]; refs.resize(start_[n]); auto at = start_;
  for (size_t i = 0; i < n; i++) children(i, [&](int, long k) { refs[at[k]++] = i; });
  map<string, Row> t; for (size_t i = 0; i < n; i++) { Object o = object(i); if (!o.p) continue; long e = (long)rc(i) - in[i]; if (rc(i) > 0 && e > 0) { string s = kind[i] >= 0 && o.tag() == 21 && o.fields() == 3 ? "instance of " + cls(number(o.word(1))) : type_name(i); auto &x = t[s]; x[0]++; x[1] += e; } }
  puts("COUNTED MORE OFTEN THAN FOUND (blocks, excess)"); int k = 0; for (auto &x : sorted(t, 0)) if (k++ < 30) printf("%9lu %9lu  %s\n", x.second[0], x.second[1], x.first.c_str());
  int value = type("Value");
  for (int a = 3; a < argc; a++) {
    vector<long> them; unordered_set<long> once; for (size_t i = 0; i < n; i++) if (kind[i] == value && object(i).tag() == 21 && object(i).fields() == 3) { long r = number(object(i).word(2)); if (r >= 0 && cls(number(object(i).word(1))) == argv[a] && once.insert(r).second) them.push_back(r); }
    printf("\n== %s: %zu objects\n", argv[a], them.size()); map<string, int> ends; vector<long> pick; size_t step = max<size_t>(1, them.size() / 60); int shown = 0;
    for (size_t p = step / 2; p < them.size(); p += step) {
      unordered_map<long, long> by; vector<long> q{them[p]}; by[them[p]] = -1; long end = -1;
      for (size_t j = 0; j < q.size() && q.size() < 3000000; j++) { long i = q[j]; if (rc(i) > (long)in[i] || !in[i] || rc(i) <= 0) { end = i; break; } for (u64 r = start_[i]; r < start_[i + 1]; r++) if (by.emplace(refs[r], i).second) q.push_back(refs[r]); }
      ends[end < 0 ? "nothing: a closed cycle" : what(end)]++;
      if (shown++ < 3) { printf("-- one of them (%zu blocks looked at)\n", q.size()); vector<string> l; for (long i = end; i >= 0; i = by[i]) l.push_back(what(i)); for (size_t z = 0; z < l.size() && z < 40; z++) printf("   %s\n", l[z].substr(0, 170).c_str()); }
    }
    vector<pair<int, string>> s; for (auto &x : ends) s.push_back({x.second, x.first}); sort(s.rbegin(), s.rend()); for (size_t z = 0; z < s.size() && z < 12; z++) printf("%5d end at %s\n", s[z].first, s[z].second.substr(0, 200).c_str());
  }
  // the share of the objects of the first CLASS that are held from outside: all that leads to them (upwards), the roots there, and what these roots alone hold
  auto excess = [&](size_t i) { return object(i).p && (rc(i) > (long)in[i] || rc(i) <= 0 || !in[i]); };
  vector<uint8_t> up(n, 0); vector<uint32_t> q; for (size_t i = 0; i < n; i++) { Object o = object(i); if (kind[i] == value && o.tag() == 21 && o.fields() == 3 && excess(i) && cls(number(o.word(1))) == argv[3]) up[i] = 1, q.push_back(i); }
  printf("\n== %zu objects %s held from outside\n", q.size(), argv[3]);
  for (size_t j = 0; j < q.size(); j++) for (u64 r = start_[q[j]]; r < start_[q[j] + 1]; r++) if (!up[refs[r]]) up[refs[r]] = 1, q.push_back(refs[r]);
  map<string, Row> t1, t2; for (auto x : q) { auto &y = t1[kind[x] >= 0 && object(x).tag() == 21 && object(x).fields() == 3 ? "instance of " + cls(number(object(x).word(1))) : type_name(x)]; y[0]++; if (excess(x)) y[1]++; if (excess(x) && !in[x]) y[2]++; }
  printf("%zu blocks lead to them; those that are roots: \n", q.size()); int z = 0; for (auto &x : sorted(t1, 1)) if (z++ < 25 && x.second[1]) printf("%9lu of %9lu (%lu without a reference)  %s\n", x.second[1], x.second[0], x.second[2], x.first.c_str());
  vector<uint8_t> seen(n, 0); vector<uint32_t> w; auto go = [&]() { u64 s = 0; for (size_t j = 0; j < w.size(); j++) { s += blocks[w[j]].size; children(w[j], [&](int, long k) { if (!seen[k]) seen[k] = 1, w.push_back(k); }); } return s; };
  for (size_t i = 0; i < n; i++) if (excess(i) && !up[i]) seen[i] = 1, w.push_back(i); u64 others = go(); w.clear();
  for (size_t i = 0; i < n; i++) if (excess(i) && up[i] && !seen[i]) seen[i] = 1, w.push_back(i); u64 alone = go(); for (auto x : w) { auto &y = t2[type_name(x)]; y[0]++; y[1] += blocks[x].size; }
  printf("held by the other roots %.1f MB; only by these %.1f MB in %zu blocks; by nobody %.1f MB\n", mb(others), mb(alone), w.size(), [&] { u64 s = 0; for (size_t i = 0; i < n; i++) if (!seen[i]) s += blocks[i].size; return mb(s); }());
  z = 0; for (auto &x : sorted(t2, 1)) if (z++ < 10) printf("%9.2f MB %9lu  %s\n", mb(x.second[1]), x.second[0], x.first.c_str());
}
