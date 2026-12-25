// trace DIR TYPES CLASS...: blocks counted more often than they are referred to from the heap (held from outside, or a count never given back), and the way from objects of CLASS up to them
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
}
