"""Is each belief about the C behind texts one that LeanPythonTest/Texts.lean can refute, and those about the read of a cell (`cellGet`) by LeanPythonTest/Reads.lean, about the read and the write of a list by LeanPythonTest/Owed.lean? The C is made wrong, one way at a time, and the file must not build.

  mutants.py COPY [name ...]    COPY: a copy of the repository, already built (`cp -r`, with .lake/build), which this writes in; 3 to 4 minutes for each way
"""
import re, subprocess, sys, time
if len(sys.argv) < 2: sys.exit(__doc__)
W=sys.argv[1].rstrip('/')+'/'
F='LeanPython/VM/Fast.lean'; O='LeanPython/VM/Ops.lean'; T='LeanPython/VM/Text.lean'; V='LeanPython/VM/Value.lean'
tail='(p_[i_] & 0xC0) != 0x80'; bad='(p_[i_] < 0x80 || p_[i_] >= 0xC3)'
M=[ # name, file, function in C, old text, new text, what is wrong then
('hasByte a',F,'hasBytePrim','lean_string_size(#1) - 1','lean_string_size(#1)','the final zero is in the text'),
('hasByte b',F,'hasBytePrim','lean_string_size(#1) - 1','lean_string_size(#1) - 2','the last byte is not seen'),
('hasByte c',F,'hasBytePrim','(int)#2','(int)(#2 & 0x7F)','a byte of a longer character is taken for an ASCII one'),
('repText a',F,'repTextPrim','lean_string_len(#1) * k_','z_','counts bytes for characters'),
('repText b',F,'repTextPrim','__builtin_memcpy(o_ + d_, o_, j_)','__builtin_memcpy(o_ + d_, o_, j_ - 1)','the last byte is not written'),
('repText c',F,'repTextPrim','n_ == 1','n_ <= 2','a character of two bytes is taken for one'),
('hasText a',O,'hasTextPrim','lean_string_size(#1) - 1','lean_string_size(#1)','the final zero is in the text'),
('hasText b',O,'hasTextPrim','lean_string_size(#1) - 1','lean_string_size(#1) - 2','the last byte is not seen'),
('hasText c',O,'hasTextPrim','lean_string_size(#2) - 1)','(lean_string_size(#2) - 1 > 16 ? 16 : lean_string_size(#2) - 1))','only 16 bytes compared'),
('charsIn a',F,'charsPrim','x_ >> 6','x_ >> 5','word: wrong bit'),
('charsIn b',F,'charsPrim',tail,bad,'tail: a lead byte C2 is no start'),
('charsForth a',F,'forthPrim','i_ + 8 <= z_','i_ + 8 <= z_ + 1','the final zero counts as a character'),
('charsForth b',F,'forthPrim',tail,bad,'tail: as above'),
('charsBack a',F,'charsBackPrim','c_ >= k_','c_ > k_','stops inside a character'),
('charsBack b',F,'charsBackPrim',tail,bad,'tail: as above'),
('charPlaces a',F,'placesPrim','c_ & 31','c_ & 63','one entry in two'),
('charPlaces b',F,'placesPrim',tail,bad,'a lead byte C2 is no start'),
('placeIn',F,'placePrim','#3 >> 5','#3 >> 5 & 7','wrong from the character 256 on'),
('textCut a',F,'cutPrim','#3 - #2, #4','#3 - #2, #3 - #2','length in bytes'),
('textCut b',F,'cutPrim','lean_string_cstr(#1) + #2','lean_string_cstr(#1) + (#2 & 0xFF)','wrong from the byte 256 on'),
('textBegins a',F,'beginsPrim','lean_string_size(#2) - 1 <= #4 - #3 && ','','goes past hi'),
('textBegins b',F,'beginsPrim','#3 <= #4 && ','','lo > hi not seen'),
('textBegins c',F,'beginsPrim','lean_string_size(#2) - 1) == 0','(lean_string_size(#2) - 1 > 8 ? 8 : lean_string_size(#2) - 1)) == 0','only 8 bytes compared'),
('textEnds a',F,'endsPrim','lean_string_size(#2) - 1 <= #4 - #3 && ','lean_string_size(#2) - 1 <= #4 && ','goes before lo'),
('textEnds b',F,'endsPrim','#3 <= #4 && ','','lo > hi not seen'),
('textLast a',F,'textLastPrim','i_ > #3;','i_ > #3 + 1;','the place lo is left out'),
('textLast b',F,'textLastPrim','#4 - m_ + 1','#4 - m_','the last place is left out'),
('textLast c',F,'textLastPrim','s_[i_ + m_ - 2]','s_[i_ + m_ - 1]','wrong last byte'),
('textLast d',F,'textLastPrim','p_, m_) == 0','p_, m_ > 16 ? 16 : m_) == 0','only 16 bytes compared'),
('textEnds c',F,'endsPrim','lean_string_size(#2) - 1) == 0','(lean_string_size(#2) - 1 > 8 ? 8 : lean_string_size(#2) - 1)) == 0','only 8 bytes compared'),
('memmem c',T,'strmem','lean_string_size(#2) - 1)','(lean_string_size(#2) - 1 > 16 ? 16 : lean_string_size(#2) - 1))','only 16 bytes compared'),
('memmem a',T,'strmem','#4 - #3','lean_string_size(#1) - 1 - #3','goes past hi'),
('memmem b',T,'strmem','LP_MEMMEM(a_ + #3, #4 - #3','LP_MEMMEM(a_, #4','begins before lo'),
('cellGet a',V,'cellGet','lean_inc(v_);','lean_inc(v_); lean_inc(v_);','counts one reference too many'),
('cellGet b',V,'cellGet','lean_inc(v_);','if (!lean_is_scalar(v_) && lean_is_st(v_)) lean_inc(v_);','a shared object is not counted'),
('cellGet c',V,'cellGet','lean_inc(v_);','if (!lean_is_scalar(v_) && ((lean_object*)v_)->m_rc < 0) ((lean_object*)v_)->m_rc--; else lean_inc(v_);','a shared one is counted in two steps'),
('cellRead a',V,'cellRead','m_other & 1,','m_other & 32,','a list that is due to be compared is read as it was'),
('cellRead b',V,'cellRead','lean_inc(v_); v_;','lean_inc(v_); r_->m_other |= 2; v_;','a read makes a debt'),
('cellRead c',V,'cellRead','lean_object* v_ = ((lean_ref_object*)r_)->m_value;','static lean_object* last_ = 0; static lean_object* at_ = 0; if (at_ != r_ || !last_) { at_ = r_; last_ = ((lean_ref_object*)r_)->m_value; lean_mark_persistent(last_); } lean_object* v_ = last_;','a stale read'),
('cellTake a',V,'cellTake','((lean_ref_object*)#3)->m_value = lean_box(0); o_;','((lean_ref_object*)#3)->m_value = lean_box(0); ((lean_object*)#3)->m_other |= 1; o_;','a take makes a debt'),
('cellTake b',V,'cellTake','((lean_ref_object*)#3)->m_value = lean_box(0); o_;','((lean_ref_object*)#3)->m_value = lean_box(0); if (!lean_is_scalar(o_) && lean_ptr_tag(o_) == 0) { static lean_object* p_ = 0; if (p_ && p_ != #3) p_->m_other |= 2; p_ = #3; lean_inc(p_); } o_;','a take of what is no array makes a debt on another cell'),
('listSet a',V,'listSetPrim','((lean_ref_object*)#1)->m_value = a_;','((lean_ref_object*)#1)->m_value = lean_array_size(a_) ? lean_array_pop(a_) : a_;','the last item is lost'),
('listSet b',V,'listSetPrim','((lean_ref_object*)#1)->m_value = a_;','static lean_object* p_ = 0; if (p_ && p_ != (lean_object*)#1) { lean_inc(a_); ((lean_ref_object*)p_)->m_value = a_; } else { p_ = (lean_object*)#1; lean_inc(p_); } ((lean_ref_object*)#1)->m_value = a_;','another cell is written too'),
('listSet c',V,'listSetPrim','m_->m_other ^= 24; }','m_->m_other ^= 24; } ((lean_object*)#1)->m_other |= 2;','a write makes a debt'),
('listSet d',V,'listSetPrim','((lean_object*)#1)->m_other & 138','((lean_object*)#1)->m_other & 136','C that waits for the write is not told'),
]
only=sys.argv[2:]; missed=0
for name,f,pr,old,new,why in M:
    if only and not any(name.startswith(o) for o in only): continue
    s=open(f).read(); k=s.index('private opaque '+pr+' '); i=s.rindex('@[extern',0,k)
    blk=s[i:k]; assert blk.count(old)==1,(name,blk.count(old))
    open(W+f,'w').write(s[:i]+blk.replace(old,new)+s[k:])
    t=time.time(); test='Reads' if pr=='cellGet' else 'Owed' if f==V else 'Texts'
    r=subprocess.run('lake build LeanPythonTest.'+test,shell=True,cwd=W,capture_output=True,text=True,timeout=1500)
    o=r.stdout+r.stderr
    # a failure elsewhere, a C that does not compile for example, says nothing
    e=sorted(set(re.findall(rf'error: LeanPythonTest/{test}\.lean:(\d+)',o)),key=int)
    # the wrong C may also end the process
    crash=re.search(rf'Building LeanPythonTest\.{test}\b(?:.|\n)*?exited with code (1[3-9]\d)',o); missed+=not (e or crash)
    print(f"{name:14}| {why:38}| {'refuted at line '+', '.join(e) if e else f'refuted: crash, code {crash[1]}' if crash else 'NOT REFUTED'} | {time.time()-t:.0f} s",flush=True)
    open(W+f,'w').write(s)
sys.exit(missed)
