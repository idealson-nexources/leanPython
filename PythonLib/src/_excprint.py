"""Tracebacks shown by the interpreter itself.

CPython's own printer (Python/pythonrun.c) shows the text of a SyntaxError in a
slightly different way than the `traceback` module does, and ends the advice to
import a module with a question mark.
"""

import traceback

_format = traceback.TracebackException._format_syntax_error
_init = traceback.TracebackException.__init__
_format_frame = traceback.StackSummary.format_frame_summary


def _error_text(text, offset, end_offset):
    # columns count the bytes of the text, as in C
    text = text.encode('utf-8', 'surrogatepass')
    carets = end_offset - offset if end_offset > 0 and end_offset > offset else 1
    offset -= 1
    stripped = text.lstrip(b' \t\f')
    offset -= len(text) - len(stripped)
    text = stripped
    size = len(text) - text.endswith(b'\n')
    offset = min(offset, size)
    while (nl := text.find(b'\n')) >= 0 and nl < offset:
        text = text[nl + 1:]
        size -= nl + 1
        offset -= nl + 1
    yield '    ' + text.decode('utf-8', 'surrogatepass')
    if text[size:size + 1] != b'\n':
        yield '\n'
    if offset >= 0:
        yield '    ' + ' ' * offset + '^' * carets + '\n'


def _syntax_error(self, stype):
    try:
        offset = -1 if self.offset is None else self.offset.__index__()
        lineno = int(self.lineno)
        end_lineno = lineno if self.end_lineno is None else int(self.end_lineno)
        end_offset = -1 if self.end_offset is None else self.end_offset.__index__()
    except (AttributeError, TypeError, ValueError):
        yield traceback._format_final_exc_line(stype, self._str)
        return
    yield f'  File "{"<string>" if self.filename is None else self.filename}", line {lineno}\n'
    if self.text is not None:
        size = len(self.text.encode('utf-8', 'surrogatepass'))
        if end_lineno > lineno:
            end_offset = size
        yield from _error_text(self.text, offset, min(end_offset, size + 1))
    yield f"{stype}: {self.msg}\n"


def _new_init(self, exc_type, *args, **kwds):
    _init(self, exc_type, *args, **kwds)
    if issubclass(exc_type, NameError) and "id you forget to import '" in self._str and self._str.endswith("'"):
        self._str += '?'


def _frame_summary(self, frame_summary):
    # blanks at the end of a line are shown, and do not move the marks below it
    line = frame_summary._original_line
    text = line.rstrip('\n') if line else ''
    bare = text.rstrip()
    if not bare or bare == text:
        return _format_frame(self, frame_summary)
    blanks = len(text) - len(bare)
    frame_summary._line = bare + '#' * blanks + '\n'
    try:
        row = _format_frame(self, frame_summary)
    finally:
        frame_summary._line = line
    head, shown, marks = row.partition(f"    {bare.strip()}{'#' * blanks}\n")
    if frame_summary.colno is not None and frame_summary.end_lineno != frame_summary.lineno:
        # up to the last character, even from the first one
        marks = marks[:-1 - blanks] + '\n' if marks else f"    {'^' * len(bare.strip())}\n"
    return f"{head}    {text.lstrip()}\n{marks}" if shown else row


def print_exception(exc, /, *args, **kwds):
    cls = traceback.TracebackException
    traceback.StackSummary.format_frame_summary = _frame_summary
    cls._format_syntax_error = _syntax_error
    cls.__init__ = _new_init
    try:
        traceback.print_exception(exc, *args, **kwds)
    finally:
        cls._format_syntax_error = _format
        cls.__init__ = _init
        traceback.StackSummary.format_frame_summary = _format_frame
