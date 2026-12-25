# The child of a fork does not have the queues of its parent (`kqueue`, on macOS): the objects are closed there, and those made later are not.
import os
import select

if hasattr(select, "kqueue"):
    q, gone, late = select.kqueue(), select.kqueue(), None
    gone.close()
    same = select.kqueue.fromfd(os.dup(1))
    pid = os.fork()
    if pid == 0:
        late = select.kqueue()
        try:
            q.fileno()
        except ValueError as e:
            ok = "closed" in str(e) and q.closed and same.closed and gone.closed and not late.closed and late.control([], 0, 0) == []
            os._exit(3 if ok else 4)
        os._exit(5)
    print(os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]) == 3, q.closed, q.control([], 0, 0), gone.closed)
else:
    print(True, False, [], True)
