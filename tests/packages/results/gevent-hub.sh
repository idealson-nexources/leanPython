#!/bin/bash
# gevent-hub.sh PYTHON (with gevent 26.9.0): SIGSEGV in Capi.sweepSleepers with 69fc463 and 18f0acb, not with 5c54401; two tests of gevent, 1.5 s. Either one alone passes
cd "$("$1" -c 'import gevent.tests as t; print(t.__path__[0])')" && "$1" -u test__hub.py TestCloseSocketWhilePolling.test TestPeriodicMonitoringThread.test_blocking_this_thread
