#!/bin/bash
# setup.sh INTERPRETER VENV: a virtual environment of this interpreter with all that Odoo asks for, in $WORK/VENV
. "$(dirname "$0")/env.sh"; set -e
"$1" -m venv "$WORK/$2"; "$WORK/$2/bin/python" -m pip install -r "$ODOO/requirements.txt" "rl-renderPM==4.0.3" "websocket-client==1.9.2" # bar codes in reports; the tests that drive a browser
"$WORK/$2/bin/python" "$ODOO/odoo-bin" --version
