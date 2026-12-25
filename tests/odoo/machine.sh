#!/bin/bash
# machine.sh: makes a fresh Ubuntu 24.04 machine ready for the comparison, as root: packages, PostgreSQL's role `odoo`, Odoo's sources at the commit of docs/odoo.md
. "$(dirname "$0")/env.sh"; set -e; C=${COMMIT:-67190f3f59c611925947311a5c806b48091de9bd}
apt-get update -q; apt-get install -y -q --no-upgrade --no-install-recommends postgresql-16 wkhtmltopdf python3.12-venv libpq-dev libxml2-dev libxslt1-dev libjpeg-dev zlib1g-dev libldap2-dev libsasl2-dev libev-dev build-essential
service postgresql start; sleep 3
su - postgres -c "psql -Atqc \"select 1 from pg_roles where rolname = 'odoo'\"" | grep -q 1 || su - postgres -c "psql -qc \"create role odoo login createdb password 'odoo'\""
# the tests look for google-chrome or chromium; without one: the Chromium of playwright
command -v google-chrome chromium > /dev/null || { printf '#!/bin/sh\nexec %s --no-sandbox "$@"\n' "$(NODE_PATH=$(npm root -g) node -p 'require("playwright").chromium.executablePath()')" > /usr/local/bin/chromium; chmod +x /usr/local/bin/chromium; }
[ -d "$ODOO/.git" ] || { git init -q "$ODOO"; git -C "$ODOO" remote add origin https://github.com/odoo/odoo; }
git -C "$ODOO" cat-file -e "$C" 2> /dev/null || git -C "$ODOO" fetch -q --depth 1 origin "$C"; git -C "$ODOO" checkout -q "$C"; git -C "$ODOO" log -1 --format='Odoo %H of %cd'
psql postgres -Atc 'select version()'; command -v google-chrome chromium wkhtmltopdf node; df -h "$WORK" | tail -1
