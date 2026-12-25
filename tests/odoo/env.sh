# Sourced by the scripts here. ODOO: a checkout of Odoo 20.0; WORK: where virtual environments, databases' files and results go.
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); ODOO=${ODOO:-$HOME/odoo}; WORK=${WORK:-$HOME/odoo-work}; export ODOO WORK
export PGHOST=${PGHOST:-127.0.0.1} PGUSER=${PGUSER:-odoo} PGPASSWORD=${PGPASSWORD:-odoo}; q() { psql postgres -qc "$1"; }
mkdir -p "$WORK"; [ -f "$WORK/odoo.conf" ] || cat > "$WORK/odoo.conf" <<C
[options]
addons_path = ${ENTERPRISE:+$ENTERPRISE,}$ODOO/addons
db_host = $PGHOST
db_port = 5432
db_user = $PGUSER
db_password = $PGPASSWORD
http_interface = 127.0.0.1
C
# ENTERPRISE: a directory of modules that come before those of Odoo; its servers must reach nobody but this machine: no registration, no call to a service
[ -z "$ENTERPRISE" ] || for x in http_proxy https_proxy all_proxy HTTP_PROXY HTTPS_PROXY ALL_PROXY; do export $x=http://127.0.0.1:9; done; [ -z "$ENTERPRISE" ] || export no_proxy=localhost,127.0.0.1 NO_PROXY=localhost,127.0.0.1
# copy DATABASE FILES NEW NEW_FILES: a database with its files, under another name
copy() { q "drop database if exists \"$3\"" 2>/dev/null; q "create database \"$3\" template \"$1\"" || exit 1
  rm -rf "$4"; mkdir -p "$4/filestore"; cp -a "$2/filestore/$1" "$4/filestore/$3"; }
