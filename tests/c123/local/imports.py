# imports.py ODOO: Odoo's imports, one step after another, without a database
import sys, time, importlib; sys.path.insert(0, sys.argv[1])
for m in "odoo", "odoo.release", "odoo.tools", "odoo.tools.barcode", "odoo.sql_db", "odoo.fields", "odoo.models", "odoo.api", "odoo.http", "odoo.orm.registry", "odoo.service.server", "odoo.modules.loading", "odoo.cli":
    importlib.import_module(m); print("ok", m, flush=True)
import odoo; print(odoo.release.version, odoo.tools.barcode.get_barcode_check_digit.__code__.co_filename.endswith("odoo/tools/barcode.py")); print("END")
