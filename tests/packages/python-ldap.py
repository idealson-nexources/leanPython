import ldap
import ldap.controls
import ldap.dn
import ldap.filter
import ldap.schema
import ldapurl

import _ldap

assert _ldap.__file__.endswith(".so")
assert ldap.dn.str2dn("cn=a\\,b+sn=c,dc=d") == [[("cn", "a,b", 1), ("sn", "c", 1)], [("dc", "d", 1)]]
assert ldap.dn.explode_rdn("cn=a+sn=b") == ["cn=a", "sn=b"]
assert ldap.filter.filter_format("(cn=%s)", ["a*"]) == r"(cn=a\2a)"
c = ldap.initialize("ldap://127.0.0.1:1")
c.protocol_version = ldap.VERSION3
c.set_option(ldap.OPT_NETWORK_TIMEOUT, 2.0)
assert c.get_option(ldap.OPT_NETWORK_TIMEOUT) == 2.0
try:
    c.simple_bind_s("cn=x", "y")
except ldap.SERVER_DOWN as e:
    assert e.args[0]["desc"] == "Can't contact LDAP server"
else:
    raise AssertionError
control = ldap.controls.SimplePagedResultsControl(True, size=10, cookie=b"")
again = ldap.controls.SimplePagedResultsControl()
again.decodeControlValue(control.encodeControlValue())
assert (again.size, again.cookie) == (10, b"")
assert ldapurl.LDAPUrl("ldap://h/dc=a?cn?sub").dn == "dc=a"

# values that are compared with those of CPython
from ldap.controls.libldap import AssertionControl
from ldap.controls.sss import SSSRequestControl

print(ldap.dn.dn2str([[("cn", "a,b+\"é", 1)], [("dc", "x#", 1)]]), ldap.dn.str2dn("cn=\\C3\\A9,dc=x"), ldap.dn.escape_dn_chars(" a;b\\ "), ldap.filter.escape_filter_chars("a(b)*\0é"))
print(control.encodeControlValue(), AssertionControl(True, "(cn=a)").encodeControlValue(), SSSRequestControl(True, ["-cn"]).encodeControlValue())
for name in ("SUCCESS", "NO_SUCH_OBJECT", "SCOPE_SUBTREE", "OPT_X_TLS_DEMAND", "MOD_REPLACE", "PORT"):
    v = getattr(ldap, name)
    print(name, v if isinstance(v, int) else (v.__name__, v.__mro__[1].__name__, v.errnum))
print(c.get_option(ldap.OPT_REFERRALS), c.get_option(ldap.OPT_SIZELIMIT), c.get_option(ldap.OPT_URI), c.protocol_version, c.get_option(ldap.OPT_TIMEOUT))
at = ldap.schema.AttributeType("( 2.5.4.3 NAME ( 'cn' 'commonName' ) DESC 'name' SUP name EQUALITY caseIgnoreMatch SYNTAX 1.3.6.1.4.1.1466.115.121.1.15{64} SINGLE-VALUE )")
print(at.oid, at.names, at.desc, at.sup, at.syntax, at.syntax_len, at.single_value, at)
u = ldapurl.LDAPUrl("ldaps://h:637/dc=a%20b?cn,sn?sub?(cn=x)?bindname=y")
print(u.urlscheme, u.hostport, u.dn, u.attrs, u.scope, u.filterstr, u.who, u.unparse())
for bad in ((5,), ("cn=x", 3), ("cn=x", None, "z")):
    try:
        _ldap.str2dn(*bad)
    except Exception as e:
        print(type(e).__name__, e)
print("ok python-ldap")
