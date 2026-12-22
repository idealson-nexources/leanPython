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
print("ok python-ldap")
