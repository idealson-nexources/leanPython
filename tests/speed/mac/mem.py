import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
k = sys.argv[1]
if k == "asyncio": import asyncio, unittest, json
if k == "small":
    def tree(d): return (tree(d - 1), tree(d - 1)) if d else (1.5, "x")
    t = [tree(13) for _ in range(5)]; d = {i: str(i) for i in range(50000)}
if k == "drop":
    import random; r = random.Random(1); a = [None] * 60000
    for i in range(600000): a[r.randrange(60000)] = bytes(r.randrange(2000))
if k == "inst":
    class C:
        def __init__(s, i): s.a = i; s.b = i + 1; s.c = None; s.d = "x"; s.e = 1.5
    a = [C(i) for i in range(200000)]
if k == "cycles":
    class N: pass
    for i in range(2000000): n = N(); n.me = n
if k == "code":
    import glob, ast
    n = 0
    for f in sorted(glob.glob(os.path.dirname(ast.__file__) + "/*.py"))[:80] if os.path.exists(ast.__file__) else []: n += 1
    import argparse, ast, asyncio, calendar, cgi, code, concurrent.futures, configparser, csv, dataclasses, datetime, decimal, difflib, dis, doctest, email.message, email.policy, enum, fractions, ftplib, http.client, http.server, imaplib, inspect, ipaddress, json, logging.config, mailbox, multiprocessing.pool, optparse, pdb, pickle, pickletools, platform, plistlib, pydoc, smtplib, sqlite3, ssl, statistics, subprocess, tarfile, tempfile, tokenize, traceback, typing, unittest.mock, urllib.request, uuid, xml.dom.minidom, xml.etree.ElementTree, xmlrpc.client, zipfile
from use import use
u = use(); print(f"{u[2] / 1e6:.1f} {u[3] / 1e6:.1f}")
