/- `_socket`: a port of the parts of CPython's `socketmodule.c` for the addresses that Linux has, but those of Bluetooth. -/
import LeanPython.VM.Lib.Sys
import LeanPython.VM.Lib.Time
import LeanPython.VM.Lib.Posix
set_option autoImplicit false

namespace LeanPython.VM.SocketMod
open Ffi

def constText : String := "AF_UNSPEC=0 AF_INET=2 AF_UNIX=1 AF_AX25=3 AF_IPX=4 AF_APPLETALK=5 AF_NETROM=6 AF_BRIDGE=7 AF_ATMPVC=8 AF_ALG=38 AF_X25=9 AF_INET6=10 AF_ROSE=11 \
  AF_DECnet=12 AF_NETBEUI=13 AF_SECURITY=14 AF_KEY=15 AF_NETLINK=16 NETLINK_ROUTE=0 NETLINK_USERSOCK=2 NETLINK_FIREWALL=3 NETLINK_NFLOG=5 \
  NETLINK_XFRM=6 NETLINK_IP6_FW=13 NETLINK_DNRTMSG=14 NETLINK_CRYPTO=21 AF_VSOCK=40 SO_VM_SOCKETS_BUFFER_SIZE=0 SO_VM_SOCKETS_BUFFER_MIN_SIZE=1 \
  SO_VM_SOCKETS_BUFFER_MAX_SIZE=2 VMADDR_CID_ANY=4294967295 VMADDR_PORT_ANY=4294967295 VMADDR_CID_HOST=2 VM_SOCKETS_INVALID_VERSION=4294967295 \
  IOCTL_VM_SOCKETS_GET_LOCAL_CID=1977 AF_ROUTE=16 AF_ASH=18 AF_ECONET=19 AF_ATMSVC=20 AF_SNA=22 AF_IRDA=23 AF_PPPOX=24 AF_WANPIPE=25 AF_LLC=26 \
  AF_CAN=29 PF_CAN=29 AF_RDS=21 PF_RDS=21 AF_PACKET=17 PF_PACKET=17 PACKET_HOST=0 PACKET_BROADCAST=1 PACKET_MULTICAST=2 PACKET_OTHERHOST=3 \
  PACKET_OUTGOING=4 PACKET_LOOPBACK=5 PACKET_FASTROUTE=6 AF_TIPC=30 TIPC_ADDR_NAMESEQ=1 TIPC_ADDR_NAME=2 TIPC_ADDR_ID=3 TIPC_ZONE_SCOPE=1 \
  TIPC_CLUSTER_SCOPE=2 TIPC_NODE_SCOPE=3 SOL_TIPC=271 TIPC_IMPORTANCE=127 TIPC_SRC_DROPPABLE=128 TIPC_DEST_DROPPABLE=129 TIPC_CONN_TIMEOUT=130 \
  TIPC_LOW_IMPORTANCE=0 TIPC_MEDIUM_IMPORTANCE=1 TIPC_HIGH_IMPORTANCE=2 TIPC_CRITICAL_IMPORTANCE=3 TIPC_SUB_PORTS=1 TIPC_SUB_SERVICE=2 \
  TIPC_SUB_CANCEL=4 TIPC_WAIT_FOREVER=-1 TIPC_PUBLISHED=1 TIPC_WITHDRAWN=2 TIPC_SUBSCR_TIMEOUT=3 TIPC_CFG_SRV=0 TIPC_TOP_SRV=1 ALG_SET_KEY=1 \
  ALG_SET_IV=2 ALG_SET_OP=3 ALG_SET_AEAD_ASSOCLEN=4 ALG_SET_AEAD_AUTHSIZE=5 ALG_SET_PUBKEY=6 ALG_OP_DECRYPT=0 ALG_OP_ENCRYPT=1 ALG_OP_SIGN=2 \
  ALG_OP_VERIFY=3 ETHERTYPE_ARP=2054 ETHERTYPE_IP=2048 ETHERTYPE_IPV6=34525 ETHERTYPE_VLAN=33024 ETH_P_ALL=3 SOCK_STREAM=1 SOCK_DGRAM=2 SOCK_RAW=3 \
  SOCK_SEQPACKET=5 SOCK_RDM=4 SOCK_CLOEXEC=524288 SOCK_NONBLOCK=2048 SO_DEBUG=1 SO_ACCEPTCONN=30 SO_REUSEADDR=2 SO_INCOMING_CPU=49 SO_KEEPALIVE=9 \
  SO_DONTROUTE=5 SO_BROADCAST=6 SO_LINGER=13 SO_OOBINLINE=10 SO_REUSEPORT=15 SO_SNDBUF=7 SO_RCVBUF=8 SO_SNDLOWAT=19 SO_RCVLOWAT=18 SO_SNDTIMEO=21 \
  SO_RCVTIMEO=20 SO_ERROR=4 SO_TYPE=3 SO_PASSCRED=16 SO_PEERCRED=17 SO_PASSSEC=34 SO_PEERSEC=31 SO_BINDTODEVICE=25 SO_PRIORITY=12 SO_MARK=36 \
  SO_DOMAIN=39 SO_PROTOCOL=38 SOMAXCONN=4096 SCM_RIGHTS=1 SCM_CREDENTIALS=2 MSG_OOB=1 MSG_PEEK=2 MSG_DONTROUTE=4 MSG_DONTWAIT=64 MSG_EOR=128 \
  MSG_TRUNC=32 MSG_CTRUNC=8 MSG_WAITALL=256 MSG_NOSIGNAL=16384 MSG_CMSG_CLOEXEC=1073741824 MSG_ERRQUEUE=8192 MSG_CONFIRM=2048 MSG_MORE=32768 \
  MSG_FASTOPEN=536870912 SOL_SOCKET=1 SOL_IP=0 SOL_TCP=6 SOL_UDP=17 SOL_CAN_BASE=100 SOL_CAN_RAW=101 CAN_RAW=1 CAN_EFF_FLAG=2147483648 \
  CAN_RTR_FLAG=1073741824 CAN_ERR_FLAG=536870912 CAN_SFF_MASK=2047 CAN_EFF_MASK=536870911 CAN_ERR_MASK=536870911 CAN_ISOTP=6 CAN_J1939=7 \
  CAN_RAW_FILTER=1 CAN_RAW_LOOPBACK=3 CAN_RAW_RECV_OWN_MSGS=4 CAN_RAW_FD_FRAMES=5 CAN_RAW_JOIN_FILTERS=6 CAN_BCM=2 CAN_BCM_TX_SETUP=1 \
  CAN_BCM_TX_DELETE=2 CAN_BCM_TX_READ=3 CAN_BCM_TX_SEND=4 CAN_BCM_RX_SETUP=5 CAN_BCM_RX_DELETE=6 CAN_BCM_RX_READ=7 CAN_BCM_TX_STATUS=8 \
  CAN_BCM_TX_EXPIRED=9 CAN_BCM_RX_STATUS=10 CAN_BCM_RX_TIMEOUT=11 CAN_BCM_RX_CHANGED=12 CAN_BCM_SETTIMER=1 CAN_BCM_STARTTIMER=2 CAN_BCM_TX_COUNTEVT=4 \
  CAN_BCM_TX_ANNOUNCE=8 CAN_BCM_TX_CP_CAN_ID=16 CAN_BCM_RX_FILTER_ID=32 CAN_BCM_RX_CHECK_DLC=64 CAN_BCM_RX_NO_AUTOTIMER=128 \
  CAN_BCM_RX_ANNOUNCE_RESUME=256 CAN_BCM_TX_RESET_MULTI_IDX=512 CAN_BCM_RX_RTR_FRAME=1024 CAN_BCM_CAN_FD_FRAME=2048 J1939_MAX_UNICAST_ADDR=253 \
  J1939_IDLE_ADDR=254 J1939_NO_ADDR=255 J1939_NO_NAME=0 J1939_PGN_REQUEST=59904 J1939_PGN_ADDRESS_CLAIMED=60928 J1939_PGN_ADDRESS_COMMANDED=65240 \
  J1939_PGN_PDU1_MAX=261888 J1939_PGN_MAX=262143 J1939_NO_PGN=262144 SO_J1939_FILTER=1 SO_J1939_PROMISC=2 SO_J1939_SEND_PRIO=3 SO_J1939_ERRQUEUE=4 \
  SCM_J1939_DEST_ADDR=1 SCM_J1939_DEST_NAME=2 SCM_J1939_PRIO=3 SCM_J1939_ERRQUEUE=4 J1939_NLA_PAD=0 J1939_NLA_BYTES_ACKED=1 J1939_EE_INFO_NONE=0 \
  J1939_EE_INFO_TX_ABORT=1 J1939_FILTER_MAX=512 SOL_ALG=279 IPPROTO_IP=0 IPPROTO_HOPOPTS=0 IPPROTO_ICMP=1 IPPROTO_IGMP=2 IPPROTO_IPV6=41 IPPROTO_IPIP=4 \
  IPPROTO_TCP=6 IPPROTO_EGP=8 IPPROTO_PUP=12 IPPROTO_UDP=17 IPPROTO_UDPLITE=136 UDPLITE_SEND_CSCOV=10 UDPLITE_RECV_CSCOV=11 IPPROTO_IDP=22 \
  IPPROTO_TP=29 IPPROTO_ROUTING=43 IPPROTO_FRAGMENT=44 IPPROTO_RSVP=46 IPPROTO_GRE=47 IPPROTO_ESP=50 IPPROTO_AH=51 IPPROTO_ICMPV6=58 IPPROTO_NONE=59 \
  IPPROTO_DSTOPTS=60 IPPROTO_PIM=103 IPPROTO_SCTP=132 IPPROTO_RAW=255 IPPORT_RESERVED=1024 IPPORT_USERRESERVED=5000 INADDR_ANY=0 \
  INADDR_BROADCAST=4294967295 INADDR_LOOPBACK=2130706433 INADDR_UNSPEC_GROUP=3758096384 INADDR_ALLHOSTS_GROUP=3758096385 \
  INADDR_MAX_LOCAL_GROUP=3758096639 INADDR_NONE=4294967295 IP_OPTIONS=4 IP_HDRINCL=3 IP_TOS=1 IP_TTL=2 IP_RECVOPTS=6 IP_RECVRETOPTS=7 IP_RECVTOS=13 \
  IP_RETOPTS=7 IP_MULTICAST_IF=32 IP_MULTICAST_TTL=33 IP_MULTICAST_LOOP=34 IP_ADD_MEMBERSHIP=35 IP_DROP_MEMBERSHIP=36 IP_DEFAULT_MULTICAST_TTL=1 \
  IP_DEFAULT_MULTICAST_LOOP=1 IP_MAX_MEMBERSHIPS=20 IP_TRANSPARENT=19 IP_PKTINFO=8 IP_UNBLOCK_SOURCE=37 IP_BLOCK_SOURCE=38 IP_ADD_SOURCE_MEMBERSHIP=39 \
  IP_DROP_SOURCE_MEMBERSHIP=40 IPV6_JOIN_GROUP=20 IPV6_LEAVE_GROUP=21 IPV6_MULTICAST_HOPS=18 IPV6_MULTICAST_IF=17 IPV6_MULTICAST_LOOP=19 \
  IPV6_UNICAST_HOPS=16 IPV6_V6ONLY=26 IPV6_CHECKSUM=7 IPV6_DSTOPTS=59 IPV6_HOPLIMIT=52 IPV6_HOPOPTS=54 IPV6_NEXTHOP=9 IPV6_PKTINFO=50 \
  IPV6_RECVDSTOPTS=58 IPV6_RECVHOPLIMIT=51 IPV6_RECVHOPOPTS=53 IPV6_RECVPKTINFO=49 IPV6_RECVRTHDR=56 IPV6_RECVTCLASS=66 IPV6_RTHDR=57 \
  IPV6_RTHDRDSTOPTS=55 IPV6_RTHDR_TYPE_0=0 IPV6_TCLASS=67 TCP_NODELAY=1 TCP_MAXSEG=2 TCP_CORK=3 TCP_KEEPIDLE=4 TCP_KEEPINTVL=5 TCP_KEEPCNT=6 \
  TCP_SYNCNT=7 TCP_LINGER2=8 TCP_DEFER_ACCEPT=9 TCP_WINDOW_CLAMP=10 TCP_INFO=11 TCP_QUICKACK=12 TCP_CONGESTION=13 TCP_MD5SIG=14 \
  TCP_THIN_LINEAR_TIMEOUTS=16 TCP_THIN_DUPACK=17 TCP_USER_TIMEOUT=18 TCP_REPAIR=19 TCP_REPAIR_QUEUE=20 TCP_QUEUE_SEQ=21 TCP_REPAIR_OPTIONS=22 \
  TCP_FASTOPEN=23 TCP_TIMESTAMP=24 EAI_ADDRFAMILY=-9 EAI_AGAIN=-3 EAI_BADFLAGS=-1 EAI_FAIL=-4 EAI_FAMILY=-6 EAI_MEMORY=-10 EAI_NODATA=-5 EAI_NONAME=-2 \
  EAI_OVERFLOW=-12 EAI_SERVICE=-8 EAI_SOCKTYPE=-7 EAI_SYSTEM=-11 AI_PASSIVE=1 AI_CANONNAME=2 AI_NUMERICHOST=4 AI_NUMERICSERV=1024 AI_ALL=16 \
  AI_ADDRCONFIG=32 AI_V4MAPPED=8 NI_MAXHOST=1025 NI_MAXSERV=32 NI_NOFQDN=4 NI_NUMERICHOST=1 NI_NAMEREQD=8 NI_NUMERICSERV=2 NI_DGRAM=16 SHUT_RD=0 \
  SHUT_WR=1 SHUT_RDWR=2"

/-- Addresses are handled in the form of Linux; those of macOS begin with their length and a family of one byte, and their `AF_INET6` is 30. -/
def afInet6 : Int := plat 10 30
def famIn (n : Int) : Int := if !isMac then n else if n == 30 then 10 else if n == 1 || n == 2 then n else n + 1000
def addrOut (b : ByteArray) : ByteArray :=
  if !isMac || b.size < 2 then b else (b.set! 1 (if b[0]! == 10 then 30 else b[0]!)).set! 0 b.size.toUInt8
def addrIn (b : ByteArray) : ByteArray :=
  if !isMac || b.size < 2 then b else leBytes (famIn b[1]!.toNat) 2 ++ b.extract 2 b.size
def solSocket : Int := plat 1 0xFFFF
/-- Not inherited by the programs that this one starts. -/
def cloexec (fd : Int) : M Int := do
  if isMac && fd ≥ 0 then discard <| ci "fcntl" #[.i fd, .i 2, .i 1]
  return fd

structure Sock where
  fd : Int := -1
  family : Int := 0
  type : Int := 0
  proto : Int := 0
  /-- Nanoseconds; -1 without a limit. -/
  timeout : Int := -1
  deriving Inhabited

initialize sockT : Value ← do
  let t ← mkCls "_socket" "socket"
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t
initialize gaiT : Value ← mkExcClass "gaierror" "socket" (excT "OSError")
initialize herrT : Value ← mkExcClass "herror" "socket" (excT "OSError")
initialize defTimeout : Cell Int ← mkCell (-1)

def oserr {α : Type} (m : String) : M α := raise "OSError" m
def be16 (n : Nat) : ByteArray := ⟨#[(n / 256).toUInt8, n.toUInt8]⟩
def gb (b : ByteArray) (o n : Nat) : Nat := (List.range n).foldl (fun a i => a * 256 + (b[o + i]?.getD 0).toNat) 0
def be32 (n : Nat) : ByteArray := ⟨#[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]⟩
def cInt? (v : Value) (d : Int) : M Int := if v matches .unbound then return d else cInt v

/-- Error returned by `getaddrinfo`. -/
def gaiErr {α : Type} (e : Int) : M α := do
  if e == plat (-11) 11 then osErr
  let p ← c "gai_strerror" #[.i e]
  throw (← call gaiT #[.int e, .str (fsDecode (← cstrAt (usz p)))])
def hErr {α : Type} (e : Int) : M α := do
  let p ← c "hstrerror" #[.i e]
  throw (← call herrT #[.int e, .str (fsDecode (← cstrAt (usz p)))])

/-- `h_errno` -/
def hErrno : M Int := do
  let p ← if isMac then return i32 (← memAt ((← sym? "h_errno").getD 0) 4) 0 else c "__h_errno_location"
  return i32 (← memAt (usz p) 4) 0

def ntop (af : Int) (b : ByteArray) : M String := do
  let af := if af == 10 then afInet6 else af
  let o ← room 64
  let r ← c "inet_ntop" #[.i af, .b b, .b o, .i 64]
  if r == 0 then osErr
  return fsDecode (upToNul o)

structure AI where
  family : Int
  type : Int
  proto : Int
  canon : String
  addr : ByteArray
  deriving Inhabited

/-- `getaddrinfo` -/
def addrinfo (host port : Option ByteArray) (family type proto flags : Int) : M (Array AI) := do
  let hints := struct [(flags, 4), (family, 4), (type, 4), (proto, 4), (0, 32)]
  let res ← room 8
  let opt (x : Option ByteArray) : Arg := match x with | some b => z b | none => .null
  let e := int32 (← blocking "getaddrinfo" #[opt host, opt port, .b hints, .b res])
  if e != 0 then gaiErr e
  let first := u64 res 0
  let mut p := first
  let mut out := #[]
  while p != 0 do
    let b ← memAt p.toUSize 48
    let name := u64 b (plat 32 24)
    out := out.push { family := i32 b 4, type := i32 b 8, proto := i32 b 12, addr := addrIn (← memAt (u64 b (plat 24 32)).toUSize (u32 b 16))
                      canon := ← if name == 0 then pure "" else fsDecode <$> cstrAt name.toUSize }
    p := u64 b 40
  discard <| c "freeaddrinfo" #[.p first.toUSize]
  return out

/-- Address of a host given by name. -/
def hostAddr (name : ByteArray) (af : Int) : M ByteArray := do
  if name.isEmpty then
    let r ← addrinfo none (some "0".toUTF8) af 2 0 1
    let some a := r[0]? | oserr "unsupported address family"
    if r.size > 1 then oserr "wildcard resolved to multiple address"
    return a.addr
  if name == "255.255.255.255".toUTF8 || name == "<broadcast>".toUTF8 then
    if af != 2 && af != 0 then oserr "address family mismatched"
    return struct [(2, 2), (0, 2), (0xFFFFFFFF, 4), (0, 8)]
  if af == 2 || af == 0 then
    let o ← room 4
    if (← ci "inet_pton" #[.i 2, z name, .b o]) > 0 then return struct [(2, 2), (0, 2)] ++ o ++ leBytes 0 8
  if (af == afInet6 || af == 0) && !name.data.contains 37 then
    let o ← room 16
    if (← ci "inet_pton" #[.i afInet6, z name, .b o]) > 0 then return struct [(10, 2), (0, 2), (0, 4)] ++ o ++ leBytes 0 4
  let r ← addrinfo (some name) none af 0 0 0
  let some a := r[0]? | oserr "unknown address family"
  return a.addr

/-- A host name argument, encoded with IDNA when it is not ASCII. -/
def hostArg (v : Value) (fn : String) : M ByteArray := do
  match v.prim with
  | .str s =>
    let b ← if s.all (fun (c : Char) => c.toNat < 128) then pure s.toUTF8 else bytesArg (← callMeth v "encode" #[.str "idna"])
    if b.data.contains 0 then typeError "host name must not contain null character"
    return b
  | .bytes _ | .bytearray _ =>
    let b ← bytesArg v
    if b.data.contains 0 then typeError "host name must not contain null character"
    return b
  | _ => typeError s!"{fn}() argument 1 must be str, bytes or bytearray, not {← typeName v}"

/-- The number of a network interface, asked through the socket. -/
def ifIndex (s : Sock) (name : ByteArray) : M Nat := do
  let r ← Ffi.fresh (zeroPad (name.extract 0 15) 40)
  if (← ci "ioctl" #[.i s.fd, .i 0x8933, .b r]) < 0 then osErr
  return u32 r 16

def ifName (fd : Int) (n : Nat) : M Value := do
  if n == 0 then return .str ""
  let r ← Ffi.fresh (leBytes 0 16 ++ leBytes n 24)
  if (← ci "ioctl" #[.i fd, .i 0x8910, .b r]) < 0 then return .str ""
  return .str (fsDecode (upToNul (r.extract 0 16)))

/-- Python form of a socket address; the descriptor names the interfaces, and CAN addresses have the form of the protocol. -/
def fromAddr (b : ByteArray) (len : Nat) (fd : Int := -1) (proto : Int := 0) : M Value := do
  if len == 0 then return .none
  match getN b 0 2 with
  | 2 => return .tuple #[.str (← ntop 2 (b.extract 4 8)), .int (gb b 2 2)]
  | 10 => return .tuple #[.str (← ntop 10 (b.extract 8 24)), .int (gb b 2 2), .int (gb b 4 4), .int (u32 b 24)]
  | 1 =>
    if !isMac && len > 2 && b[2]! == 0 then return .bytes (b.extract 2 len)
    return .str (fsDecode (upToNul (b.extract 2 (max len 2))))
  | 16 => return .tuple #[.int (u32 b 4), .int (u32 b 8)]
  | 17 => return .tuple #[← ifName fd (u32 b 4), .int (gb b 2 2), .int (getN b 10 1), .int (getN b 8 2), .bytes (b.extract 12 (12 + getN b 11 1))]
  | 29 =>
    let name ← ifName fd (u32 b 4)
    if proto == 6 then return .tuple #[name, .int (u32 b 8), .int (u32 b 12)]
    if proto == 7 then return .tuple #[name, .int (getN b 8 8), .int (u32 b 16), .int (getN b 20 1)]
    return .tuple #[name]
  | 30 =>
    -- the scope is a signed character, shown as an unsigned number
    let scope := let n := getN b 3 1; if n > 127 then n + (2 ^ 32 - 256) else n
    let form (x y z : Nat) := Value.tuple #[.int (getN b 2 1), .int x, .int y, .int z, .int scope]
    match getN b 2 1 with
    | 1 => return form (u32 b 4) (u32 b 8) (u32 b 12)
    | 2 => return form (u32 b 4) (u32 b 8) (u32 b 8)
    | 3 => return form (u32 b 8) (u32 b 4) 0
    | _ => valueError "Invalid address type"
  | 38 => return .tuple #[.str (fsDecode (upToNul (b.extract 2 16))), .str (fsDecode (upToNul (b.extract 24 88))), .int (getN b 16 2), .int (getN b 20 2)]
  | 40 => return .tuple #[.int (u32 b 8), .int (u32 b 4)]
  | 42 => return .tuple #[.int (u32 b 4), .int (u32 b 8)]
  | f => return .tuple #[.int (if isMac && f ≥ 1000 then f - 1000 else f), .bytes (b.extract 2 (min len 16))]

def pair (v : Value) (lo hi : Nat) (msg : String) : M (Array Value) := do
  let .tuple t := v.prim | typeError "address must be a tuple"
  if t.size < lo || t.size > hi then typeError msg
  return t

/-- Structure for an address argument. -/
def toAddr0 (s : Sock) (v : Value) (caller : String) : M ByteArray := do
  let port (v : Value) : M Nat := do
    let n ← index v
    if n < 0 || n > 0xFFFF then raise "OverflowError" s!"{caller}(): port must be 0-65535."
    return n.toNat
  let items (name : String) (lo hi : Nat) (count : Nat → String) : M (Array Value) := do
    let .tuple t := v.prim | typeError s!"{name} address must be tuple, not {← typeName v}"
    if t.size < lo || t.size > hi then typeError (count t.size)
    return t
  let given (t : Array Value) (i : Nat) (d : Int) : M Int := match t[i]? with | some x => index x | none => return d
  let text (v : Value) (msg : String) : M ByteArray := do
    let .str x := v.prim | typeError msg
    let b ← fsEncode x
    if b.data.contains 0 then valueError "embedded null character"
    return b
  match famIn s.family with
  | 1 =>
    let b ← match v.prim with | .str t => fsEncode t | _ => bytesArg v
    if b.isEmpty || b[0]! == 0 then
      if b.size > plat 108 104 then oserr "AF_UNIX path too long"
      return leBytes 1 2 ++ b
    if b.size ≥ plat 108 104 then oserr "AF_UNIX path too long"
    return (leBytes 1 2 ++ b).push 0
  | 2 | 21 =>
    let .tuple t := v.prim | typeError s!"{caller}(): AF_INET address must be tuple, not {← typeName v}"
    if t.size != 2 then typeError "AF_INET address must be a pair (host, port)"
    let h ← hostArg t[0]! caller
    let p ← port t[1]!
    let a ← hostAddr h 2
    return leBytes 2 2 ++ be16 p ++ a.extract 4 8 ++ leBytes 0 8
  | 10 =>
    let .tuple t := v.prim | typeError s!"{caller}(): AF_INET6 address must be tuple, not {← typeName v}"
    if t.size < 2 || t.size > 4 then typeError "AF_INET6 address must be a tuple (host, port[, flowinfo[, scopeid]])"
    let h ← hostArg t[0]! caller
    let p ← port t[1]!
    let flow ← if t.size > 2 then index t[2]! else pure 0
    if flow < 0 || flow > 0xFFFFF then raise "OverflowError" s!"{caller}(): flowinfo must be 0-1048575."
    let a ← hostAddr h afInet6
    let scope ← if t.size > 3 then index t[3]! else pure (u32 a 24 : Int)
    return leBytes 10 2 ++ be16 p ++ be32 flow.toNat ++ a.extract 8 24 ++ leBytes scope 4
  | 16 =>
    let .tuple t := v.prim | typeError s!"{caller}(): AF_NETLINK address must be tuple, not {← typeName v}"
    if t.size != 2 then typeError "AF_NETLINK address must be a pair (pid, groups)"
    return struct [(16, 2), (0, 2), (← index t[0]!, 4), (← index t[1]!, 4)]
  | 40 =>
    let t ← items "getsockaddrarg: AF_VSOCK" 2 2 fun n => s!"getsockaddrarg() takes exactly 2 arguments ({n} given)"
    return struct [(40, 2), (0, 2), (← index t[1]!, 4), (← index t[0]!, 4), (0, 4)]
  | 42 =>
    let t ← items "getsockaddrarg: AF_QIPCRTR" 2 2 fun n => s!"getsockaddrarg() takes exactly 2 arguments ({n} given)"
    return struct [(42, 2), (0, 2), (← index t[0]!, 4), (← index t[1]!, 4)]
  | 17 =>
    let msg := "AF_PACKET address must be a tuple of two to five elements"
    let t ← items s!"{caller}(): AF_PACKET" 2 5 fun _ => msg
    let name ← text t[0]! msg
    let num (i : Nat) : M Int := do
      let some x := t[i]? | return 0
      try cInt x catch e => if ← isExc e "OverflowError" then raise "OverflowError" s!"{caller}(): address argument out of range" else throw e
    let (proto, kind, hat) := (← num 1, ← num 2, ← num 3)
    let hw ← match t[4]? with | some x => bytesArg x | none => pure .empty
    let i ← ifIndex s name
    if hw.size > 8 then valueError "Hardware address must be 8 bytes or less"
    if proto < 0 || proto > 0xFFFF then raise "OverflowError" s!"{caller}(): proto must be 0-65535."
    return struct [(17, 2)] ++ be16 proto.toNat ++ struct [(i, 4), (hat, 2), (kind, 1), (hw.size, 1)] ++ zeroPad hw 8
  | 29 =>
    let n := match s.proto with | 1 | 2 => 1 | 6 => 3 | 7 => 4 | _ => 0
    if n == 0 then oserr s!"{caller}(): unsupported CAN protocol"
    if n != 1 && !(v.prim matches .tuple _) then raise "SystemError" "new style getargs format but argument is not a tuple"
    let t ← items s!"{caller}(): AF_CAN" n n fun k =>
      if n == 1 then "AF_CAN address must be a tuple (interface, )" else s!"function takes exactly {n} arguments ({k} given)"
    let name ← match (← fspathV t[0]!).prim with
      | .str x => noNul (← fsEncode x) "embedded null byte"
      | x => noNul (← bytesArg x) "embedded null byte"
    let mut rest := #[]
    for h : i in [1:t.size] do
      if n == 3 then if (← special t[i] "__index__").isNone then typeError s!"argument {i + 1} must be int, not {← typeName t[i]}"
      rest := rest.push (← index t[i])
    if name.size ≥ 16 then oserr "AF_CAN interface name too long"
    let i ← if name.isEmpty then pure 0 else ifIndex s name
    let tail := match rest with | #[rx, tx] => struct [(rx, 4), (tx, 4)] | #[j, pgn, a] => struct [(j, 8), (pgn, 4), (a, 1)] | _ => .empty
    return zeroPad (struct [(29, 2), (0, 2), (i, 4)] ++ tail) 24
  | 30 =>
    let t ← items s!"{caller}(): AF_TIPC" 4 5 fun _ => "AF_TIPC address must be a tuple (addr_type, v1, v2, v3[, scope])"
    let (kind, x, y, z) := (← index t[0]!, ← index t[1]!, ← index t[2]!, ← index t[3]!)
    let scope ← given t 4 2
    let rest ← match kind % 2 ^ 32 with
      | 1 => pure [x, y, z]
      | 2 => pure [x, y, 0]
      | 3 => pure [y, x, 0]
      | _ => typeError "Invalid address type"
    return struct ([(30, 2), (kind, 1), (scope, 1)] ++ rest.map (·, 4))
  | 38 =>
    let msg := "AF_ALG address must be a tuple (type, name[, feat[, mask]])"
    let t ← items s!"{caller}(): AF_ALG" 2 4 fun _ => msg
    let (type, name) := (← text t[0]! msg, ← text t[1]! msg)
    let (feat, mask) := (← given t 2 0, ← given t 3 0)
    if type.size ≥ 14 then valueError "AF_ALG type too long."
    if name.size ≥ 64 then valueError "AF_ALG name too long."
    return struct [(38, 2)] ++ zeroPad type 14 ++ struct [(feat, 2), (0, 2), (mask, 2), (0, 2)] ++ zeroPad name 64
  | _ => oserr s!"{caller}(): bad family"

def toAddr (s : Sock) (v : Value) (caller : String) : M ByteArray := return addrOut (← toAddr0 s v caller)

/-- Wait until a socket is ready; false on time-out. A closed one is: what is called next says so. -/
partial def wait (r : Cell Sock) (write : Bool) (deadline : Option Nat) : M Bool := do
  let fd := (← r.get).fd
  if fd < 0 then return true
  let pf := struct [(fd, 4), (if write then 4 else 1, 2), (0, 2)]
  let now ← IO.monoNanosNow
  let ms : Int := match deadline with
    | none => -1
    | some d => if now ≥ d then 0 else (((d - now + 999999) / 1000000 : Nat) : Int)
  let n := int32 (← blocking "poll" #[.b pf, .i 1, .i (min ms 0x7FFFFFFF)])
  if n < 0 then
    if (← errno) == 4 then (← signalHook.get); return ← wait r write deadline
    osErr
  return n > 0

def timedOut {α : Type} : M α := raise "TimeoutError" "timed out"

/-- A call that may block, on the descriptor of a socket and `args`: it obeys the time limit and is repeated when interrupted. The descriptor is
read again after each wait, as in CPython: another thread may close the socket meanwhile, and the system give its number to another file. -/
partial def sockCall (r : Cell Sock) (write : Bool) (fn : String) (args : Array Arg) (deadline : Option Nat := none) (timeout : Option Int := none) : M Int := do
  let timeout ← match timeout with
    | some t => pure t
    | none => do pure (← r.get).timeout
  let dl ← if timeout > 0 then do pure (some (deadline.getD ((← IO.monoNanosNow) + timeout.toNat))) else pure none
  if timeout > 0 then
    let ok ← wait r write dl
    if !ok then timedOut
  let all := #[.i (← r.get).fd] ++ args
  let n ← if fn.startsWith "accept" then blockingInt fn all else blocking fn all
  if n ≥ 0 then return n
  let e ← errno
  if e == 4 then (← signalHook.get); return ← sockCall r write fn args dl timeout
  if linuxErr e == 11 then if (← r.get).timeout > 0 then return ← sockCall r write fn args dl timeout
  osErrN e

def setBlock (fd : Int) (block : Bool) : M Unit := do
  let f ← ci "fcntl" #[.i fd, .i 3]
  if f < 0 then osErr
  let n := f.toNat
  let f' := if block then n &&& (0xFFFFFFFF - plat 2048 4) else n ||| plat 2048 4
  if f' != n then
    if (← ci "fcntl" #[.i fd, .i 4, .i f']) < 0 then osErr

def parseTimeout (v : Value) : M Int := do
  if v matches .none then return -1
  let n ← nsOf v true
  if n < 0 then valueError "Timeout value out of range"
  if n ≥ 2 ^ 63 then raise "OverflowError" "timeout doesn't fit into C timeval"
  return n
def timeoutV (n : Int) : Value := if n < 0 then .none else .float (Float.ofInt n / 1e9)

/-- What a new socket needs: the default time limit. -/
def fresh (fd family type proto : Int) : M Sock := do
  let clean := (type.toNat &&& (0xFFFFFFFF - plat 0x80800 0) : Nat)
  let nb := type.toNat &&& plat 0x800 0 != 0
  let t ← if nb then pure 0 else defTimeout.get
  if t ≥ 0 && !nb then setBlock fd false
  return { fd, family, type := clean, proto, timeout := t }

def connectNow (r : Cell Sock) (a : ByteArray) : M (Option Int) := do
  let n := int32 (← blocking "connect" #[.i (← r.get).fd, .b a, .i a.size])
  if n == 0 then return none
  let e ← errno
  let s ← r.get
  let go ← if e == 4 then do (← signalHook.get); pure (s.timeout != 0) else pure (s.timeout > 0 && linuxErr e == 115)
  if !go then return some e
  let dl ← if s.timeout > 0 then do pure (some ((← IO.monoNanosNow) + s.timeout.toNat)) else pure none
  if !(← wait r true dl) then return some (-1)
  let o ← room 4
  if (← ci "getsockopt" #[.i (← r.get).fd, .i solSocket, .i (plat 4 0x1007), .b o, .b (← Ffi.fresh (leBytes 4 4))]) < 0 then return some (← errno)
  return if i32 o 0 == 0 || linuxErr (i32 o 0) == 106 then none else some (i32 o 0)

/-- Header of a control message, and what sizes are rounded up to. -/
def cmsgHead : Nat := plat 16 12
def cmsgAlign : Nat := plat 8 4
def cmsgSpace (n : Nat) : Nat := cmsgHead + (n + cmsgAlign - 1) / cmsgAlign * cmsgAlign
/-- `struct msghdr` -/
def msghdr (name nameLen iov iovs ctl ctlLen : Int) : ByteArray :=
  if isMac then struct [(name, 8), (nameLen, 8), (iov, 8), (iovs, 8), (ctl, 8), (ctlLen, 4), (0, 4)]
  else struct [(name, 8), (nameLen, 8), (iov, 8), (iovs, 8), (ctl, 8), (ctlLen, 8), (0, 8)]

/-- `recvmsg` into buffers of the given sizes: count, the buffers, control messages, flags, address. -/
def recvmsg (r : Cell Sock) (sizes : Array Nat) (ctl flags : Int) : M (Nat × Array ByteArray × Value × Int × Value) := do
  if ctl < 0 || ctl > 0x7FFFFFFF then valueError "invalid ancillary data buffer length"
  let bufs ← sizes.mapM (room ·)
  let mut iov := ByteArray.empty
  for h : i in [0:bufs.size] do iov := iov ++ leBytes (toI (← dataPtr bufs[i])) 8 ++ leBytes bufs[i].size 8
  let addr ← room 128
  let cb ← roomM ctl.toNat
  let cp ← dataPtr cb
  let msg := msghdr (toI (← dataPtr addr)) 128 (toI (← dataPtr iov)) bufs.size (if ctl == 0 then 0 else toI cp) ctl
  let n ← sockCall r false "recvmsg" (#[.b msg, .i flags, .null, .null, .null, .null, .null, .b addr, .b cb, .b iov] ++ bufs.map .b)
  let clen := if isMac then u32 msg 40 else u64 msg 40
  let mut o := 0
  let mut out := #[]
  while o + cmsgHead ≤ clen do
    let l := if isMac then u32 cb o else u64 cb o
    if l < cmsgHead then break
    let e := min (o + l) clen
    if o + l > clen then issue "RuntimeWarning" "received malformed or improperly-truncated ancillary data"
    out := out.push (.tuple #[.int (i32 cb (o + cmsgHead - 8)), .int (i32 cb (o + cmsgHead - 4)), .bytes (cb.extract (o + cmsgHead) e)])
    if o + l > clen then break
    o := o + (l + cmsgAlign - 1) / cmsgAlign * cmsgAlign
  let s ← r.get
  return (n.toNat, bufs, ← mkList out, i32 msg (plat 48 44), ← fromAddr (addrIn addr) (min 128 (u32 msg 8)) s.fd s.proto)

initialize do
  let cell (v : Value) : M (Cell Sock) := payload Sock v
  let get (v : Value) : M Sock := do (← cell v).get
  regStatic sockT "__new__" fun a _ => do mkInst a[0]! ({} : Sock)
  reg sockT "__init__" fun a kw => do
    let g ← bindSig "__init__" "__init__" (parseSig "family=-1, type=-1, proto=-1, fileno=None") (a.extract 1 a.size) kw
    let mut family ← cInt? g[0]! (-1)
    let mut type ← cInt? g[1]! (-1)
    let mut proto ← cInt? g[2]! (-1)
    if g[3]! matches .unbound | .none then
      audit "socket.__new__" #[a[0]!, .int family, .int type, .int proto]
      if family == -1 then family := 2
      if type == -1 then type := 1
      if proto == -1 then proto := 0
      let fd ← cloexec (int32 (← c "socket" #[.i family, .i ((type.toNat ||| plat 0x80000 0 : Nat) : Int), .i proto]))
      if fd < 0 then osErr
      (← cell a[0]!).set (← fresh fd family type proto)
    else
      if g[3]!.prim matches .float _ then typeError "integer argument expected, got float"
      let fd ← cInt g[3]!
      if fd < 0 then valueError "negative file descriptor"
      let b ← room 128
      if (← ci "getsockname" #[.i fd, .b b, .b (← Ffi.fresh (leBytes 128 4))]) == 0 then
        if family == -1 then family := if isMac then getN b 1 1 else getN b 0 2
      else
        let e ← errno
        if family == -1 || e == 9 || linuxErr e == 88 then osErrN e
      let opt (n : Int) : M Int := do
        let o ← room 4
        if (← ci "getsockopt" #[.i fd, .i solSocket, .i n, .b o, .b (← Ffi.fresh (leBytes 4 4))]) < 0 then osErr
        return i32 o 0
      if type == -1 then type ← opt (plat 3 0x1008)
      if proto == -1 then proto ← if isMac then pure 0 else opt 38
      (← cell a[0]!).set (← fresh fd family type proto)
    return .none
  reg sockT "__repr__" fun a _ => do
    let s ← get a[0]!
    return .str s!"<socket object, fd={s.fd}, family={s.family}, type={s.type}, proto={s.proto}>"
  let close (v : Value) : M Value := do
    let r ← cell v
    let s ← r.get
    if s.fd != -1 then
      r.set { s with fd := -1 }
      if int32 (← blocking "close" #[.i s.fd]) < 0 then
        let e ← errno
        if linuxErr e != 104 then osErrN e
    return .none
  reg sockT "__del__" fun a _ => do
    let s ← get a[0]!
    if s.fd != -1 then
      try issue "ResourceWarning" s!"unclosed {← reprV a[0]!}" catch _ => pure ()
      discard <| c "close" #[.i s.fd]
    return .none
  for (n, f) in ([("family", (·.family)), ("type", (·.type)), ("proto", (·.proto))] : List (String × (Sock → Int))) do
    regGet sockT n (fun v => return .int (f (← get v))) (member := true)
  regGet sockT "timeout" fun v => return timeoutV (← get v).timeout
  regS sockT "close" "" fun v _ => close v
  regS sockT "detach" "" fun v _ => do let r ← cell v; let s ← r.get; r.set { s with fd := -1 }; return .int s.fd
  regS sockT "fileno" "" fun v _ => return .int (← get v).fd
  regS sockT "gettimeout" "" fun v _ => return timeoutV (← get v).timeout
  regS sockT "getblocking" "" fun v _ => return .bool ((← get v).timeout != 0)
  regS sockT "setblocking" "flag, /" fun v a => do
    let b ← truthy a[0]!
    let r ← cell v
    r.modify ({ · with timeout := if b then -1 else 0 })
    setBlock (← r.get).fd b
    return .none
  regS sockT "settimeout" "timeout, /" fun v a => do
    let t ← parseTimeout a[0]!
    let r ← cell v
    r.modify ({ · with timeout := t })
    setBlock (← r.get).fd (t < 0)
    return .none
  let chk (r : Int) : M Value := do if r < 0 then osErr else return .none
  regS sockT "bind" "address, /" fun v a => do
    let s ← get v
    let b ← toAddr s a[0]! "bind"
    audit "socket.bind" #[v, a[0]!]
    chk (int32 (← blocking "bind" #[.i (← get v).fd, .b b, .i b.size]))
  regS sockT "listen" "backlog=128, /" fun v a => do
    let n ← cInt? a[0]! 128
    chk (← ci "listen" #[.i (← get v).fd, .i (max n 0)])
  regS sockT "shutdown" "how, /" fun v a => do
    let how ← cInt a[0]!
    chk (← ci "shutdown" #[.i (← get v).fd, .i how])
  regS sockT "connect" "address, /" fun v a => do
    let s ← get v
    let b ← toAddr s a[0]! "connect"
    audit "socket.connect" #[v, a[0]!]
    match ← connectNow (← cell v) b with
    | none => return .none
    | some (-1) => timedOut
    | some e => osErrN e
  regS sockT "connect_ex" "address, /" fun v a => do
    let s ← get v
    let b ← toAddr s a[0]! "connect_ex"
    audit "socket.connect" #[v, a[0]!]
    match ← connectNow (← cell v) b with
    | none => return .int 0
    | some e => return .int (if e == -1 then plat 11 35 else e)
  regS sockT "_accept" "" fun v _ => do
    let r ← cell v
    let b ← room 128
    let l ← Ffi.fresh (leBytes 128 4 ++ leBytes 0 1)
    let fd ← sockCall r false (if isMac then "accept" else "accept4") #[.b b, .b l, .i 0x80000]
    let fd ← if isMac then cloexec fd else pure fd
    let s ← r.get
    return .tuple #[.int fd, ← fromAddr (addrIn b) (u32 l 0) s.fd s.proto]
  for n in ["getsockname", "getpeername"] do
    regS sockT n "" fun v _ => do
      let b ← room 128
      let l ← Ffi.fresh (leBytes 128 4 ++ leBytes 0 1)
      let s ← get v
      if (← ci n #[.i s.fd, .b b, .b l]) < 0 then osErr
      fromAddr (addrIn b) (min 128 (u32 l 0)) s.fd s.proto
  let recv (s : Cell Sock) (n : Nat) (flags : Int) : M ByteArray := do
    if n == 0 then return ByteArray.empty
    let b ← roomM n
    let r ← sockCall s false "recv" #[.b b, .i n, .i flags]
    return if r.toNat == n then b else b.extract 0 r.toNat
  let recvfrom (r : Cell Sock) (n : Nat) (flags : Int) : M (ByteArray × Value) := do
    let b ← roomM n
    let ad ← room 128
    let l ← Ffi.fresh (leBytes 128 4 ++ leBytes 0 1)
    let k ← sockCall r false "recvfrom" #[.b b, .i n, .i flags, .b ad, .b l]
    let s ← r.get
    return (b.extract 0 k.toNat, ← fromAddr (addrIn ad) (min 128 (u32 l 0)) s.fd s.proto)
  regS sockT "recv" "bufsize, flags=0, /" fun v a => do
    let n ← ssize a[0]!
    if n < 0 then valueError "negative buffersize in recv"
    return .bytes (← recv (← cell v) n.toNat (← cInt? a[1]! 0))
  regS sockT "recvfrom" "bufsize, flags=0, /" fun v a => do
    let n ← ssize a[0]!
    if n < 0 then valueError "negative buffersize in recvfrom"
    let (b, ad) ← recvfrom (← cell v) n.toNat (← cInt? a[1]! 0)
    return .tuple #[.bytes b, ad]
  let into (a : Array Value) (fn small : String) : M (MView × Nat × Int) := do
    let m ← needWritable a[0]! s!"{fn}() argument 1 must be read-write bytes-like object, not {← typeName a[0]!}"
    let n ← if a[1]! matches .unbound then pure 0 else ssize a[1]!
    if n < 0 then valueError s!"negative buffersize in {fn}"
    let n := if n == 0 then m.nbytes else n.toNat
    if n > m.nbytes then valueError small
    return (m, n, ← cInt? a[2]! 0)
  regS sockT "recv_into" "buffer, nbytes=0, flags=0" fun v a => do
    let (m, n, f) ← into a "recv_into" "buffer too small for requested bytes"
    let b ← recv (← cell v) n f
    m.write b
    return .int b.size
  regS sockT "recvfrom_into" "buffer, nbytes=0, flags=0" fun v a => do
    let (m, n, f) ← into a "recvfrom_into" "nbytes is greater than the length of the buffer"
    let (b, ad) ← recvfrom (← cell v) n f
    m.write b
    return .tuple #[.int b.size, ad]
  regS sockT "send" "data, flags=0, /" fun v a => do
    withBytes a[0]! fun b => do
      let f ← cInt? a[1]! 0
      return .int (← sockCall (← cell v) true "send" #[.b b, .i b.size, .i f])
  regS sockT "sendall" "data, flags=0, /" fun v a => do
    let view ← needBuf a[0]!
    let mut b ← view.bytes
    let r ← cell v
    let f ← cInt? a[1]! 0
    let timeout := (← r.get).timeout
    let dl ← if timeout > 0 then do pure (some ((← IO.monoNanosNow) + timeout.toNat)) else pure none
    repeat do
      let x := b
      let n ← sockCall r true "send" #[.b x, .i x.size, .i f] dl timeout
      if n.toNat ≥ b.size then break
      b := b.extract n.toNat b.size
      (← signalHook.get)
      if let some d := dl then if (← IO.monoNanosNow) ≥ d then timedOut
    Gc.hold view
    return .none
  reg sockT "sendto" fun a kw => do
    if !kw.isEmpty then typeError "socket.sendto() takes no keyword arguments"
    if a.size != 3 && a.size != 4 then typeError s!"sendto() takes 2 or 3 arguments ({a.size - 1} given)"
    let s ← get a[0]!
    withBytes a[1]! fun b => do
      let f ← if a.size == 4 then cInt a[2]! else pure 0
      let ad ← toAddr s a.back! "sendto"
      audit "socket.sendto" #[a[0]!, a.back!]
      return .int (← sockCall (← cell a[0]!) true "sendto" #[.b b, .i b.size, .i f, .b ad, .i ad.size])
  let sendMsg (r : Cell Sock) (data : Value) (ad : ByteArray) (flags : Int) (control : M ByteArray) : M Value := do
    let views ← (← fastOr data (return "sendmsg() argument 1 must be an iterable")).mapM (needBuf ·)
    let bufs ← views.mapM (·.bytes)
    let mut iov := ByteArray.empty
    for h : i in [0:bufs.size] do iov := iov ++ leBytes (toI (← dataPtr bufs[i])) 8 ++ leBytes bufs[i].size 8
    let iov' := iov
    let ctl ← control
    let ap ← dataPtr ad
    let cp ← dataPtr ctl
    let msg := msghdr (if ad.isEmpty then 0 else toI ap) ad.size (toI (← dataPtr iov')) bufs.size (if ctl.isEmpty then 0 else toI cp) ctl.size
    let n ← sockCall r true "sendmsg" (#[.b msg, .i flags, .null, .null, .null, .null, .null, .b ad, .b ctl, .b iov'] ++ bufs.map .b)
    Gc.hold views
    return .int n
  let cmsg (level type : Int) (d : ByteArray) (len : Nat) := zeroPad (struct [(len, plat 8 4), (level, 4), (type, 4)] ++ d) (cmsgSpace d.size)
  regS sockT "sendmsg_afalg" "msg=, *, op=, iv=, assoclen=, flags=0" fun v a => do
    let s ← get v
    if s.family != 38 then oserr "algset is only supported for AF_ALG"
    let int (i : Nat) (many : Int → M Int) : M Int := do
      if a[i]! matches .unbound then return -1
      if !(a[i]!.prim matches .int _ | .bool _) then typeError s!"sendmsg_afalg() argument {i + 1} must be int, not {← typeName a[i]!}"
      let n ← index a[i]!
      if n > 0x7FFFFFFF || n < -0x80000000 then many n else return n
    let op ← int 1 fun _ => return -1
    if op < 0 then typeError "Invalid or missing argument 'op'"
    let iv ← if a[2]! matches .unbound then pure none else some <$> bytesArg a[2]!
    let assoc ← int 3 fun _ => raise "OverflowError" "Python int too large to convert to C int"
    if assoc < 0 && !(a[3]! matches .unbound) then typeError "assoclen must be positive"
    let flags ← cInt? a[4]! 0
    let mut ctl := cmsg 279 3 (leBytes op 4) 20
    if let some iv := iv then ctl := ctl ++ cmsg 279 2 (leBytes iv.size 4 ++ iv) (cmsgSpace (4 + iv.size))
    if assoc ≥ 0 then ctl := ctl ++ cmsg 279 4 (leBytes assoc 4) 20
    let all := ctl
    sendMsg (← cell v) (if a[0]! matches .unbound then .tuple #[] else a[0]!) .empty flags (return all)
  regS sockT "sendmsg" "buffers, ancdata=(), flags=0, address=None, /" fun v a => do
    let s ← get v
    let ad ← if a[3]! matches .unbound | .none then pure ByteArray.empty else toAddr s a[3]! "sendmsg"
    audit "socket.sendmsg" #[v, if a[3]! matches .unbound then .none else a[3]!]
    sendMsg (← cell v) a[0]! ad (← cInt? a[2]! 0) do
      let mut ctl := ByteArray.empty
      if !(a[1]! matches .unbound) then
        for x in ← fastOr a[1]! (return "sendmsg() argument 2 must be an iterable") do
          let what := "[sendmsg() ancillary data items]() argument must be "
          if (← special x "__getitem__").isNone || x.prim matches .bytes _ then typeError s!"{what}3-item sequence, not {← typeName x}"
          let t ← toArr x
          if t.size != 3 then typeError s!"{what}sequence of length 3, not {t.size}"
          let (level, type) := (← cInt t[0]!, ← cInt t[1]!)
          let d ← bytesArg t[2]!
          ctl := ctl ++ cmsg level type d (cmsgHead + d.size)
      return ctl
  regS sockT "recvmsg" "bufsize, ancbufsize=0, flags=0, /" fun v a => do
    let n ← ssize a[0]!
    if n < 0 then valueError "negative buffer size in recvmsg()"
    let (k, bs, cm, fl, ad) ← recvmsg (← cell v) #[n.toNat] (← if a[1]! matches .unbound then pure 0 else ssize a[1]!) (← cInt? a[2]! 0)
    return .tuple #[.bytes (bs[0]!.extract 0 k), cm, .int fl, ad]
  regS sockT "recvmsg_into" "buffers, ancbufsize=0, flags=0, /" fun v a => do
    let ms ← (← fastOr a[0]! (return "recvmsg_into() argument 1 must be an iterable")).mapM fun b => do
      try needWritable b catch _ => typeError "recvmsg_into() argument 1 must be an iterable of single-segment read-write buffers"
    let (k, bs, cm, fl, ad) ← recvmsg (← cell v) (ms.map (·.nbytes)) (← if a[1]! matches .unbound then pure 0 else ssize a[1]!) (← cInt? a[2]! 0)
    let mut left := k
    for m in ms, b in bs do
      let n := min left b.size
      m.write (b.extract 0 n)
      left := left - n
    return .tuple #[.int k, cm, .int fl, ad]
  regS sockT "getsockopt" "level, option, buflen=0, /" fun v a => do
    let n ← cInt? a[2]! 0
    let l ← cInt a[0]!
    let o ← cInt a[1]!
    let s ← get v
    if n == 0 then
      let w := if s.family == 40 then 8 else 4
      let b ← roomM w
      if (← ci "getsockopt" #[.i s.fd, .i l, .i o, .b b, .b (← Ffi.fresh (leBytes w 4))]) < 0 then osErr
      return .int (if w == 8 then u64 b 0 else i32 b 0)
    if n < 0 || n > 1024 then oserr "getsockopt buflen out of range"
    let b ← roomM n.toNat
    let len ← Ffi.fresh (leBytes n 4 ++ leBytes 0 1)
    if (← ci "getsockopt" #[.i s.fd, .i l, .i o, .b b, .b len]) < 0 then osErr
    return .bytes (b.extract 0 (u32 len 0))
  reg sockT "setsockopt" fun a kw => do
    if !kw.isEmpty then typeError "socket.setsockopt() takes no keyword arguments"
    if a.size < 4 || a.size > 5 then typeError s!"setsockopt() takes 3 or 4 arguments ({a.size - 1} given)"
    let l ← cInt a[1]!
    let o ← cInt a[2]!
    let set (value : Arg) (size : Int) : M Int := do ci "setsockopt" #[.i (← get a[0]!).fd, .i l, .i o, value, .i size]
    let r ← if a.size == 5 then do
        if !(a[3]! matches .none) then typeError s!"setsockopt() argument 3 must be NoneType, not {← typeName a[3]!}"
        set .null (← index a[4]!)
      else if (← try index? a[3]! catch e => if ← isExc e "TypeError" then pure none else throw e).isSome then do
        let wide := (← get a[0]!).family == 40
        let n ← if wide then index a[3]! else cInt a[3]!
        let w := if wide then 8 else 4
        set (.b (leBytes n w)) w
      else do
        let b ← bytesArg a[3]!
        set (.b b) b.size
    chk r
  let hostent (p : USize) : M (String × Array Value × Array Value) := do
    let h ← memAt p 32
    let strs (q : Nat) : M (Array USize) := do
      let mut out := #[]
      let mut q := q.toUSize
      repeat do
        let x ← peek q
        if x == 0 then break
        out := out.push x
        q := q + 8
      return out
    let af := i32 h 16
    let ali ← (← strs (u64 h 8)).mapM fun p => return Value.str (fsDecode (← cstrAt p))
    let ads ← (← strs (u64 h 24)).mapM fun p => return Value.str (← ntop af (← memAt p (u32 h 20)))
    return (fsDecode (← cstrAt (u64 h 0).toUSize), ali, ads)
  let str (v : Value) (fn : String) (i : Nat := 1) : M ByteArray := do
    let .str s := v.prim | typeError s!"{fn}() argument {i} must be str, not {← typeName v}"
    noNul (← fsEncode s)
  let h16 (n : String) : BaseIO (String × Value) := fnS "_socket" n "x, /" fun a => do
    if !(a[0]! matches .int _ | .bool _) then
      if (← index? a[0]!).isNone then typeError s!"'{← typeName a[0]!}' object cannot be interpreted as an integer"
    let x ← index a[0]!
    if x < 0 then raise "OverflowError" s!"{n}: can't convert negative Python int to C 16-bit unsigned integer"
    if x > 0xFFFF then raise "OverflowError" s!"{n}: Python int too large to convert to C 16-bit unsigned integer"
    return .int (x % 256 * 256 + x / 256)
  let h32 (n : String) : BaseIO (String × Value) := fnS "_socket" n "x, /" fun a => do
    let some x ← index? a[0]! | typeError s!"expected int, {← typeName a[0]!} found"
    if x < 0 then raise "OverflowError" "can't convert negative value to unsigned int"
    if x > 0xFFFFFFFF then raise "OverflowError" "int larger than 32 bits"
    return .int (gb (leBytes x 4) 0 4)
  defMod "_socket" do return ((if isMac then Consts.tableMac.lookup "_socket" |>.getD "" else constText).splitOn " ").filterMap (fun s => match s.splitOn "=" with | [n, v] => some (n, Value.int (v.toInt?.getD 0)) | _ => none) ++ [
    ("socket", sockT), ("SocketType", sockT), ("error", excT "OSError"), ("herror", herrT), ("gaierror", gaiT), ("timeout", excT "TimeoutError"), ("has_ipv6", .bool true),
    ← h16 "htons", ← h16 "ntohs", ← h32 "htonl", ← h32 "ntohl",
    ← fnS "_socket" "close" "fd, /" fun a => do
      if int32 (← blocking "close" #[.i (← cInt a[0]!)]) < 0 then
        let e ← errno
        if linuxErr e != 104 then osErrN e
      return .none,
    ← fnS "_socket" "dup" "fd, /" fun a => do
      let r ← ci "fcntl" #[.i (← cInt a[0]!), .i (plat 1030 67), .i 0]
      if r < 0 then osErr
      return .int r,
    ← fnS "_socket" "socketpair" "family=AF_UNIX, type=SOCK_STREAM, proto=0, /" fun a => do
      let f ← cInt? a[0]! 1
      let t ← cInt? a[1]! 1
      let p ← cInt? a[2]! 0
      let sv ← room 8
      if (← ci "socketpair" #[.i f, .i ((t.toNat ||| plat 0x80000 0 : Nat) : Int), .i p, .b sv]) < 0 then osErr
      for o in [0, 4] do discard <| cloexec (i32 sv o)
      return .tuple #[← mkInst sockT (← fresh (i32 sv 0) f t p), ← mkInst sockT (← fresh (i32 sv 4) f t p)],
    ← fnS "_socket" "getdefaulttimeout" "" fun _ => return timeoutV (← defTimeout.get),
    ← fnS "_socket" "setdefaulttimeout" "timeout, /" fun a => do defTimeout.set (← parseTimeout a[0]!); return .none,
    ← fnS "_socket" "gethostname" "" fun _ => do
      audit "socket.gethostname" #[]
      let b ← room 1024
      if (← ci "gethostname" #[.b b, .i 1023]) < 0 then osErr
      return .str (fsDecode (upToNul b)),
    ← fnS "_socket" "sethostname" "name, /" fun a => do
      let b ← match a[0]!.prim with | .bytes b => pure b | _ => str a[0]! "sethostname"
      audit "socket.sethostname" #[a[0]!]
      if (← ci "sethostname" #[.b b, .i b.size]) < 0 then osErr
      return .none,
    ← fnS "_socket" "gethostbyname" "host, /" fun a => do
      let h ← hostArg a[0]! "gethostbyname"
      audit "socket.gethostbyname" #[a[0]!]
      return .str (← ntop 2 ((← hostAddr h 2).extract 4 8)),
    ← fnS "_socket" "gethostbyname_ex" "host, /" fun a => do
      let h ← hostArg a[0]! "gethostbyname_ex"
      audit "socket.gethostbyname" #[a[0]!]
      discard <| hostAddr h 2
      let p ← c "gethostbyname" #[z h]
      if p == 0 then hErr (← hErrno)
      let (n, al, ad) ← hostent (usz p)
      return .tuple #[.str n, ← mkList al, ← mkList ad],
    ← fnS "_socket" "gethostbyaddr" "host, /" fun a => do
      let h ← hostArg a[0]! "gethostbyaddr"
      audit "socket.gethostbyaddr" #[a[0]!]
      let s ← hostAddr h 0
      let af := getN s 0 2
      let b := if af == 2 then s.extract 4 8 else s.extract 8 24
      let p ← blocking "gethostbyaddr" #[.b b, .i b.size, .i af]
      if p == 0 then hErr (← hErrno)
      let (n, al, ad) ← hostent (usz p)
      return .tuple #[.str n, ← mkList al, ← mkList ad],
    ← fnS "_socket" "getservbyname" "servicename, protocolname=None, /" fun a => do
      let n ← str a[0]! "getservbyname"
      let p ← if a[1]! matches .unbound then pure Arg.null else z <$> str a[1]! "getservbyname" 2
      audit "socket.getservbyname" #[a[0]!, if a[1]! matches .unbound then .str "" else a[1]!]
      let r ← c "getservbyname" #[z n, p]
      if r == 0 then oserr "service/proto not found"
      return .int (gb (← memAt (usz r + 16) 2) 0 2),
    ← fnS "_socket" "getservbyport" "port, protocolname=None, /" fun a => do
      let n ← cInt a[0]!
      let p ← if a[1]! matches .unbound then pure Arg.null else z <$> str a[1]! "getservbyport" 2
      if n < 0 || n > 0xFFFF then raise "OverflowError" "getservbyport: port must be 0-65535."
      audit "socket.getservbyport" #[a[0]!, if a[1]! matches .unbound then .str "" else a[1]!]
      let r ← c "getservbyport" #[.i (n % 256 * 256 + n / 256), p]
      if r == 0 then oserr "port/proto not found"
      return .str (fsDecode (← cstrAt (← peek (usz r)))),
    ← fnS "_socket" "getprotobyname" "name, /" fun a => do
      let r ← c "getprotobyname" #[z (← str a[0]! "getprotobyname")]
      if r == 0 then oserr "protocol not found"
      return .int (i32 (← memAt (usz r + 16) 4) 0),
    ← fnS "_socket" "inet_aton" "ip_addr, /" fun a => do
      let o ← room 4
      if (← ci "inet_aton" #[z (← str a[0]! "inet_aton"), .b o]) == 0 then oserr "illegal IP address string passed to inet_aton"
      return .bytes o,
    ← fnS "_socket" "inet_ntoa" "packed_ip, /" fun a => do
      let b ← bytesArg a[0]!
      if b.size != 4 then oserr "packed IP wrong length for inet_ntoa"
      return .str (← ntop 2 b),
    ← fnS "_socket" "inet_pton" "af, ip, /" fun a => do
      let af ← cInt a[0]!
      let s ← str a[1]! "inet_pton" 2
      let o ← room 16
      let r ← ci "inet_pton" #[.i af, z s, .b o]
      if r == -1 then osErr
      if r == 0 then oserr "illegal IP address string passed to inet_pton"
      return .bytes (o.extract 0 (if af == 2 then 4 else 16)),
    ← fnS "_socket" "inet_ntop" "af, packed_ip, /" fun a => do
      let af ← cInt a[0]!
      let b ← bytesArg a[1]!
      if af != 2 && af != afInet6 then valueError s!"unknown address family {af}"
      if b.size != (if af == 2 then 4 else 16) then valueError "invalid length of packed IP address string"
      return .str (← ntop af b),
    ← fnS "_socket" "getaddrinfo" "host, port, family=0, type=0, proto=0, flags=0" fun a => do
      let h ← match a[0]!.prim with
        | .none => pure none
        | .str _ => some <$> (do bytesArg (← callMeth a[0]! "encode" #[.str "idna"]))
        | .bytes b => pure (some b)
        | _ => typeError "getaddrinfo() argument 1 must be string or None"
      let p ← match a[1]!.prim with
        | .int n => pure (some (toString n).toUTF8)
        | .str s => some <$> encodeS s "utf-8" "strict"
        | .bytes b => pure (some b)
        | .none => pure none
        | _ => oserr "Int or String expected"
      let f ← cInt? a[2]! 0
      let t ← cInt? a[3]! 0
      let pr ← cInt? a[4]! 0
      audit "socket.getaddrinfo" #[a[0]!, a[1]!, .int f, .int t, .int pr]
      let r ← addrinfo h p f t pr (← cInt? a[5]! 0)
      mkList (← r.mapM fun x => return .tuple #[.int x.family, .int x.type, .int x.proto, .str x.canon, ← fromAddr x.addr x.addr.size]),
    ← fnS "_socket" "getnameinfo" "sockaddr, flags, /" fun a => do
      let fl ← cInt a[1]!
      let .tuple t := a[0]!.prim | typeError "getnameinfo() argument 1 must be a tuple"
      if t.size < 2 || t.size > 4 then typeError "getnameinfo(): illegal sockaddr argument"
      let .str hs := t[0]!.prim | typeError "getnameinfo(): illegal sockaddr argument"
      let port ← cInt t[1]!
      let flow ← if t.size > 2 then index t[2]! else pure 0
      if flow < 0 || flow > 0xFFFFF then raise "OverflowError" "getnameinfo(): flowinfo must be 0-1048575."
      let scope ← if t.size > 3 then index t[3]! else pure 0
      audit "socket.getnameinfo" #[a[0]!]
      let r ← addrinfo (some hs.toUTF8) (some (toString port).toUTF8) 0 2 0 4
      if r.size != 1 then oserr "sockaddr resolved to multiple addresses"
      let mut ad := r[0]!.addr
      if r[0]!.family == 2 then
        if t.size != 2 then oserr "IPv4 sockaddr must be 2 tuple"
      else ad := ad.extract 0 4 ++ be32 flow.toNat ++ ad.extract 8 24 ++ leBytes scope 4
      let hb ← room 1025
      let pb ← room 32
      let ad' := addrOut ad
      let e := int32 (← blocking "getnameinfo" #[.b ad', .i ad'.size, .b hb, .i 1025, .b pb, .i 32, .i fl])
      if e != 0 then gaiErr e
      return .tuple #[.str (fsDecode (upToNul hb)), .str (fsDecode (upToNul pb))],
    ← fnS "_socket" "if_nameindex" "" fun _ => do
      let p ← c "if_nameindex"
      if p == 0 then osErr
      let mut out := #[]
      let mut q := usz p
      repeat do
        let b ← memAt q 16
        if u32 b 0 == 0 then break
        out := out.push (Value.tuple #[.int (u32 b 0), .str (fsDecode (← cstrAt (u64 b 8).toUSize))])
        q := q + 16
      discard <| c "if_freenameindex" #[.i p]
      mkList out,
    ← fnS "_socket" "if_nametoindex" "oname, /" fun a => do
      let n ← pathOf a[0]! "if_nametoindex"
      let r ← ci "if_nametoindex" #[z n.b]
      if r == 0 then oserr "no interface with this name"
      return .int r,
    ← fnS "_socket" "if_indextoname" "if_index, /" fun a => do
      let n ← index a[0]!
      if n < 0 then raise "OverflowError" "can't convert negative value to unsigned int"
      if n ≥ 2 ^ 32 then raise "OverflowError" (if n ≥ 2 ^ 64 then "Python int too large to convert to C unsigned long" else "index is too large")
      let b ← room 16
      if (← c "if_indextoname" #[.i n, .b b]) == 0 then osErr
      return .str (fsDecode (upToNul b)),
    ← fnS "_socket" "CMSG_LEN" "length, /" fun a => do
      let n ← ssize a[0]!
      if n < 0 || n > 0x7FFFFFFF - cmsgHead then raise "OverflowError" "CMSG_LEN() argument out of range"
      return .int (cmsgHead + n),
    ← fnS "_socket" "CMSG_SPACE" "length, /" fun a => do
      let n ← ssize a[0]!
      if n < 0 || n > 0x7FFFFFFF - cmsgSpace 1 then raise "OverflowError" "CMSG_SPACE() argument out of range"
      return .int (cmsgSpace n.toNat)]

end LeanPython.VM.SocketMod
