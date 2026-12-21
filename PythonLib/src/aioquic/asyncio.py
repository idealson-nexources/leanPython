from _unsupported import unavailable


class QuicConnectionProtocol:
    def __init__(self, quic, stream_handler=None):
        self._quic = quic

    def quic_event_received(self, event): pass
    def transmit(self): pass


connect, serve = unavailable("aioquic.asyncio.connect"), unavailable("aioquic.asyncio.serve")
