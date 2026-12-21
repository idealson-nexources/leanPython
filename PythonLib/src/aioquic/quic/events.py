from dataclasses import dataclass


class QuicEvent: pass


@dataclass
class ConnectionTerminated(QuicEvent):
    error_code: int
    frame_type: int | None = None
    reason_phrase: str = ""


@dataclass
class HandshakeCompleted(QuicEvent):
    alpn_protocol: str | None
    early_data_accepted: bool
    session_resumed: bool


@dataclass
class StreamDataReceived(QuicEvent):
    data: bytes
    end_stream: bool
    stream_id: int


@dataclass
class StreamReset(QuicEvent):
    error_code: int
    stream_id: int
