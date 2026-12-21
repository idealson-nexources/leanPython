class QuicConfiguration:
    def __init__(self, **kw): self.__dict__.update(kw)

    def load_cert_chain(self, certfile, keyfile=None, password=None):
        raise NotImplementedError("TLS certificates are not available in LeanPython")
