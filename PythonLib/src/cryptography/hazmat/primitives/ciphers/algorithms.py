class AES:
    name, block_size = "AES", 128

    def __init__(self, key):
        self.key = bytes(key)
        if len(self.key) not in (16, 24, 32):
            raise ValueError(f"Invalid key size ({len(self.key) * 8}) for AES.")

    key_size = property(lambda s: len(s.key) * 8)
