class CTR:
    name = "CTR"

    def __init__(self, nonce):
        self.nonce = bytes(nonce)
        if len(self.nonce) != 16:
            raise ValueError(f"Invalid nonce size ({len(self.nonce)}) for CTR.")


class CBC:
    name = "CBC"

    def __init__(self, initialization_vector): self.initialization_vector = bytes(initialization_vector)
