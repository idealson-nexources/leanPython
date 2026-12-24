class HypothesisException(Exception): pass
class InvalidArgument(HypothesisException, TypeError): pass
