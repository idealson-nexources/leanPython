"""Placeholder of the Rust `lean_multisig` bindings: importable, but proofs cannot be produced or checked here."""

_MSG = "lean_multisig_py wraps a Rust zkVM prover that LeanPython does not provide"


def setup_prover(mode=None):
    raise NotImplementedError(_MSG)


setup_verifier = setup_prover


def aggregate_signatures(*args, **kwargs):
    raise NotImplementedError(_MSG)


verify_aggregated_signatures = aggregate_signatures
