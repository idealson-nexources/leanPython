"""Package metadata: no distributions are installed."""


class PackageNotFoundError(ModuleNotFoundError):
    def __str__(self):
        return f"No package metadata was found for {self.args[0]}"


def version(name): raise PackageNotFoundError(name)
metadata = distribution = version
def entry_points(**kw): return []
def distributions(): return []
