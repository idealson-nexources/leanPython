import os


def getuser():
    for n in ("LOGNAME", "USER", "LNAME", "USERNAME"):
        if os.environ.get(n):
            return os.environ[n]
    raise OSError("No username set in the environment")


def getpass(prompt="Password: ", stream=None):
    raise NotImplementedError("getpass() needs a terminal without echo, which this interpreter does not provide; read the value from the environment instead")
