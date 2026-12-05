"""Package the pinned upstream module as an installable dependency."""

from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

from setuptools import setup
from setuptools.command.build_py import build_py


UPSTREAM = "https://raw.githubusercontent.com/oakmac/parinfer.py/327c330c8736af6827870593e3c22494aa030267/"
SOURCE_SHA256 = "861cac1eb0e1b67db2b5460cc74913478e5d6498a49aa68bbf0c8838f51d2ca3"


class BuildParinfer(build_py):
    def run(self):
        with urlopen(UPSTREAM + "parinfer.py", timeout=30) as response:
            source = response.read()
        if sha256(source).hexdigest() != SOURCE_SHA256:
            raise ValueError("Unexpected SHA-256 for parinfer.py")
        destination = Path(self.build_lib)
        destination.mkdir(parents=True, exist_ok=True)
        (destination / "parinfer.py").write_bytes(source)


setup(py_modules=["parinfer"], cmdclass={"build_py": BuildParinfer})
