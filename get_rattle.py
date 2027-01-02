"""The Rattle Foundation's prebuilt compiler: where it comes from, where `couplet setup` keeps it, and how it gets there.
The GitHub Action uses the same download. A newer compiler can change verdicts, so the version is fixed here."""
import hashlib
import os
import platform
import shutil
import tarfile
import urllib.request
from pathlib import Path

VERSION = "0.1.0-preview.3"
URL = f"https://github.com/rattle-foundation/rattle/releases/download/v{VERSION}/rattle-x86_64-linux.tar.xz"
SHA256 = "4da9a5f0d677e3e6c56fc35fc55dec74e419c25be3ac5f7b04e38fb0ba0eff5c"   # from the release's own SHA256SUMS
SIZES = "about 313 MB, and 3.3 GB once it's unpacked"


class RattleError(Exception):
    """The compiler isn't there, and this says why."""


def own_folder(variable, usual):
    """Couplet's folder in one of the places that Linux has for a program's files, like ~/.cache/couplet."""
    said = os.environ.get(variable, "")
    return (Path(said) if os.path.isabs(said) else Path.home() / usual) / "couplet"   # a relative path there doesn't count


def setup_folder():
    """With the version in its name, so that another Couplet never takes an older compiler for its own."""
    return own_folder("XDG_DATA_HOME", ".local/share") / f"rattle-{VERSION}"


def command_in(place):
    return place / "rattle-x86_64-linux" / "cargo-rattle"


def get_rattle(cache, place):
    """The cargo-rattle of a checked download. The cache may hold anything, so the sum is checked on every run."""
    file = cache / URL.rpartition("/")[2]
    if not file.exists():
        cache.mkdir(parents=True, exist_ok=True)
        part = file.with_name(file.name + ".part")
        try:
            with urllib.request.urlopen(URL, timeout=60) as source, open(part, "wb") as target:
                shutil.copyfileobj(source, target)
            part.rename(file)
        except OSError as error:
            raise RattleError(f"couplet: the Rattle compiler didn't download ({error}).") from None
        finally:
            part.unlink(missing_ok=True)
    with open(file, "rb") as data:
        found = hashlib.file_digest(data, "sha256").hexdigest()
    if found != SHA256:
        file.unlink()
        raise RattleError(f"couplet: the Rattle compiler that arrived isn't the one expected (sha256 {found}).")
    shutil.rmtree(place, ignore_errors=True)   # nothing from before may stay
    half = place.with_name(place.name + ".part")   # a run that stops half way must not look finished
    shutil.rmtree(half, ignore_errors=True)
    try:
        with tarfile.open(file) as archive:
            archive.extractall(half, filter="data")
        half.rename(place)
    finally:
        shutil.rmtree(half, ignore_errors=True)
    return command_in(place)


def setup(yes=False):
    """`couplet setup`: say what would come, ask, then get it. Returns the exit code."""
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        raise RattleError("couplet: the prebuilt Rattle compiler only runs on 64-bit x86 Linux.")
    place = setup_folder()
    if command_in(place).exists():
        print(f"The Rattle compiler is already in {place}.")
        return 0
    print(f"This downloads the Rattle Foundation's compiler, {VERSION}.\n  From: {URL}\n  Size: {SIZES}\n  To:   {place}\n"
          "It's an early preview of a modified Rattle, and nobody has audited it.")
    if not yes:
        try:
            answer = input("Download it? [y/N] ")
        except EOFError:   # nobody is there to answer
            answer = print() or ""
        if answer.strip().lower() not in ("y", "yes"):
            print("Nothing was downloaded.")
            return 2
    print("Downloading, checking and unpacking. This takes a few minutes.", flush=True)
    get_rattle(place.parent, place)
    (place.parent / URL.rpartition("/")[2]).unlink()   # it's unpacked now
    print("Done. Now run couplet check on a crate.")
    return 0
