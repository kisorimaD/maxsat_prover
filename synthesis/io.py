"""Atomic files for independent synthesis, replay and execution processes."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import tempfile
import resource


@contextmanager
def writer(path, *, binary=False):
    """Commit a potentially large stream only after its producer succeeds."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False, mode="wb" if binary else "w",
                                     encoding=None if binary else "utf-8") as tmp:
        try:
            yield tmp
            tmp.close()
            os.replace(tmp.name, path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)


def publish(path, data):
    with writer(path, binary=True) as tmp:
        tmp.write(data.encode() if isinstance(data, str) else data)


def save(path, data):
    publish(path, json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2, allow_nan=False)+"\n")


def peak_kib():
    """RUSAGE_SELF may include a large fork parent immediately before exec."""
    try:
        for line in Path("/proc/self/status").read_text().splitlines():
            if line.startswith("VmHWM:"):
                return int(line.split()[1])
    except OSError:
        pass
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
