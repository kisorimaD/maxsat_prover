"""Stable record names for the ordered priority proof stream."""


def branch_id(family, drops, observations):
    suffix = "".join(f"/{k}={v}" for k, v in sorted(observations.items()))
    return f"{family}/{drops[0]}/{drops[1]}{suffix}"
