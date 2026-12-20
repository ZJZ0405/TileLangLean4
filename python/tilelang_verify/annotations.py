"""`@verify(...)` decorator and process-local task registry."""

from __future__ import annotations

import inspect
from dataclasses import dataclass
from typing import Any, Callable

from .spec import VerifyOptions


@dataclass
class VerificationTask:
    func: Callable[[], Any]
    options: VerifyOptions
    source_file: str | None = None


_REGISTRY: list[VerificationTask] = []


def clear_registry() -> None:
    _REGISTRY.clear()


def registered_tasks() -> list[VerificationTask]:
    return list(_REGISTRY)


def verify(**kwargs: Any):
    """Attach a verification specification to a TileLang kernel builder.

    The decorated function must be a zero-argument builder returning a TileLang
    ``PrimFunc`` (e.g. produced by ``@T.prim_func``).  The decorator is
    non-invasive: it returns the original function unchanged and only records
    the specification in the verifier registry.
    """

    def decorator(func: Callable):
        options = VerifyOptions.from_kwargs(func.__name__, **kwargs)
        options.validate()
        try:
            source_file = inspect.getsourcefile(func)
        except TypeError:
            source_file = None
        task = VerificationTask(func=func, options=options, source_file=source_file)
        _REGISTRY.append(task)
        try:
            setattr(func, "__tilelang_verify_options__", options)
        except (AttributeError, TypeError):
            pass
        return func

    return decorator


def spec_only(**kwargs: Any):
    """Return a VerifyOptions object without registering a kernel.

    Useful for writing raw PTX/spec tests where no TileLang builder is needed.
    """

    options = VerifyOptions.from_kwargs(kwargs.pop("name", "kernel"), **kwargs)
    options.validate()
    return options
