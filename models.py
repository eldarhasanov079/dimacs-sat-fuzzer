import abc
import random
from dataclasses import dataclass, field
from typing import Set

"""Common data models used across the fuzzer's source files."""


@dataclass
class TestInput:
    content: str
    coverage: Set[str] = field(default_factory=set)


@dataclass
class ExecutionResult:
    returncode: int
    stdout: str
    stderr: str
    timeout: bool
    coverage: Set[str]


class MutationStrategy(abc.ABC):
    def __init__(self, rng: random.Random):
        self.rng = rng

    @abc.abstractmethod
    def mutate(self, candidate_text: str, maybe_splice_text: str | None = None) -> str:
        pass
