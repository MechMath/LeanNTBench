#!/usr/bin/env python3
"""Apply inherited per-process memory/CPU placement limits before exec."""
import os
import resource
import sys

memory, cpus, *command = sys.argv[1:]
resource.setrlimit(resource.RLIMIT_AS, (int(memory), int(memory)))
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
os.sched_setaffinity(0, {int(n) for n in cpus.split(',')})
os.execvp(command[0], command)
