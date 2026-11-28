#!/usr/bin/env python3
"""g6_to_edges.py < graphs.g6 : print each graph as 'n m' + edge lines (verify_mrh input), blank-line separated."""
import sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from test_encoding import g6dec
for line in sys.stdin:
    if not line.strip(): continue
    n, E = g6dec(line); print(n, len(E)); [print(u, v) for u, v in E]; print()
