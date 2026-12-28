"""复算总览里的例子及其转录。只用标准库，不代替一般定理的证明。"""
from pathlib import Path
from fractions import Fraction as F
from math import ceil, isqrt, log, sqrt
from itertools import combinations, permutations
import re, json, gzip, csv

HERE=Path(__file__).resolve().parents[1]
P=HERE/'problems'
src=(HERE/'RESULTS.md').read_text(encoding='utf8')
if not __debug__:raise SystemExit('Run without -O')

# 以整数位集逐阶取和。允许 0，故恰取 h 项也覆盖不足 h 个非零项的表示。
def firstgap(a,h):
    bits=1
    for _ in range(h):
        nxt=0
        for v in a:nxt|=bits<<v
        bits=nxt
    return ((bits+1)&~bits).bit_length()-1
assert firstgap([0,1,19,157,896,5656,19313],26)==149097
assert firstgap([0,1,13,34,260,3380,8840],26)==67826
assert 66627<67600<67826
print('加法基   两个 26 阶例子的首缺数为 149097 和 67826。第二组构造保证值为 67600。')
