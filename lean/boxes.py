"""Read the rational split tree and print the strict bounds as a CSV table.

This optional reader implements the three small-s comparisons with Fraction.
It also checks the bisection rule used to generate the tree. The Lean proof
does not call this script.
"""

from collections import Counter
import csv
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

SOURCE = Path(__file__).resolve().parent / "Ptolemy" / "Partition.lean"
INITIAL = ((Q(0), Q(1, 8)), (Q(0), Q(4, 7)), (Q(0), Q(1, 4)), (Q(0), Q(1)))
AXES = "xuyr"
SCALES = (6, 5, 10, 1)


def comparison(box, test):
    """Return two exact rationals whose strict order rejects this box."""
    (xl, xh), (ul, uh), (yl, yh), (rl, rh) = box
    gl, gh = 1-xh, 1-xl
    al = (xl*ul + gl*yl)/(1+xh)
    cap = (1-xl*xl)/(3*(2+xl))
    if test == "A":
        return cap, al

    ah = min((xh*uh + gh*yh)/(1+xl), cap)
    ch = xh*(1+xh)/(4+5*xh)
    sh = min(Q(2, 5), rh*xh*uh/(xh*uh + gl*yl))
    ph = gh*sh
    th = uh/(1-xh*xh)
    if test == "M":
        cl = xl*(1+xl)/(4+5*xl)
        eta_l = al/gh + gl*yl + cl
        lam_h = ah*(1+xh)/(gl*gl)
        upper = 2*uh + ph + lam_h*max(0, 1-eta_l-al-yl)
        lower = 1 - xh*th + (1+xl-1/(1+xl))*yl - ch
        return upper, lower

    if test == "P":
        eta_h = ah/gl + gh*yh + ch
        bh, bl = (1-rl)*uh/2, (1-rh)*ul/2
        tl = ul/(1-xl*xl)
        dl = 1-(ph+bh)/2
        if dl <= 0 or 2*th < bl:
            raise ValueError(f"Invalid division bound at {box}")
        factor = max(0, 1-(2*th-bl)/dl)
        lower = tl - bh/2*(1+ph/dl) + max(0, al/gh-ph/2)*factor
        return eta_h, lower
    raise ValueError(f"Unknown test {test}")


def read_tree():
    """Parse the prefix notation used for the named subtrees in Partition.lean."""
    trees = {}

    def read(tokens):
        token = next(tokens)
        if token in trees:
            return trees[token]
        if token in {"A", "M", "P"}:
            return token
        axis, fraction = token.split(":")
        return AXES.index(axis), Q(fraction), read(tokens), read(tokens)

    pattern = r"^def (branch\d+|certificate) : Tree :=\n(.*?)(?=\n\n)"
    for name, body in re.findall(pattern, SOURCE.read_text(), re.M | re.S):
        body = re.sub(r"cut \.([xuyr]) \((\d+/\d+)\)", r"\1:\2", body)
        tokens = iter(body.replace("(", " ").replace(")", " ").split())
        trees[name] = read(tokens)
        if next(tokens, None) is not None:
            raise ValueError(f"Extra tokens in {name}")
    return trees["certificate"]


def leaves(tree, box=INITIAL, path=""):
    if isinstance(tree, str):
        left, right = comparison(box, tree)
        if not left < right:
            raise ValueError(f"Failed strict comparison at {path}")
        endpoints = [v for interval in box for v in interval]
        yield [path, tree, *endpoints, left, right, right-left]
        return

    axis, mid, lo, hi = tree
    widths = [(h-l)*scale for (l, h), scale in zip(box, SCALES)]
    l, h = box[axis]
    if axis != widths.index(max(widths)) or mid != (l+h)/2:
        raise ValueError(f"Unexpected split at {path}")
    for label, interval, child in (("L", (l, mid), lo), ("R", (mid, h), hi)):
        yield from leaves(child, box[:axis] + (interval,) + box[axis+1:], path+label)


def main():
    rows = list(leaves(read_tree()))
    counts = Counter(row[1] for row in rows)
    if counts != {"A": 215, "M": 485, "P": 846} or max(len(row[0]) for row in rows) != 22:
        raise ValueError("Unexpected leaf counts or depth")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["path", "test", "xl", "xh", "ul", "uh", "yl", "yh", "rl", "rh",
                     "left", "right", "right_minus_left"])
    writer.writerows(rows)


if __name__ == "__main__":
    main()
