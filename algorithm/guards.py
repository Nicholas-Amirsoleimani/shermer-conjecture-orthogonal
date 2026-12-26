"""Place at most floor((n + h) / 4) guards at corners of an orthogonal polygon with n corners and h holes (Theorem
1.2).

usage: python3 guards.py polygon.json [--out result.json] [--svg picture.svg] [--check]
"""
import argparse
import json
import sys
from dataclasses import dataclass
from typing import Sequence

from coloring import color_complex
from cutting import cut
from polygon import Point, Polygon, PolygonError, load_polygon, make_polygon
from regions import before


@dataclass
class Result:
    polygon: Polygon
    quads: list[tuple[int, int, int, int]]      # numbers of the corners, counterclockwise
    link: dict[int, int]                        # the links between the quads, see cutting.py
    color: dict[int, tuple[int, int]]           # the colors at the two ends of each side, see regions.py
    colors_at: list[set[int]]                   # L(v) for every corner v
    guards: list[int]                           # numbers of corners

    @property
    def points(self) -> list[Point]:
        return [self.polygon.points[v] for v in self.guards]

    @property
    def breaks(self) -> list[int]:
        """The numbers 4q + i for all corners i of quads q where there is a break."""
        return [s for s in range(4 * len(self.quads)) if self.color[s][0] != self.color[before(s)][1]]


def place_guards(outer: Sequence, holes: Sequence[Sequence] = ()) -> Result:
    """Guards for the polygon with the given corners; see polygon.make_polygon."""
    return guard_polygon(make_polygon(outer, holes))


def guard_polygon(polygon: Polygon) -> Result:
    """The proof of Theorem 1.2: cut the polygon into quads, color them, and take the corners with the rarest
    color."""
    quads, link = cut(polygon)
    color = color_complex(len(quads), link)
    colors_at: list[set[int]] = [set() for _ in polygon.points]
    for q, quad in enumerate(quads):
        for i in range(4):
            colors_at[quad[i]].add(color[4 * q + i][0])
            colors_at[quad[(i + 1) % 4]].add(color[4 * q + i][1])
    by_color = [[v for v, colors in enumerate(colors_at) if c in colors] for c in range(4)]
    guards = min(by_color, key=len)
    if len(guards) > polygon.bound:
        raise RuntimeError("this contradicts Theorem 1.2, so there is an error in the program")
    return Result(polygon, quads, link, color, colors_at, guards)


def as_json(result: Result) -> dict:
    """Coordinates that are not integers are written as strings "p/q"."""
    points = [[int(z) if z.denominator == 1 else str(z) for z in p] for p in result.polygon.points]
    return {"n": len(points), "h": result.polygon.holes, "bound": result.polygon.bound,
            "guards": [points[v] for v in result.guards],
            "quads": [[points[v] for v in quad] for quad in result.quads]}


def main() -> int:
    parser = argparse.ArgumentParser(description="Guards at corners of an orthogonal polygon with holes.")
    parser.add_argument("polygon", help='JSON file {"outer": [[x, y], ...], "holes": [[[x, y], ...], ...]}')
    parser.add_argument("--out", help="write the guards and the quads to this JSON file")
    parser.add_argument("--svg", help="draw the polygon, the quads, the colors, and the guards")
    parser.add_argument("--check", action="store_true", help="check the guards with check.py")
    options = parser.parse_args()
    try:
        result = guard_polygon(load_polygon(options.polygon))
    except (PolygonError, OSError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    n, h, bound = len(result.polygon.points), result.polygon.holes, result.polygon.bound
    print(f"{n} corners, {h} holes: {len(result.guards)} guards, the bound is floor(({n} + {h})/4) = {bound}")
    for x, y in result.points:
        print(f"  ({x}, {y})")
    if options.out:
        with open(options.out, "w", encoding="utf-8") as file:
            json.dump(as_json(result), file)
    if options.svg:
        from picture import draw
        with open(options.svg, "w", encoding="utf-8") as file:
            file.write(draw(result))
    if options.check:
        from check import Wrong, check
        with open(options.polygon, encoding="utf-8") as file:
            try:
                print(check(json.load(file, parse_float=str), as_json(result)))
            except Wrong as error:
                print(f"WRONG: {error}", file=sys.stderr)
                return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
