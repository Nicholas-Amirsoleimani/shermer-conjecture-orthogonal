"""Running times for growing polygons.

usage: python3 timing.py [largest number of corners, default 16000]

Every line is one polygon: its corners and holes, and the processor time in seconds for reading and checking
the input, for the cutting, for the coloring, and altogether per 1000 corners."""
import sys
from random import Random
from time import process_time

import examples
from coloring import color_complex
from cutting import cut
from polygon import make_polygon

FAMILIES = {
    "rectangular holes, general position":
        lambda n, rng: examples.pillars(round((n / 4) ** .5), rng, 10 ** 6),
    "rectangular holes, many edges on one line":
        lambda n, rng: examples.pillars(round((n / 4) ** .5), rng, 6),
    "groups of four holes around a fifth one":
        lambda n, rng: examples.pinwheels(max(1, n // 240), 12, rng),
    "carved out of a grid":
        lambda n, rng: examples.carved(round((n * 1.4) ** .5), round((n * 1.4) ** .5), n, rng),
    "comb, no holes": lambda n, rng: examples.comb(n // 4),
    "staircase, no holes": lambda n, rng: examples.staircase(n // 4),
}


def measure(rings: examples.Rings) -> tuple[int, int, list[float]]:
    """The numbers of corners and holes, and the times for the three steps."""
    clock = [process_time()]
    polygon = make_polygon(*rings)
    clock.append(process_time())
    quads, link = cut(polygon)
    clock.append(process_time())
    color_complex(len(quads), link)
    clock.append(process_time())
    return len(polygon.points), polygon.holes, [end - start for start, end in zip(clock, clock[1:])]


def main(largest: int) -> None:
    for name, make in FAMILIES.items():
        print(f"\n{name}\n  corners  holes    input  cutting coloring  per 1000")
        for size in (largest // 16, largest // 8, largest // 4, largest // 2, largest):
            n, h, times = measure(make(size, Random(size)))
            row = "".join(f"{t:>9.3f}" for t in times) + f"{sum(times) / n * 1000:>10.4f}"
            print(f"{n:>9}{h:>7}{row}", flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 16000)
