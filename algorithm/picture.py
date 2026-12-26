"""An SVG picture of the result: the quads (gray if they are not straight), the colors of the corners, the
breaks, and the guards. Floating-point numbers are used here, and only here."""
import math

COLORS = ("#0072b2", "#e69f00", "#009e73", "#cc79a7")


def draw(result, size: int = 900) -> str:
    polygon, link = result.polygon, result.link
    xs, ys = [float(x) for x, _ in polygon.points], [float(y) for _, y in polygon.points]
    margin = 24
    scale = (size - 2 * margin) / max(max(xs) - min(xs), max(ys) - min(ys))
    at = [(margin + (x - min(xs)) * scale, margin + (max(ys) - y) * scale) for x, y in zip(xs, ys)]
    width, height = 2 * margin + (max(xs) - min(xs)) * scale, 2 * margin + (max(ys) - min(ys)) * scale
    shortest = min(math.dist(at[v], at[w]) for v, w in enumerate(polygon.next))
    r = max(1.2, min(7.0, 0.3 * shortest))

    def path(points) -> str:
        return "M" + " L".join(f"{x:.2f},{y:.2f}" for x, y in points)

    def towards(v: int, w: int, length: float) -> tuple[float, float]:
        t = min(0.8, length / math.dist(at[v], at[w]))
        return at[v][0] + t * (at[w][0] - at[v][0]), at[v][1] + t * (at[w][1] - at[v][1])

    frame = f'width="{width:.0f}" height="{height:.0f}"'
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width:.0f} {height:.0f}" {frame}>',
           f'<rect {frame} fill="#fff"/>']
    for q, quad in enumerate(result.quads):
        linked = [s in link for s in range(4 * q, 4 * q + 4)]
        gray = "#f7f7f7" if linked in ([True, False] * 2, [False, True] * 2) else "#dcdcdc"
        out.append(f'<path d="{path(at[v] for v in quad)}Z" fill="{gray}"/>')
    for s, t in link.items():
        if s < t:
            ends = at[result.quads[s // 4][s % 4]], at[result.quads[s // 4][(s + 1) % 4]]
            out.append(f'<path d="{path(ends)}" stroke="#777" stroke-width="1" stroke-dasharray="4 3"/>')
    for s in result.breaks:
        quad, i = result.quads[s // 4], s % 4
        wedge = [at[quad[i]]] + [towards(quad[i], quad[j], 3.2 * r) for j in ((i + 1) % 4, i - 1)]
        out.append(f'<path d="{path(wedge)}Z" fill="#000"/>')
    outline, start = [], 0
    for v, w in enumerate(polygon.next):
        if w <= v:                                              # the last corner of a boundary polygon
            outline.append(path(at[start:v + 1]) + "Z")
            start = v + 1
    out.append(f'<path d="{" ".join(outline)}" fill="none" stroke="#000" stroke-width="1.8"/>')
    guards = set(result.guards)
    for v, (x, y) in enumerate(at):
        if v in guards:
            out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{2 * r:.2f}" fill="#fff" stroke="#000"/>')
        for k, c in enumerate(sorted(result.colors_at[v])):     # several colors as rings
            radius = r * (1 - k / len(result.colors_at[v]))
            out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{radius:.2f}" fill="{COLORS[c]}"/>')
    return "\n".join(out + ["</svg>", ""])
