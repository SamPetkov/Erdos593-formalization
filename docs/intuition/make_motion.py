"""Run 'python make_motion.py' with Pillow to rebuild motion.gif."""

from itertools import combinations
from math import cos, pi
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY, WHITE, MUTED = "#0B192B", "#F5F1E6", "#B6CBDD"
TEAL, GOLD, CORAL = "#4FE0CD", "#FFC85B", "#FF856E"
GRID, BOX = "#38516C", "#122943"
ATOM = {"A": TEAL, "B": GOLD, "C": CORAL}
POINTS = {
    "p": (234, 210), "u": (144, 120), "v": (54, 210), "w": (144, 300),
    "a": (224, 130), "b": (64, 130), "c": (64, 290), "d": (224, 290),
    "e": (342, 91), "f": (372, 191), "g": (372, 229), "h": (342, 329),
}
TRIPLES = {"A": ["pua", "uvb", "vwc", "wpd"], "B": ["pef"], "C": ["pgh"]}
LABELS = {"A": (144, 209), "B": (319, 163), "C": (319, 255)}
STATES = {
    "ABC": (626, 105),
    "AB|C": (493, 210), "AC|B": (626, 210), "A|BC": (759, 210),
    "A|B|C": (626, 315),
}
TOUR = ["A|B|C", "AB|C", "ABC", "A|BC", "A|B|C", "AC|B", "A|B|C"]


def check():
    edges = [set(e) for triples in TRIPLES.values() for e in triples]
    assert len(edges) == 6 and all(len(e) == 3 for e in edges)
    assert all(len(e & f) <= 1 for e, f in combinations(edges, 2))
    atoms = [set("".join(triples)) for triples in TRIPLES.values()]
    assert all(x & y == {"p"} for x, y in combinations(atoms, 2))
    # Enumerate unordered partitions by inserting one new atom at a time.
    parts = {()}
    for a in ATOM:
        parts = {p + (a,) for p in parts} | {
            p[:i] + (p[i]+a,) + p[i+1:] for p in parts for i in range(len(p))
        }
    assert {"|".join(p) for p in parts} == set(STATES) == set(TOUR)
    assert all(abs(s.count("|")-t.count("|")) == 1 for s, t in zip(TOUR, TOUR[1:]))


def font(size, bold=False):
    for name in (("segoeuib.ttf", "DejaVuSans-Bold.ttf") if bold else
                 ("segoeui.ttf", "DejaVuSans.ttf")):
        try:
            return ImageFont.truetype(name, size*S)
        except OSError:
            pass
    return ImageFont.load_default(size*S)


TITLE, LETTER, BODY = font(23, True), font(24, True), font(18)
MEDIUM = font(20, True)


def blend(a, b, t):
    return tuple(round((1-t)*int(a[i:i+2], 16) + t*int(b[i:i+2], 16))
                 for i in (1, 3, 5))


def color(state, atom):
    group = next(group for group in state.split("|") if atom in group)
    return ATOM[group[0]]


def frame(start, end, t):
    im = Image.new("RGB", (SIZE[0]*S, SIZE[1]*S), NAVY)
    d = ImageDraw.Draw(im)

    def label(x, y, msg, f, ink=WHITE):
        d.text((S*x, S*y), msg, font=f, fill=ink, anchor="mm")

    def dot(x, y, r, ink):
        d.ellipse(((x-r)*S, (y-r)*S, (x+r)*S, (y+r)*S), ink)

    def xy(point):
        return tuple(v*S for v in point)

    label(205, 36, "Six triples, three atoms", TITLE)
    label(626, 36, "Five ways to group them", TITLE)
    d.line([xy((410, 28)), xy((410, 391))], GRID, S)
    # Each filled triangle denotes one triple. The empty diamond is the core.
    for a, triples in TRIPLES.items():
        first, last = color(start, a), color(end, a)
        tint = blend(first, last, t)
        fill = tuple(round(0.27*u + 0.73*v) for u, v in zip(tint, (11, 25, 43)))
        for triple in triples:
            vertices = [xy(POINTS[p]) for p in triple]
            d.polygon(vertices, fill)
            d.line(vertices + vertices[:1], tint, 3*S)
            for p in triple:
                x, y = POINTS[p]
                dot(x, y, 9.5, NAVY)
                dot(x, y, 7, tint)
        label(*LABELS[a], a, LETTER, tint)
    dot(*POINTS["p"], 18, NAVY)
    dot(*POINTS["p"], 14, WHITE)
    label(POINTS["p"][0], POINTS["p"][1]-2, "p", MEDIUM, NAVY)
    state = start if t < 0.5 else end
    count = state.count("|")+1
    label(205, 378, f"{count} " + ("piece" if count == 1 else "pieces") +
          "   ·   One color per piece", BODY, MUTED)

    for middle in ("AB|C", "AC|B", "A|BC"):
        d.line([xy(STATES[u]) for u in ("A|B|C", middle, "ABC")], GRID, 2*S)
    x0, y0 = STATES[start]
    x1, y1 = STATES[end]
    x, y = x0+(x1-x0)*t, y0+(y1-y0)*t
    d.line([xy((x0, y0)), xy((x1, y1))], "#68849B", 2*S)
    dot(x, y, 10, NAVY)
    dot(x, y, 6, WHITE)
    for name, (cx, cy) in STATES.items():
        emphasis = 1-t if name == start else t if name == end else 0
        stroke = blend(GRID, WHITE, emphasis)
        d.rounded_rectangle((S*(cx-55), S*(cy-24), S*(cx+55), S*(cy+24)),
                            radius=16*S, fill=BOX, outline=stroke,
                            width=round(S*(1+2*emphasis)))
        # A vertical bar separates pieces. Joined letters have the same color.
        cursor = cx - (3*20 + name.count("|")*12)/2
        for char in name:
            if char == "|":
                d.line([xy((cursor+6, cy-11)), xy((cursor+6, cy+11))], MUTED, S)
                cursor += 12
            else:
                label(cursor+10, cy-1, char, MEDIUM, color(name, char))
                cursor += 20
    label(626, 378, "Merge upward or split downward", BODY, MUTED)
    return im.resize(SIZE, Image.Resampling.LANCZOS)


def main():
    check()
    frames, durations = [], []
    for start, end in zip(TOUR, TOUR[1:]):
        for j in range(16):
            img = frame(start, end, (1-cos(pi*j/16))/2)
            frames.append(img)
            durations.append(1000 if j == 0 else 50)
    # Keep unchanged edges and type stable across color transitions.
    sample = Image.new("RGB", (840, 420*6))
    for i, img in enumerate(frames):
        tile = img.resize((210, 105), Image.Resampling.NEAREST)
        sample.paste(tile, (210*(i % 4), 105*(i // 4)))
    palette = sample.quantize(colors=256)
    frames = [img.quantize(palette=palette, dither=Image.Dither.NONE) for img in frames]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=durations, loop=0, disposal=1)


if __name__ == "__main__":
    main()
