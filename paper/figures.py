"""Generate the two witness figures (TikZ for the paper, SVG for the README).

Exact integer data only; the dissections are the ones checked in
TileGcd/Witness.lean. Run: python3 paper/figures.py [TIKZ_OUTPUT_DIR]
"""
from pathlib import Path

def table(width, sides):
    heights = [0] * width
    for s in sides:
        y = min(heights); x = heights.index(y)
        assert heights[x:x + s] == [y] * s
        heights[x:x + s] = [y + s] * s
        yield x, y, s

BOUWKAMP = (259, 261, [(0, 0, 131), (130, 131, 1), (130, 132, 129), (0, 131, 130),
    (131, 0, 72), (131, 72, 60), (191, 72, 28), (191, 100, 32), (203, 0, 56),
    (203, 56, 16), (219, 56, 40), (219, 96, 4), (223, 96, 36)])
S110 = [60, 50, 23, 27, 24, 22, 14, 7, 16, 8, 6, 12, 15, 13, 2, 28, 26, 4, 21, 3, 18, 17]
SQUARE = (110, 110, list(table(110, S110)))

def check(w, h, tiles):
    cells = set()
    for x, y, s in tiles:
        assert 0 <= x and x + s <= w and 0 <= y and y + s <= h
        for a in range(x, x + s):
            for b in range(y, y + s):
                assert (a, b) not in cells
                cells.add((a, b))
    assert len(cells) == w * h

def tikz(w, h, tiles, size_mm, minlabel):
    u = size_mm / max(w, h)
    out = [f"\\begin{{tikzpicture}}[x={u:.5f}mm,y={u:.5f}mm]"]
    for x, y, s in sorted(tiles, key=lambda t: t[2] % 2):
        fill = "warm" if s % 2 else "paper"
        out.append(f"\\filldraw[draw=white,fill={fill},line width=0.6pt] ({x},{y}) rectangle ++({s},{s});")
        if s >= minlabel:
            col = "lacquer" if s % 2 else "muted"
            fs = "\\footnotesize" if s * u >= 9 else "\\scriptsize"
            out.append(f"\\node[font=\\sffamily{fs},text={col}] at ({x + s / 2},{y + s / 2}) {{{s}}};")
    out.append(f"\\draw[ink,line width=0.7pt] (0,0) rectangle ({w},{h});")
    out.append("\\end{tikzpicture}")
    return "\n".join(out)

def svg(panels, path):
    scale, gap, pad = 1.6, 40, 20
    width = sum(w for w, _, _ in panels) * scale + gap * (len(panels) - 1) + 2 * pad
    height = max(h for _, h, _ in panels) * scale + 2 * pad
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width:.0f}" height="{height:.0f}" '
             f'viewBox="0 0 {width:.0f} {height:.0f}" font-family="Source Sans Pro, Helvetica, Arial, sans-serif">',
             f'<rect width="100%" height="100%" fill="#ffffff"/>']
    ox = pad
    for w, h, tiles in panels:
        top = pad + (max(hh for _, hh, _ in panels) - h) * scale
        for x, y, s in tiles:
            px, py = ox + x * scale, top + (h - y - s) * scale
            fill = "#F9E5D8" if s % 2 else "#F0F5F5"
            parts.append(f'<rect x="{px:.1f}" y="{py:.1f}" width="{s*scale:.1f}" height="{s*scale:.1f}" '
                         f'fill="{fill}" stroke="#ffffff" stroke-width="1.2"/>')
            if s * scale >= 16:
                col = "#994925" if s % 2 else "#4B626B"
                fs = 13 if s * scale >= 30 else 9
                parts.append(f'<text x="{px + s*scale/2:.1f}" y="{py + s*scale/2 + fs*0.35:.1f}" '
                             f'font-size="{fs}" text-anchor="middle" fill="{col}">{s}</text>')
        parts.append(f'<rect x="{ox}" y="{top:.1f}" width="{w*scale:.1f}" height="{h*scale:.1f}" '
                     f'fill="none" stroke="#152B38" stroke-width="1.4"/>')
        ox += w * scale + gap
    parts.append("</svg>")
    Path(path).write_text("\n".join(parts) + "\n")

if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    check(*BOUWKAMP); check(*SQUARE)
    import sys
    if len(sys.argv) > 1:  # TikZ snippets, inlined by hand into tile-gcd.tex
        out = Path(sys.argv[1])
        (out / "fig-bouwkamp.tex").write_text(tikz(*BOUWKAMP, 62, 28) + "\n")
        (out / "fig-square110.tex").write_text(tikz(*SQUARE, 62, 6) + "\n")
    svg([BOUWKAMP, SQUARE], here / "witnesses.svg")
    print("ok", sum(s % 2 for *_, s in BOUWKAMP[2]), sum(s % 2 for *_, s in SQUARE[2]))
