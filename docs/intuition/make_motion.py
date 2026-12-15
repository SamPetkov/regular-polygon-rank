"""Run python make_motion.py with Pillow installed. Output goes beside this file.

A floating-point visualization of the reflection construction of Vandaele,
Gillis and Glineur. The repository's separate verifier uses exact arithmetic.
"""
from math import cos, pi, sin, sqrt
from PIL import ImageColor
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY, WHITE, MUTED = "#0B192B", "#FFF4DD", "#A9BDCF"
GOLD, MINT, CORAL = "#FFCC66", "#51E2CC", "#FF8776"
GRID = "#304560"


@lru_cache(None)
def face(size, style):
    pair = {"regular": ("segoeui.ttf", "DejaVuSans.ttf"),
            "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
            "mono": ("consola.ttf", "DejaVuSansMono.ttf")}[style]
    for font in pair:
        try:
            return ImageFont.truetype(font, size * S)
        except OSError:
            pass
    return ImageFont.load_default(size=size * S)


def label(draw, x, y, value, size=19, color=WHITE, style="regular", anchor="lm"):
    draw.text((S*x, S*y), value, fill=color, font=face(size, style), anchor=anchor)


def scaled(points):
    return [(round(x*S), round(y*S)) for x, y in points]


def stroke(draw, points, color, width=1.5):
    draw.line(scaled(points), fill=color, width=round(S*width), joint="curve")


def render():
    def small(i):
        return frame(i).resize((W, H), Image.Resampling.LANCZOS)

    # A common palette stabilizes the background and allows small GIF deltas.
    samples = Image.new("RGB", (W, H*4))
    for j in range(4):
        samples.paste(small(j*COUNT//5), (0, j*H))
    palette = samples.quantize(colors=240)
    frames = [small(i).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(COUNT)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], loop=0, duration=[1100] + [75]*100, disposal=1)


N, COUNT = 30, 101
STEP = pi/N


def layers():
    # Edge normals have odd angle indices and vertices have even indices.
    a = [(2*i+1+N) % (2*N) - N for i in range(N)]
    b = [(2*j+N) % (2*N) - N for j in range(N)]
    for center in (0, 15, 7, 4, 2):
        a = [i-center for i in a]
        b = [j-center for j in b]
        # Reflection changes cos(a-b) only on opposite sides of the axis.
        # Its increase is 2 |sin(a) sin(b)|, one product per orientation.
        for sign in (-1, 1):
            u = [2*sin(abs(i)*STEP) if 0 < sign*i < N else 0 for i in a]
            v = [sin(abs(j)*STEP) if 0 < -sign*j < N else 0 for j in b]
            yield u, v
        a, b = list(map(abs, a)), list(map(abs, b))
    assert set(a) == {1} and set(b) == {0, 2}


TERMS = list(layers())
assert all(min(u+v) >= 0 and max(u)*max(v) > 0 for u, v in TERMS)
SUMS = [[[0.0]*N for _ in range(N)]]
for u, v in TERMS:
    SUMS.append([[SUMS[-1][i][j] + u[i]*v[j] for j in range(N)] for i in range(N)])
for i in range(N):
    for j in range(N):
        slack = cos(STEP) - cos((2*i+1-2*j)*STEP)
        assert abs(SUMS[-1][i][j] - slack) < 1e-12


@lru_cache(None)
def shade(color, level):
    base = (19, 39, 62)
    return tuple(round(a+(b-a)*level/64)
                 for a, b in zip(base, ImageColor.getrgb(color)))


def cell(d, x, y, value, color, w=8, h=8):
    tone = shade(color, round(64*sqrt(value)))
    d.rectangle([(x*S, y*S), ((x+w)*S-1, (y+h)*S-1)], fill=tone)


def frame(f):
    image = Image.new("RGB", (W*S, H*S), NAVY)
    d = ImageDraw.Draw(image)
    # Start on the finished matrix for readers who see only the first frame.
    k, step = divmod((f-1) % 100, 10)
    fraction = min(1, (step+1)/8)
    u, v = TERMS[k]
    umax, vmax = max(u), max(v)
    left, right, y0 = 85, 493, 85
    label(d, 210, 32, f"Layer {k+1} of 10", 24, WHITE, "bold", "mm")
    label(d, 628, 32, "Running sum", 24, WHITE, "bold", "mm")
    for j in range(N):
        cell(d, left+9*j, 61, v[j]/vmax, GOLD, h=16)
    for i in range(N):
        y = y0+9*i
        cell(d, left-24, y, u[i]/umax, CORAL, w=16)
        for j in range(N):
            product = u[i]*v[j]
            cell(d, left+9*j, y, product/(umax*vmax), MINT)
            total = SUMS[k][i][j] + fraction*product
            cell(d, right+9*j, y, total/(2*cos(STEP)), MINT)
    # Ten markers show how many layers have been added to the sum.
    for j in range(10):
        tint = MINT if j < k else GOLD if j == k else GRID
        stroke(d, [(right+j*27, 69), (right+22+j*27, 69)], tint, 5)
    stroke(d, [(386, 219), (460, 219)], WHITE, 2)
    stroke(d, [(447, 207), (460, 219), (447, 231)], WHITE, 2)
    label(d, 423, 188, "ADD", 16, MUTED, "bold", "mm")
    label(d, 423, 256, f"{fraction*100:.0f}%", 19, GOLD, "mono", "mm")
    label(d, 186, 385, "Edge weights", 18, CORAL, "bold", "rm")
    label(d, 205, 385, "×", 23, WHITE, "bold", "mm")
    label(d, 224, 385, "vertex weights", 18, GOLD, "bold")
    label(d, 628, 385, "30 edges × 30 vertices", 19, MUTED, "regular", "mm")
    return image


if __name__ == "__main__":
    render()
